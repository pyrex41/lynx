#!/usr/bin/env python3
"""Diagnostic Core-to-concurrent-machine probe; never a theorem verifier.

Only a closed, deliberately small source fragment is accepted. Unsupported
syntax is reported, never treated as an outcome. The checker does not import
this adapter or its experimental machine.
"""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


class Unsupported(Exception):
    pass


class Symbol(str):
    pass


def form(tag, *values):
    return [Symbol(tag), *values]


def encode(value):
    if isinstance(value, Symbol):
        return str(value)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=True)
    if isinstance(value, int) and not isinstance(value, bool):
        return str(value)
    if isinstance(value, list):
        return "[" + " ".join(encode(item) for item in value) + "]"
    raise Unsupported("unsupported machine value")


def variable(node):
    if not isinstance(node, dict) or node.get("kind") != "var":
        raise Unsupported("expected a variable")
    name = node.get("name")
    if type(name) not in (int, str):
        raise Unsupported("unsupported source variable identifier")
    return (type(name).__name__, name)


class Compiler:
    def __init__(self, files, table):
        self.defs = {}
        self.functions = {}
        self.serial = 0
        for file in files:
            module = file.get("module")
            for item in file.get("contents", []):
                if item.get("kind") == "def":
                    key = (module, item.get("name"), len(item.get("params", [])))
                    if key in self.defs:
                        raise Unsupported("duplicate source definition")
                    self.defs[key] = item
                elif item.get("kind") == "fun_table" and module + "." + str(item.get("name")) == table:
                    for entry in item.get("entries", []):
                        key = (entry.get("module"), entry.get("name"), len(entry.get("args", [])))
                        if key in self.functions:
                            raise Unsupported("duplicate function table entry")
                        self.functions[key] = entry

    def fresh(self):
        self.serial += 1
        return "probe_" + str(self.serial)

    def value(self, node, env):
        kind = node.get("kind")
        if kind == "var":
            key = variable(node)
            if key not in env:
                raise Unsupported("unbound variable")
            return env[key]
        if kind == "atom" and isinstance(node.get("value"), str):
            return form("literal", form("atom", node["value"]))
        if kind == "integer" and type(node.get("value")) is int and abs(node["value"]) <= 1_000_000_000:
            return form("literal", form("integer", node["value"]))
        if kind == "function" and node.get("external") is False and node.get("arity") == 0:
            key = (node.get("module"), node.get("name"), 0)
            entry = self.functions.get(key)
            captures = [self.value(item, env) for item in node.get("captures", [])]
            if not entry or len(entry.get("captures", [])) != len(captures):
                raise Unsupported("closure has no matching function-table entry")
            if any(isinstance(v, tuple) for v in captures):
                raise Unsupported("closure captures another function")
            return (entry, captures)
        raise Unsupported("unsupported source value: " + str(kind))

    @staticmethod
    def term(value):
        if isinstance(value, tuple):
            raise Unsupported("a function value escapes the supported spawn")
        return value

    def call_source(self, module, name, arguments, continuation, depth):
        if depth <= 0:
            raise Unsupported("source inlining depth exhausted")
        definition = self.defs.get((module, name, len(arguments)))
        if not definition:
            raise Unsupported("missing source function or wrong arity")
        parameters = definition.get("params", [])
        local = {variable(param): self.term(arg) for param, arg in zip(parameters, arguments)}
        if len(local) != len(parameters):
            raise Unsupported("duplicate source parameter")
        return self.compile(definition["body"], local, module, continuation, depth - 1)

    def compile(self, node, env, module, continuation, depth):
        if depth <= 0:
            raise Unsupported("source inlining depth exhausted")
        kind = node.get("kind")
        if kind == "return":
            values = node.get("values", [])
            if len(values) != 1:
                raise Unsupported("only single-value returns are supported")
            return continuation(self.value(values[0], env))
        if kind == "bind":
            binders = node.get("vars", [])
            if len(binders) != 1 or binders[0].get("kind") not in ("var", "wildcard"):
                raise Unsupported("unsupported binders")
            def next_value(value):
                extended = dict(env)
                if binders[0]["kind"] == "var":
                    extended[variable(binders[0])] = value
                return self.compile(node["body"], extended, module, continuation, depth - 1)
            return self.compile(node["computation"], env, module, next_value, depth - 1)
        if kind in ("local_call", "remote_call"):
            target = module if kind == "local_call" else node.get("module")
            name = node.get("name")
            args = [self.value(arg, env) for arg in node.get("args", [])]
            if target != "Erlang.erlang":
                if kind == "remote_call":
                    definition = self.defs.get((target, name, len(args)))
                    if not definition or node.get("purity") != definition.get("purity"):
                        raise Unsupported("source call purity differs from its definition")
                return self.call_source(target, name, args, continuation, depth - 1)
            expected_purity = {"self": "sequential", "spawn": "concurrent", "send": "concurrent",
                               "+": "pure", "==": "pure", "=:=": "pure"}.get(name)
            if expected_purity is None or node.get("purity") != expected_purity:
                raise Unsupported("unsupported or inconsistent Erlang call purity")
            out = self.fresh()
            if name == "self" and not args:
                return [form("self", out)] + continuation(form("variable", out))
            if name == "spawn" and len(args) == 1 and isinstance(args[0], tuple):
                entry, captured = args[0]
                params = entry.get("captures", [])
                child_env = {variable(param): value for param, value in zip(params, captured)}
                if len(child_env) != len(params):
                    raise Unsupported("duplicate closure captures")
                child = self.compile(entry["body"], child_env, entry["module"],
                                     lambda value: [form("return", self.term(value))], depth - 1)
                return [form("spawn", out, child)] + continuation(form("variable", out))
            if name == "send" and len(args) == 2:
                return [form("send", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
            if name in ("+", "==", "=:=") and len(args) == 2:
                operation = "add" if name == "+" else "equal"
                return [form("builtin", out, operation, [self.term(arg) for arg in args])] + continuation(form("variable", out))
            raise Unsupported("unsupported Erlang call: " + str(name))
        if kind == "receive":
            cases = node.get("cases", [])
            timeout = node.get("timeout", {})
            if timeout.get("kind") != "atom" or timeout.get("value") != "infinity" or len(cases) != 1:
                raise Unsupported("only one-clause infinite receives are supported")
            case = cases[0]
            pattern = case.get("pattern", {})
            guard = case.get("guard", {})
            if guard.get("kind") != "return" or guard.get("values") != [{"kind": "atom", "value": "true", "span": []}]:
                raise Unsupported("receive guard is unsupported")
            out = self.fresh()
            extended = dict(env)
            binders = case.get("vars", [])
            if pattern.get("kind") == "var":
                if len(binders) != 1 or variable(binders[0]) != variable(pattern):
                    raise Unsupported("receive binder metadata differs from pattern")
                extended[variable(pattern)] = form("variable", out)
                selector = form("any")
            elif pattern.get("kind") in ("atom", "integer"):
                if binders != []:
                    raise Unsupported("literal receive must not bind variables")
                selector = form("equals", self.value(pattern, {}))
            else:
                raise Unsupported("receive pattern is unsupported")
            body = self.compile(case["body"], extended, module, continuation, depth - 1)
            return [form("receive", out, selector)] + body
        raise Unsupported("unsupported Core node: " + str(kind))


def compile_law(request, module, law):
    if request.get("version") != "1.0" or not isinstance(request.get("files"), list):
        raise Unsupported("invalid protocol request")
    files = request["files"]
    matches = [item for file in files if file.get("module") == module + ".laws"
               for item in file.get("contents", [])
               if item.get("kind") == "theorem" and item.get("name") == law]
    if len(matches) != 1:
        raise Unsupported("expected one named law")
    theorem = matches[0]
    if theorem.get("params") != [] or "requires" in theorem or "reaches" in theorem:
        raise Unsupported("only closed, unconditional ensures are supported")
    ensures = theorem.get("ensures", {})
    if ensures.get("purity") != "concurrent" or not isinstance(ensures.get("name"), str):
        raise Unsupported("expected a concurrent ensures helper")
    table = theorem.get("table")
    tables = [file.get("module") + "." + item.get("name") for file in files
              for item in file.get("contents", []) if item.get("kind") == "fun_table"
              and isinstance(file.get("module"), str) and isinstance(item.get("name"), str)]
    if not isinstance(table, str) or tables.count(table) != 1:
        raise Unsupported("law function table is absent or ambiguous")
    compiler = Compiler(files, table)
    return compiler.call_source(module, ensures["name"], [],
                                lambda result: [form("return", compiler.term(result))], 256)


def probe(request, module, law, host, fuel):
    code = compile_law(request, module, law)
    expression = f'(do (set *hush* false) (pr (cc.summarize (cc.explore (cc.start {encode(code)}) {fuel}))))'
    result = subprocess.run([host, "eval", "-q", "-l", str(ROOT / "shen/concurrent.shen"), "-e", expression],
                            text=True, capture_output=True, timeout=30)
    if result.returncode != 0:
        raise Unsupported("explorer failed: " + result.stderr.strip())
    summary = result.stdout.strip().splitlines()[-1]
    match = re.fullmatch(r"\[summary (\d+) (\d+) (\d+) (\d+) (.*)\]", summary)
    if not match:
        raise Unsupported("explorer returned an invalid summary")
    return {"status": "explored", "accepted": False,
            "terminal_runs": int(match[1]), "deadlocks": int(match[2]),
            "cutoffs": int(match[3]), "blocked": int(match[4]),
            "root_values_shen": match[5]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--module", required=True)
    parser.add_argument("--law", required=True)
    parser.add_argument("--fuel", type=int, default=32)
    parser.add_argument("--host", default=os.environ.get("LYNX_SHEN_HOST"))
    args = parser.parse_args()
    try:
        if not args.host or not 0 <= args.fuel <= 64:
            raise Unsupported("a host and fuel between 0 and 64 are required")
        request = json.loads(args.request.read_text())
        print(json.dumps(probe(request, args.module, args.law, args.host, args.fuel)))
    except (Unsupported, ValueError, OSError, KeyError, TypeError, AttributeError, IndexError,
            subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "unsupported", "accepted": False, "reason": str(error)}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
