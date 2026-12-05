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


def shen_list_items(value):
    if not (value.startswith("[") and value.endswith("]")):
        raise Unsupported("explorer returned a non-list diagnostic")
    body = value[1:-1]
    items = []
    start = None
    depth = 0
    quoted = False
    escaped = False
    for index, char in enumerate(body):
        if quoted:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                quoted = False
            continue
        if char == '"':
            quoted = True
        elif char == "[":
            if start is None:
                start = index
            depth += 1
        elif char == "]":
            depth -= 1
            if depth < 0:
                raise Unsupported("explorer returned malformed list nesting")
        elif char.isspace() and depth == 0:
            if start is not None:
                items.append(body[start:index])
                start = None
            continue
        if start is None:
            start = index
    if start is not None:
        items.append(body[start:])
    if depth != 0 or quoted:
        raise Unsupported("explorer returned malformed list syntax")
    return items


def variable(node):
    if not isinstance(node, dict) or node.get("kind") != "var":
        raise Unsupported("expected a variable")
    name = node.get("name")
    if isinstance(name, dict) and type(name.get("generated")) is int:
        return ("generated", name["generated"])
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
        if (kind == "remote_call" and node.get("module") == "Erlang.lists"
                and node.get("name") == "seq" and node.get("purity") == "pure"):
            args = node.get("args", [])
            if (len(args) == 2 and all(arg.get("kind") == "integer" for arg in args)
                    and all(type(arg.get("value")) is int for arg in args)):
                start, end = (arg["value"] for arg in args)
                if 0 <= start <= end <= 50000:
                    return form("sequence", start, end)
            raise Unsupported("lists:seq is outside the bounded persistent-term fixture")
        if kind == "var":
            key = variable(node)
            if key not in env:
                raise Unsupported("unbound variable")
            return env[key]
        if kind == "atom" and isinstance(node.get("value"), str):
            return form("literal", form("atom", node["value"]))
        if kind == "integer" and type(node.get("value")) is int and abs(node["value"]) <= 1_000_000_000:
            return form("literal", form("integer", node["value"]))
        if kind == "tuple":
            elements = node.get("elements")
            if not isinstance(elements, list):
                raise Unsupported("malformed tuple value")
            return form("tuple", [self.value(item, env) for item in elements])
        if kind == "nil":
            return form("literal", form("nil"))
        if kind == "cons":
            head = self.literal_term(self.value(node.get("head", {}), env))
            tail = self.literal_term(self.value(node.get("tail", {}), env))
            return form("literal", form("cons", head, tail))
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
    def literal_term(expression):
        if isinstance(expression, list) and len(expression) == 2 and expression[0] == "literal":
            return expression[1]
        raise Unsupported("only literal proper-list options are supported")

    @staticmethod
    def term(value):
        if isinstance(value, tuple):
            raise Unsupported("a function value escapes the supported spawn")
        return value

    def receive_selector(self, pattern, env):
        kind = pattern.get("kind")
        if kind in ("atom", "integer"):
            return form("equals", self.value(pattern, {}))
        if kind == "var":
            key = variable(pattern)
            if key in env:
                return form("equals", env[key])
            return form("any")
        if kind == "tuple":
            elements = pattern.get("elements")
            if not isinstance(elements, list):
                raise Unsupported("malformed tuple receive pattern")
            return form("tuple-pattern", [self.receive_selector(item, env) for item in elements])
        raise Unsupported("tuple receive pattern is outside the probe fragment")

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

    def call_closed_function(self, module, name):
        return self.call_source(module, name, [],
                                lambda result: [form("return", self.term(result))], 256)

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
            if target == "Erlang.lists" and name == "seq":
                if node.get("purity") != "pure" or len(args) != 2:
                    raise Unsupported("unsupported lists:seq call")
                out = self.fresh()
                return [form("builtin", out, "sequence", [self.term(arg) for arg in args])] + continuation(form("variable", out))
            if target == "Erlang.persistent_term":
                if node.get("purity") != "concurrent":
                    raise Unsupported("unsupported persistent-term call purity")
                out = self.fresh()
                if name == "get" and len(args) == 2:
                    return [form("persistent-get", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
                if name == "put" and len(args) == 2:
                    return [form("persistent-put", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
                if name == "erase" and len(args) == 1:
                    return [form("persistent-erase", out, self.term(args[0]))] + continuation(form("variable", out))
                raise Unsupported("persistent-term operation is outside the diagnostic fragment")
            if target != "Erlang.erlang":
                if kind == "remote_call":
                    definition = self.defs.get((target, name, len(args)))
                    if not definition or node.get("purity") != definition.get("purity"):
                        raise Unsupported("source call purity differs from its definition")
                return self.call_source(target, name, args, continuation, depth - 1)
            expected_purity = {"self": "sequential", "spawn": "concurrent", "spawn_monitor": "concurrent",
                               "send": "concurrent", "exit": "concurrent", "element": "pure",
                               "demonitor": "concurrent", "send_after": "concurrent",
                               "cancel_timer": "concurrent",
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
            if name == "spawn_monitor" and len(args) == 1 and isinstance(args[0], tuple):
                entry, captured = args[0]
                params = entry.get("captures", [])
                child_env = {variable(param): value for param, value in zip(params, captured)}
                if len(child_env) != len(params):
                    raise Unsupported("duplicate closure captures")
                child = self.compile(entry["body"], child_env, entry["module"],
                                     lambda value: [form("return", self.term(value))], depth - 1)
                return [form("spawn-monitor", out, child)] + continuation(form("variable", out))
            if name == "send" and len(args) == 2:
                return [form("send", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
            if name == "exit" and len(args) == 2:
                return [form("exit-send", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
            if name == "element" and len(args) == 2:
                return [form("builtin", out, "element", [self.term(args[0]), self.term(args[1])])] + continuation(form("variable", out))
            if name == "demonitor" and len(args) == 2:
                return [form("demonitor", out, self.term(args[0]), self.term(args[1]))] + continuation(form("variable", out))
            if name == "send_after" and len(args) == 3:
                timeout = self.term(args[0])
                if timeout != form("literal", form("integer", 0)):
                    raise Unsupported("only zero-delay send_after is modeled")
                return [form("send-after", out, self.term(args[1]), self.term(args[2]))] + continuation(form("variable", out))
            if name == "cancel_timer" and len(args) == 1:
                return [form("cancel-timer", out, self.term(args[0]))] + continuation(form("variable", out))
            if name in ("+", "==", "=:=") and len(args) == 2:
                operation = "add" if name == "+" else "equal"
                return [form("builtin", out, operation, [self.term(arg) for arg in args])] + continuation(form("variable", out))
            raise Unsupported("unsupported Erlang call: " + str(name))
        if kind == "receive":
            cases = node.get("cases", [])
            timeout = node.get("timeout", {})
            if len(cases) != 1:
                raise Unsupported("only one-clause receives are supported")
            case = cases[0]
            pattern = case.get("pattern", {})
            guard = case.get("guard", {})
            reference_guard = (
                guard.get("kind") == "remote_call"
                and guard.get("module") == "Erlang.erlang"
                and guard.get("name") == "is_reference"
                and guard.get("purity") == "pure"
                and len(guard.get("args", [])) == 1
                and variable(guard["args"][0]) == variable(node.get("message", {}))
            )
            true_guard = (guard.get("kind") == "return"
                          and guard.get("values") == [{"kind": "atom", "value": "true", "span": []}])
            if not true_guard and not reference_guard:
                raise Unsupported("receive guard is unsupported")
            out = self.fresh()
            extended = dict(env)
            binders = case.get("vars", [])
            if reference_guard:
                if (pattern.get("kind") != "var" or len(binders) != 1
                        or variable(binders[0]) != variable(pattern)):
                    raise Unsupported("is_reference guard is not bound to its receive pattern")
                extended[variable(pattern)] = form("variable", out)
                selector = form("reference")
            elif pattern.get("kind") == "var":
                if binders == []:
                    pass
                elif len(binders) == 1 and variable(binders[0]) == variable(pattern):
                    extended[variable(pattern)] = form("variable", out)
                else:
                    raise Unsupported("receive binder metadata differs from pattern")
                selector = form("any")
            elif pattern.get("kind") in ("atom", "integer"):
                if binders != []:
                    raise Unsupported("literal receive must not bind variables")
                selector = form("equals", self.value(pattern, {}))
            elif pattern.get("kind") == "tuple":
                if binders != []:
                    raise Unsupported("tuple receive binders are outside the probe fragment")
                selector = self.receive_selector(pattern, env)
            else:
                raise Unsupported("receive pattern is unsupported")
            if timeout.get("kind") == "atom" and timeout.get("value") == "infinity":
                body = self.compile(case["body"], extended, module, continuation, depth - 1)
                return [form("receive", out, selector)] + body
            if timeout.get("kind") == "integer" and timeout.get("value") == 0:
                match_body = self.compile(case["body"], extended, module, continuation, depth - 1)
                after = node.get("after", {})
                after_values = after.get("values", []) if after.get("kind") == "return" else []
                if len(after_values) != 1:
                    raise Unsupported("zero-timeout after branch must return one value")
                timeout_value = self.value(after_values[0], env)
                timeout_body = continuation(timeout_value)
                return [form("receive-timeout", out, selector, match_body,
                             self.term(timeout_value), timeout_body)]
            raise Unsupported("only infinite and zero-timeout receives are supported")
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
    # A closed program with no function values has no table. A named table
    # must still identify exactly one dispatcher.
    if table is None and not tables:
        table = ""
    elif not isinstance(table, str) or tables.count(table) != 1:
        raise Unsupported("law function table is absent or ambiguous")
    compiler = Compiler(files, table)
    return compiler.call_source(module, ensures["name"], [],
                                lambda result: [form("return", compiler.term(result))], 256)


def compile_function(request, module, name):
    if request.get("version") != "1.0" or not isinstance(request.get("files"), list):
        raise Unsupported("invalid protocol request")
    files = request["files"]
    tables = [file.get("module") + "." + item.get("name") for file in files
              for item in file.get("contents", []) if item.get("kind") == "fun_table"
              and isinstance(file.get("module"), str) and isinstance(item.get("name"), str)]
    if len(tables) > 1:
        raise Unsupported("closed function requires one unambiguous function table")
    compiler = Compiler(files, tables[0] if tables else "Erlang.program.fun_table")
    return compiler.call_closed_function(module, name)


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
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--law")
    target.add_argument("--function")
    parser.add_argument("--fuel", type=int, default=32)
    parser.add_argument("--host", default=os.environ.get("LYNX_SHEN_HOST"))
    args = parser.parse_args()
    try:
        if not args.host or not 0 <= args.fuel <= 64:
            raise Unsupported("a host and fuel between 0 and 64 are required")
        request = json.loads(args.request.read_text())
        if args.function:
            code = compile_function(request, args.module, args.function)
            expression = (f'(do (set *hush* false) '
                          f'(pr (cc.diagnostic (cc.start {encode(code)}) {args.fuel})))')
            result = subprocess.run([args.host, "eval", "-q", "-l", str(ROOT / "shen/concurrent.shen"), "-e", expression],
                                    text=True, capture_output=True, timeout=30)
            if result.returncode != 0:
                raise Unsupported("explorer failed: " + result.stderr.strip())
            diagnostic = shen_list_items(result.stdout.strip().splitlines()[-1])
            if len(diagnostic) != 7 or diagnostic[0] != "diagnostic":
                raise Unsupported("explorer returned an invalid diagnostic")
            summary = shen_list_items(diagnostic[1])
            if len(summary) != 6 or summary[0] != "summary":
                raise Unsupported("explorer returned an invalid summary")
            result = {"status": "explored", "accepted": False,
                      "terminal_runs": int(summary[1]), "deadlocks": int(summary[2]),
                      "cutoffs": int(summary[3]), "blocked": int(summary[4]),
                      "root_values_shen": summary[5],
                      "root_receive_witnesses_shen": diagnostic[2],
                      "root_outcomes_shen": diagnostic[3],
                      "scheduler_witnesses_shen": diagnostic[4],
                      "persistent_commit_after_root_exit": diagnostic[5] == "yes",
                      "persistent_serialization_invariant": diagnostic[6] == "yes"}
            print(json.dumps(result))
        else:
            print(json.dumps(probe(request, args.module, args.law, args.host, args.fuel)))
    except (Unsupported, ValueError, OSError, KeyError, TypeError, AttributeError, IndexError,
            subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "unsupported", "accepted": False, "reason": str(error)}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
