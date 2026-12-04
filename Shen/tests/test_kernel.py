"""Adversarial checks of the Shen certificate boundary on actual leanJ data.

These are executable regression checks, not a proof of the checker's soundness.
The positive fixture is Lynx's original sum.json, including its dynamic laws.
"""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
SHEN = ROOT / "Shen"
sys.path.insert(0, str(SHEN / "scripts"))
from runner import MODULES

HOST = Path(os.environ.get("LYNX_SHEN_HOST", os.environ.get(
    "ERLANG_SHEN_HOST", str(SHEN / ".tools/shen-jit/build/shen-jit"))))
NATIVE = os.environ.get("LYNX_SHEN_CHECKER")


class Symbol(str):
    pass


def node(tag, *args):
    return [Symbol(tag), *args]


def sexp(value):
    if isinstance(value, Symbol):
        if not value or any(char.isspace() or char in '()"' for char in value):
            raise ValueError("invalid controlled symbol")
        return str(value)
    if isinstance(value, str):
        return "(jb (" + " ".join(str(byte) for byte in value.encode("utf-8")) + "))"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, list):
        return "(" + " ".join(sexp(part) for part in value) + ")"
    raise TypeError(type(value))


def json_data(value):
    if value is None:
        return Symbol("jnull")
    if isinstance(value, bool):
        return Symbol("jtrue" if value else "jfalse")
    if isinstance(value, str):
        return value
    if isinstance(value, int):
        return node("ji", str(value))
    if isinstance(value, list):
        return node("ja", [json_data(part) for part in value])
    if isinstance(value, dict):
        return node("jo", [[key, json_data(part)] for key, part in value.items()])
    raise TypeError(type(value))


def var(name=0):
    return {"kind": "var", "name": name, "span": []}


def atom(name):
    return {"kind": "atom", "value": name, "span": []}


def integer(value):
    return {"kind": "integer", "value": value, "span": []}


def map_literal(entries):
    return {"kind": "map",
            "entries": [{"key": key, "value": value} for key, value in entries],
            "span": []}


def returned(value):
    return {"kind": "return", "values": [value], "span": []}


def bind(computation, name, body):
    return {"kind": "bind", "vars": [var(name)], "computation": computation,
            "body": body, "span": []}


def remote(name, *args, module="Erlang.erlang"):
    return {"kind": "remote_call", "module": module, "name": name,
            "args": list(args), "purity": "pure", "span": []}


def local(name, *args):
    return {"kind": "local_call", "name": name, "args": list(args), "span": []}


def definition(name, arity, body):
    return {"kind": "def", "name": name, "params": [var(i) for i in range(arity)],
            "body": body, "purity": "pure", "span": []}


def theorem(name, params, requires=None, ensures="ensures"):
    result = {"kind": "theorem", "name": name, "params": list(params),
              "ensures": {"name": ensures, "purity": "pure"},
              "proof": {"source": "(normalize)", "indentation": 0, "span": []},
              "span": []}
    if requires is not None:
        result["requires"] = {"name": requires, "purity": "pure"}
    return result


def fixture(arity=0, body=None, requires=None, extra_definitions=()):
    params = [f"x{i}" for i in range(arity)]
    definitions = [definition("ensures", arity, returned(atom("true")) if body is None else body)]
    if requires is not None:
        definitions.append(definition("requires", arity, requires))
    definitions.extend(extra_definitions)
    return {"version": "1.0", "files": [
        {"module": "Erlang.subject", "file": "test.erl", "imports": ["Erlang.erlang"],
         "contents": definitions},
        {"module": "Erlang.subject.laws", "file": "test.erl", "imports": ["Erlang.subject"],
         "contents": [theorem("law", params, "requires" if requires is not None else None)]},
    ]}


def apply_fixture():
    program = fixture()
    source, laws = program["files"]
    source["dispatcher_purity"] = "apply"
    callback = {"kind": "function", "external": False, "module": "subject",
                "name": "callback", "arity": 0, "captures": [], "span": []}
    source["contents"][0]["dispatches"] = True
    source["contents"][0]["body"] = {
        "kind": "bind", "vars": [var(0)], "computation": returned(callback),
        "body": {"kind": "fun_call", "function": var(0), "args": [], "span": []},
        "span": []}
    source["contents"].append(definition("target", 0, local("target_helper")))
    source["contents"].append(
        definition("target_helper", 0, remote("is_integer", integer(7))))
    laws["contents"][0]["ensures"]["dispatches"] = True
    laws["contents"][0]["table"] = "Erlang.program.fun_table"
    entry = {"module": "subject", "name": "callback", "captures": [], "args": [],
             "body": remote("target", module="Erlang.subject"), "purity": "pure", "span": []}
    program["files"].append({
        "module": "Erlang.program", "file": "program.lean", "imports": ["Erlang.subject"],
        "contents": [{"kind": "fun_table", "name": "fun_table", "entries": [entry], "span": []}],
    })
    return program


def higher_order_apply_proof():
    module = "Erlang.higher_order"
    requirement = "map_returns_list_requires"
    ensure = "map_returns_list_ensures"
    mapper = "map"
    callback = "callback"
    head = node("ev-var", "head")
    tail = node("ev-var", "tail")
    cb = node("ev-var", callback)
    true = node("ev-atom", "true")
    nil = node("ev-nil")

    def function(name):
        return node("ev-function", Symbol("jfalse"), "higher_order", name, "1", [])

    identity = function("-map_returns_list_requires/2-fun-1-")
    wrapped = function("-map_returns_list_requires/2-fun-0-")

    def returns(name, args, result, source=module):
        return node("returns", source, name, args, result)

    def ensure_prop(list_value, callback_value, result=true):
        return returns(ensure, [list_value, callback_value], result)

    def map_prop(list_value, callback_value, result):
        return returns(mapper, [list_value, callback_value], result)

    nil_args = [nil, cb]
    nil_proof = node("intro", node("exists-intro", nil,
        node("and-intro", node("evaluate"), node("evaluate"))))

    input_cons = node("ev-cons", head, tail)
    cons_req = returns(requirement, [input_cons, cb], true)
    proper_cons = returns("proper_list", [input_cons], true)
    proper_tail = returns("proper_list", [tail], true)
    member_list = node("ev-cons", identity, node("ev-cons", wrapped, nil))
    member_fact = returns("member", [cb, member_list], true, "Erlang.lists")

    def callback_case(function_value, mapped_head):
        tail_req = returns(requirement, [tail, function_value], true)
        tail_mapped = node("ev-var", "__shen_mapped")
        tail_out = node("ev-var", "tail_output")
        tail_body = node("exists", "__shen_mapped", node("and",
            map_prop(tail, function_value, tail_mapped),
            ensure_prop(tail, function_value)))
        tail_application = node("apply", tail_req, node("hypothesis"), node("evaluate"))

        current_mapped = node("ev-cons", mapped_head, tail_out)
        current_map = map_prop(input_cons, function_value, current_mapped)
        current_ensure = ensure_prop(input_cons, function_value)
        tail_map_fact = map_prop(tail, function_value, tail_out)
        tail_ensure_fact = ensure_prop(tail, function_value)
        current_proof = node("with-fact", tail_map_fact,
            node("and-left", tail_ensure_fact, node("hypothesis")),
            node("exists-intro", current_mapped,
                node("and-intro", node("evaluate"),
                    node("with-fact", current_map, node("evaluate"), node("evaluate")))))
        tail_elimination = node("exists-elim", tail_body, "tail_output",
                                tail_application, current_proof)
        return node("with-fact", proper_tail, node("list-predicate-tail"), tail_elimination)

    identity_output = callback_case(identity, head)
    wrapped_output = callback_case(wrapped, node("ev-tuple", [head]))
    cons_body = node("intro", node("with-fact", proper_cons,
        node("andalso-part", "left", cons_req, node("hypothesis")),
        node("with-fact", member_fact,
            node("andalso-part", "right", cons_req, node("hypothesis")),
            node("member-cases", callback, [identity_output, wrapped_output]))))
    other = node("vacuous")
    induction = node("induct-list", "head", "tail", nil_proof, cons_body, other)
    return node("apply-map-list", induction)


def key_table(program, certificate=None):
    return [[file["module"], declaration["name"], len(declaration["params"]),
             node("normalize") if certificate is None else certificate]
            for file in program["files"] for declaration in file["contents"]
            if declaration["kind"] == "theorem"]


@unittest.skipUnless(HOST.is_file() or NATIVE, "set LYNX_SHEN_HOST to the Shen/JIT executable")
class KernelBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="lynx-shen-kernel-")
        self.directory = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def verify(self, program, certificate=None, table=None):
        program_path = self.directory / "request.sexp"
        proof_path = self.directory / "proofs.sexp"
        program_path.write_text(sexp(json_data(program)) + "\n")
        proof_path.write_text(sexp(key_table(program, certificate) if table is None else table) + "\n")
        request = node("request", list(str(program_path).encode("utf-8")),
                       list(str(proof_path).encode("utf-8")))
        if NATIVE:
            command = [NATIVE]
        else:
            command = [str(HOST), "eval", "-q"]
            for source in MODULES:
                command += ["-l", str(SHEN / "shen" / source)]
            command += ["-e", "(sd.main)"]
        result = subprocess.run(command, input=sexp(request) + "\n", text=True,
                                capture_output=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        verdicts = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        self.assertEqual(len(verdicts), 1, result.stdout + result.stderr)
        return verdicts[0]

    def verified(self, *args, **kwargs):
        result = self.verify(*args, **kwargs)
        self.assertEqual(result["status"], "verified", result)
        return result

    def rejected(self, *args, **kwargs):
        result = self.verify(*args, **kwargs)
        self.assertEqual(result["status"], "rejected", result)
        return result

    def test_integer_expression_relation_is_typed_scoped_and_exhaustive(self):
        program = fixture(arity=3)
        first, step, last = (node("ev-var", name) for name in ("x0", "x1", "x2"))
        boundary = node("ev-add", first, node("ev-neg", step))
        split = node("cases-integer-expression-relation", boundary, last,
                     node("normalize"), node("normalize"))
        certificate = node("cases-integer", "x0",
            node("cases-integer", "x1",
                node("cases-integer", "x2", split, node("normalize")), node("normalize")),
            node("normalize"))
        self.verified(program, certificate)
        untyped = node("cases-integer", "x0",
            node("cases-integer", "x2", split, node("normalize")), node("normalize"))
        self.rejected(program, untyped)
        same = node("cases-integer-expression-relation", first, first,
                    node("normalize"), node("normalize"))
        self.rejected(program, node("cases-integer", "x0", same, node("normalize")))
        incomplete = node("cases-integer-expression-relation", boundary, last,
                          node("normalize"), node("vacuous"))
        bad = node("cases-integer", "x0",
            node("cases-integer", "x1",
                node("cases-integer", "x2", incomplete, node("normalize")), node("normalize")),
            node("normalize"))
        self.rejected(program, bad)

    def test_dispatching_mutual_closed_nested_apply(self):
        program = apply_fixture()
        source, laws, table = program["files"]
        table["dispatcher_purity"] = "apply"
        callback = {"kind": "function", "external": False, "module": "subject",
                    "name": "callback", "arity": 1, "captures": [], "span": []}
        invoke = bind(returned(callback), 1,
                      {"kind": "fun_call", "function": var(1),
                       "args": [integer(0)], "span": []})
        first = definition("first", 1, {"kind": "match", "expressions": [var(0)],
            "cases": [{"patterns": [integer(0)], "body": returned(atom("true")), "span": []},
                      {"patterns": [integer(1)], "body": invoke, "span": []}], "span": []})
        second = definition("second", 1, local("first", var(0)))
        first["dispatches"] = second["dispatches"] = True
        source["contents"] = [source["contents"][0], {"kind": "mutual", "purity": "pure",
            "dispatches": True, "defs": [first, second], "span": []}]
        source["contents"][0]["body"] = local("first", integer(1))
        entry = table["contents"][0]["entries"][0]
        entry["args"] = [var(0)]
        entry["dispatches"] = True
        entry["body"] = dict(remote("second", var(0), module="Erlang.subject"), dispatches=True)
        proof = node("apply-normalize")
        self.verified(program, proof)

        for change in ("group", "member", "missing_table", "source_dispatcher",
                       "program_dispatcher", "effectful_member", "effectful_callback"):
            with self.subTest(change=change):
                bad = copy.deepcopy(program)
                group = bad["files"][0]["contents"][1]
                if change == "group":
                    group["dispatches"] = False
                elif change == "member":
                    group["defs"][0]["dispatches"] = False
                elif change == "missing_table":
                    bad["files"][2]["contents"] = []
                elif change == "source_dispatcher":
                    bad["files"][0]["dispatcher_purity"] = "sequential"
                elif change == "program_dispatcher":
                    bad["files"][2]["dispatcher_purity"] = "sequential"
                elif change == "effectful_member":
                    group["defs"][1]["body"] = dict(remote("put", atom("key"), integer(1)), purity="sequential")
                else:
                    source_file, _, table_file = bad["files"]
                    update = dict(remote("put", atom("key"), var(0)), purity="sequential")
                    source_file["contents"].append(dict(definition("update", 1, update),
                                                        purity="sequential"))
                    selected = table_file["contents"][0]["entries"][0]
                    selected.pop("dispatches")
                    selected["purity"] = "sequential"
                    selected["body"] = dict(remote("update", var(0), module="Erlang.subject"),
                                            purity="sequential")
                self.rejected(bad, proof)

    def test_binary64_constants_preserve_exact_and_loose_equality(self):
        def float_literal(negative, exponent, fraction):
            return {"kind": "float", "negative": negative, "exponent": exponent,
                    "fraction": fraction, "span": []}

        positive_zero = float_literal(False, 0, 0)
        negative_zero = float_literal(True, 0, 0)
        limit = float_literal(False, 1076, 0)
        for op, left, right, accepted in (
            ("==", positive_zero, negative_zero, True),
            ("=:=", positive_zero, negative_zero, False),
            ("==", integer(0), negative_zero, True),
            ("==", integer(2**53), limit, True),
            ("==", integer(2**53 + 1), limit, False),
            ("=:=", integer(2**53), limit, False),
            ("==", integer(0), float_literal(False, 0, 1), False),
            ("==", integer(-1), float_literal(True, 1023, 0), True),
        ):
            with self.subTest(op=op, left=left, right=right):
                program = fixture(body=remote(op, left, right))
                (self.verified if accepted else self.rejected)(program)

        invalid = float_literal(False, 2047, 0)
        self.rejected(fixture(body=remote("is_float", invalid)))
        invalid = float_literal(False, 0, 2**52)
        self.rejected(fixture(body=remote("is_float", invalid)))

    def test_bounded_integer_guard_checks_exact_range_and_bound_types(self):
        limit = 2**100 + 1
        for value, lower, upper, accepted in (
            (limit, limit, limit, True),
            (limit + 1, limit, limit, False),
            (limit, limit + 1, limit, False),
            (-limit, -limit, 0, True),
        ):
            program = fixture(body=remote("is_integer", integer(value), integer(lower), integer(upper)))
            (self.verified if accepted else self.rejected)(program)
        invalid = remote("is_integer", atom("not_integer"), atom("invalid_bound"), integer(1))
        self.verified(fixture(body=returned(atom("false")), requires=invalid), node("vacuous"))

    def test_float_case_split_preserves_the_original_argument_domain(self):
        requirement = remote("is_float", var(0))
        program = fixture(1, remote("is_number", var(0)), requirement)
        proof = node("cases-float", "x0", node("normalize"), node("vacuous"))
        self.verified(program, proof)
        self.rejected(program, node("normalize"))
        self.rejected(program, node("cases-float", "free", node("normalize"), node("vacuous")))
        self.rejected(program, node("cases-float", "x0", node("normalize"), node("normalize")))
        self.rejected(fixture(1, remote("is_number", var(0))), proof)
        self.rejected(fixture(1, remote("is_integer", var(0)), requirement), proof)

    def test_port_guard_preserves_unconstrained_arguments(self):
        def not_port(argument):
            return {
                "kind": "bind", "vars": [var("result")],
                "computation": remote("is_port", argument),
                "body": remote("=:=", var("result"), atom("false")), "span": [],
            }

        self.verified(fixture(body=not_port(integer(8))))
        self.verified(fixture(body=not_port(atom("ordinary"))))
        clause = fixture(1, not_port(var(0)), remote("is_integer", var(0)))
        split = node("cases-integer", "x0", node("normalize"), node("vacuous"))
        self.verified(clause, split)

        arbitrary = fixture(1, not_port(var(0)))
        self.rejected(arbitrary)
        self.rejected(arbitrary, node("cases-integer", "x0", node("normalize"), node("normalize")))
        self.rejected(fixture(1, returned(atom("false")), remote("is_port", var(0))),
                      node("vacuous"))

    def test_binary_builtins_from_translated_remote_calls(self):
        encoded = remote("encode_unsigned", integer(2**64 + 255), module="Erlang.binary")
        last = remote("last", var("binary"), module="Erlang.binary")
        comparison = remote("=:=", var("byte"), integer(255))
        body = {"kind": "bind", "vars": [var("binary")], "computation": encoded,
                "body": {"kind": "bind", "vars": [var("byte")], "computation": last,
                         "body": comparison, "span": []}, "span": []}
        program = fixture(body=body)
        program["files"][0]["imports"].append("Erlang.binary")
        self.verified(program)
        comparison["args"][1] = integer(0)
        self.rejected(program)

    def test_float_format_proofs_use_the_selected_rounding(self):
        def binary(text):
            return {"kind": "bitstring", "bytes": list(text.encode("ascii")),
                    "last_bits": 0, "span": []}

        for mode, correct, incorrect in (
            ("scientific", "1.2e+00", "1.3e+00"),
            ("decimals", "1.3", "1.2"),
            ("short", "1.25", "1.250"),
        ):
            option = atom(mode) if mode == "short" else {
                "kind": "tuple", "elements": [atom(mode), integer(1)], "span": [],
            }
            options = {"kind": "cons", "head": option, "tail": {"kind": "nil", "span": []},
                       "span": []}
            compare = remote("=:=", var("formatted"), binary(correct))
            body = {
                "kind": "bind", "vars": [var("input")], "span": [],
                "computation": remote("binary_to_float", binary("1.25")),
                "body": {
                    "kind": "bind", "vars": [var("formatted")], "span": [],
                    "computation": remote("float_to_binary", var("input"), options),
                    "body": compare,
                },
            }
            with self.subTest(mode=mode):
                self.verified(fixture(body=body))
                compare["args"][1] = binary(incorrect)
                self.rejected(fixture(body=body))

    def test_all_map_orders_checks_every_reachable_permutation(self):
        entries = [(atom("a"), integer(1)), (atom("b"), integer(1))]
        identical_values = {
            "kind": "bind", "vars": [var("values")],
            "computation": remote("values", map_literal(entries), module="Erlang.maps"),
            "body": remote("==", var("values"),
                           {"kind": "cons", "head": integer(1),
                            "tail": {"kind": "cons", "head": integer(1),
                                     "tail": {"kind": "nil", "span": []}},
                            "span": []}),
            "span": [],
        }
        program = fixture(body=identical_values)
        program["files"][0]["imports"].append("Erlang.maps")
        self.verified(program, node("all-map-orders"))

        ordered_values = copy.deepcopy(identical_values)
        ordered_values["computation"]["args"][0] = map_literal(
            [(atom("a"), integer(1)), (atom("b"), integer(2))])
        ordered_values["body"]["args"][1]["tail"]["head"] = integer(2)
        failing = fixture(body=ordered_values)
        failing["files"][0]["imports"].append("Erlang.maps")
        self.rejected(failing, node("all-map-orders"))

        parameterized = fixture(1, remote("values", var(0), module="Erlang.maps"))
        parameterized["files"][0]["imports"].append("Erlang.maps")
        self.rejected(parameterized, node("all-map-orders"))

    def test_all_map_orders_preserves_the_original_requirement_per_assignment(self):
        def key_equality(entries, expected):
            keys = remote("keys", map_literal(entries), module="Erlang.maps")
            expected_list = {"kind": "nil", "span": []}
            for value in reversed(expected):
                expected_list = {"kind": "cons", "head": value,
                                 "tail": expected_list, "span": []}
            return bind(keys, "order", remote("==", var("order"), expected_list))

        first = [(atom("a"), integer(1)), (atom("b"), integer(2))]
        same_map_requirement = key_equality(first, [atom("a"), atom("b")])
        same_map = fixture(body=key_equality(first, [atom("a"), atom("b")]),
                           requires=same_map_requirement)
        same_map["files"][0]["imports"].append("Erlang.maps")
        # The requirement is true for one iteration order and false for the
        # other. The conclusion is false in the latter order, so the checker
        # must apply the original implication under each shared assignment.
        self.verified(same_map, node("all-map-orders"))

        wrong_same_map = copy.deepcopy(same_map)
        wrong_same_map["files"][0]["contents"][0]["body"] = key_equality(
            first, [atom("b"), atom("a")])
        self.rejected(wrong_same_map, node("all-map-orders"))

        second = [(atom("c"), integer(3)), (atom("d"), integer(4))]
        separate_maps = fixture(
            body=key_equality(second, [atom("c"), atom("d")]),
            requires=key_equality(first, [atom("a"), atom("b")]))
        separate_maps["files"][0]["imports"].append("Erlang.maps")
        # The conclusion's map has an independent enumeration choice. Its
        # reverse order violates the conclusion while the premise is true.
        self.rejected(separate_maps, node("all-map-orders"))

        pairs = remote("to_list", map_literal(first), module="Erlang.maps")
        expected_pairs = {"kind": "nil", "span": []}
        for key, value in reversed(first):
            expected_pairs = {"kind": "cons",
                              "head": {"kind": "tuple", "elements": [key, value], "span": []},
                              "tail": expected_pairs, "span": []}
        separate_observations = fixture(
            body=bind(pairs, "order", remote("==", var("order"), expected_pairs)),
            requires=same_map_requirement)
        separate_observations["files"][0]["imports"].append("Erlang.maps")
        self.rejected(separate_observations, node("all-map-orders"))

        exceptional_requirement = fixture(
            body=returned(atom("false")),
            requires={"kind": "raise", "class": "error",
                      "reason": atom("badarg"), "span": []})
        self.verified(exceptional_requirement, node("all-map-orders"))
        blocked_requirement = fixture(
            body=returned(atom("true")),
            requires=remote("mc_iterator", atom("not_a_map"),
                            module="Erlang.erts_internal"))
        blocked_requirement["files"][0]["imports"].append("Erlang.erts_internal")
        self.rejected(blocked_requirement, node("all-map-orders"))

    def test_all_map_orders_discovers_enumeration_of_comprehension_output(self):
        program = json.loads((ROOT / "test/fixtures/translations/named_locals.json").read_text())
        source = next(file for file in program["files"] if file["module"] == "Erlang.named_locals")
        source["contents"] = [definition for definition in source["contents"]
                              if definition.get("name") in {
                                  "map_to_map", "-map_to_map/1-lc$^0/1-"}]
        source["imports"] = ["Erlang.erlang", "Erlang.erts_internal", "Erlang.maps"]
        table_file = next(file for file in program["files"] if file["module"] == "Erlang.program")
        table_file["contents"][0]["entries"] = []

        entries = [(atom("a"), integer(1)), (atom("b"), integer(2))]
        transformed = bind(
            local("map_to_map", map_literal(entries)), "transformed",
            bind(remote("keys", var("transformed"), module="Erlang.maps"), "keys",
                 bind(remote("length", var("keys")), "count",
                      remote("==", var("count"), integer(2)))))
        source["contents"].append(definition("ensure", 0, transformed))
        program["files"].append({
            "module": "Erlang.named_locals.laws", "file": "map_orders_test.erl",
            "imports": ["Erlang.named_locals"],
            "contents": [theorem("law", [], ensures="ensure")],
        })
        self.verified(program, node("all-map-orders"))
        self.rejected(program, node("normalize"))

        ordered = copy.deepcopy(program)
        ensure = next(definition for definition in ordered["files"][0]["contents"]
                      if definition.get("name") == "ensure")
        ensure["body"]["body"]["body"] = remote("=:=", var("keys"), {
            "kind": "cons", "head": atom("a"),
            "tail": {"kind": "cons", "head": atom("b"),
                     "tail": {"kind": "nil", "span": []}}, "span": [],
        })
        self.rejected(ordered, node("all-map-orders"))

    def test_all_map_orders_checks_dispatch_inside_each_branch(self):
        program = apply_fixture()
        source = program["files"][0]
        source["imports"].append("Erlang.maps")
        helper = next(item for item in source["contents"] if item.get("name") == "target_helper")
        entries = map_literal([(atom("a"), integer(1)), (atom("b"), integer(2))])
        keys = remote("keys", entries, module="Erlang.maps")
        helper["body"] = bind(keys, "keys",
                              bind(remote("length", var("keys")), "count",
                                   remote("=:=", var("count"), integer(2))))
        self.verified(program, node("all-map-orders"))
        self.rejected(program, node("apply-normalize"))

        expected_order = {"kind": "cons", "head": atom("a"),
                          "tail": {"kind": "cons", "head": atom("b"),
                                   "tail": {"kind": "nil", "span": []}, "span": []},
                          "span": []}
        helper["body"] = bind(keys, "keys", remote("=:=", var("keys"), expected_order))
        self.rejected(program, node("all-map-orders"))

    def test_effectful_dispatch_requires_matching_row_body_and_target_markers(self):
        program = apply_fixture()
        source, laws, table = program["files"]
        source["dispatcher_purity"] = "sequential"
        expectation, target, _ = source["contents"]
        entry = table["contents"][0]["entries"][0]

        writer = {"kind": "function", "external": False, "module": "subject",
                  "name": "writer", "arity": 0, "captures": [], "span": []}
        target["body"] = bind(returned(writer), 0, {
            "kind": "fun_call", "function": var(0), "args": [], "span": [],
        })
        target["dispatches"] = True
        entry["dispatches"] = True
        entry["body"]["dispatches"] = True
        write = dict(remote("put", atom("key"), integer(7)), purity="sequential")
        source["contents"].append(dict(definition("write", 0, write), purity="sequential"))
        table["contents"][0]["entries"].append({
            **entry, "name": "writer", "dispatches": False, "purity": "sequential",
            "body": dict(remote("write", module="Erlang.subject"), purity="sequential"),
        })
        read = dict(remote("get", atom("key")), purity="sequential")
        expectation["body"] = bind(expectation["body"], 1, bind(
            read, 2, remote("=:=", var(2), integer(7))))
        expectation["purity"] = "sequential"
        laws["contents"][0]["ensures"]["purity"] = "sequential"
        proof = node("apply-normalize")
        self.verified(program, proof)

        for misleading in (entry, entry["body"], target):
            with self.subTest(misleading=misleading["kind"] if "kind" in misleading else "row"):
                misleading["dispatches"] = False
                try:
                    self.rejected(program, proof)
                finally:
                    misleading["dispatches"] = True

    def test_apply_certificate_is_closed_exact_and_callback_targets_are_checked(self):
        program = apply_fixture()
        self.verified(program, node("apply-normalize"))

        # Return proofs use the same validated dispatcher, not a supplied
        # dispatcher fact. A false target must not become a true return.
        returns = node("apply-returns", node("evaluate"))
        self.verified(program, returns)
        exact = node("returns", "Erlang.subject", "ensures", [], node("ev-atom", "true"))
        quantified = node("forall", "x", exact)
        scoped = node("apply-returns", node("with-scoped-aux", quantified,
                      node("forall-intro", "fresh", node("evaluate")),
                      node("forall-elim", quantified, node("ev-nil"), node("hypothesis"))))
        self.verified(program, scoped)
        helper_fact = node("returns", "Erlang.subject", "target_helper", [], node("ev-atom", "true"))
        with_helper = node("with-fact", helper_fact, node("evaluate"), node("evaluate"))
        self.verified(program, node("apply-returns-pure", [["Erlang.subject", "target_helper", 0]], with_helper))
        self.rejected(program, node("apply-returns-pure", [], with_helper))
        self.rejected(program, node("apply-returns-pure", [["Erlang.subject", "ensures", 0]], with_helper))
        self.rejected(program, node("apply-returns-pure", [["Erlang.erlang", "apply", 2]], with_helper))
        self.verified(program, node("apply-returns-pure",
                                   [["Erlang.erlang", "bsr", 2],
                                    ["Erlang.subject", "target_helper", 0]], with_helper))
        self.verified(program, node("apply-returns-checked", [],
                                   [["Erlang.subject", "ensures", 0]], node("evaluate")))
        self.rejected(program, node("apply-returns-checked", [],
                                   [["Erlang.erlang", "apply", 2]], node("evaluate")))
        unused_impure = copy.deepcopy(program)
        entries = unused_impure["files"][-1]["contents"][0]["entries"]
        entries.append({**entries[0], "name": "unused", "purity": "sequential",
                        "body": returned(atom("true"))})
        self.rejected(unused_impure, returns)
        false_target = copy.deepcopy(program)
        target = next(item for item in false_target["files"][0]["contents"]
                      if item.get("name") == "target_helper")
        target["body"] = returned(atom("false"))
        self.rejected(false_target, returns)
        self.rejected(false_target, scoped)

        split_program = copy.deepcopy(program)
        split_program["files"][1]["contents"][0]["params"] = ["x"]
        split_program["files"][0]["contents"][0]["params"] = [var(0)]
        branch = node("apply-returns", node("evaluate"))
        split = node("cases-list", "x", "h", "t", branch, branch, branch)
        self.verified(split_program, split)
        split_false = copy.deepcopy(split_program)
        target = next(item for item in split_false["files"][0]["contents"]
                      if item.get("name") == "target_helper")
        target["body"] = returned(atom("false"))
        self.rejected(split_false, split)
        vacuous = copy.deepcopy(split_program)
        vacuous["files"][0]["contents"].append(definition("requires", 1, returned(atom("false"))))
        vacuous["files"][1]["contents"][0]["requires"] = {"name": "requires", "purity": "pure"}
        self.verified(vacuous, node("apply-vacuous"))
        vacuous["files"][0]["contents"][-1]["body"] = returned(atom("true"))
        self.rejected(vacuous, node("apply-vacuous"))

        for certificate in (node("normalize"), node("vacuous"),
                            node("returns", node("refl"))):
            with self.subTest(certificate=certificate):
                self.rejected(program, certificate)

        wrong_table = copy.deepcopy(program)
        wrong_table["files"][1]["contents"][0]["table"] = "Erlang.other.fun_table"
        self.rejected(wrong_table, node("apply-normalize"))

        extra_table = copy.deepcopy(program)
        extra_table["files"][-1]["contents"].append(
            {"kind": "fun_table", "name": "fun_table", "entries": [], "span": []})
        self.rejected(extra_table, node("apply-normalize"))

        for field, bad_value in (("purity", "sequential"), ("dispatches", True)):
            with self.subTest(target_field=field):
                misleading = copy.deepcopy(program)
                helper = next(item for item in misleading["files"][0]["contents"]
                              if item.get("name") == "target_helper")
                helper[field] = bad_value
                self.rejected(misleading, node("apply-normalize"))

        nested = copy.deepcopy(program)
        helper = next(item for item in nested["files"][0]["contents"]
                      if item.get("name") == "target_helper")
        helper["body"] = local("hidden")
        hidden = definition("hidden", 0, returned(atom("true")))
        hidden["purity"] = "sequential"
        nested["files"][0]["contents"].append(hidden)
        self.rejected(nested, node("apply-normalize"))

        nested_dispatch = copy.deepcopy(nested)
        hidden = next(item for item in nested_dispatch["files"][0]["contents"]
                      if item.get("name") == "hidden")
        hidden["purity"] = "pure"
        hidden["dispatches"] = True
        self.rejected(nested_dispatch, node("apply-normalize"))

        cycle = copy.deepcopy(program)
        helper = next(item for item in cycle["files"][0]["contents"]
                      if item.get("name") == "target_helper")
        helper["body"] = {"kind": "orelse", "span": [],
                          "left": returned(atom("true")),
                          "right": local("target_helper")}
        self.verified(cycle, node("apply-normalize"))

        unsupported_builtin = copy.deepcopy(program)
        helper = next(item for item in unsupported_builtin["files"][0]["contents"]
                      if item.get("name") == "target_helper")
        helper["body"] = remote("put", atom("key"), integer(1))
        self.rejected(unsupported_builtin, node("apply-normalize"))

        imported = copy.deepcopy(program)
        source = imported["files"][0]
        source["imports"].append("Erlang.utility")
        target_helper = next(item for item in source["contents"]
                             if item.get("name") == "target_helper")
        target_helper["body"] = remote("inc", integer(7), module="Erlang.utility")
        imported["files"].insert(2, {
            "module": "Erlang.utility", "file": "utility.erl", "imports": ["Erlang.erlang"],
            "contents": [definition("inc", 1,
                                     remote("is_integer", var(0), module="Erlang.erlang"))],
        })
        self.verified(imported, node("apply-normalize"))
        no_import = copy.deepcopy(imported)
        no_import["files"][0]["imports"].remove("Erlang.utility")
        self.rejected(no_import, node("apply-normalize"))
        no_table_import = copy.deepcopy(program)
        program_file = next(file for file in no_table_import["files"]
                            if file["module"] == "Erlang.program")
        program_file["imports"].remove("Erlang.subject")
        self.rejected(no_table_import, node("apply-normalize"))

        quantified = copy.deepcopy(program)
        quantified["files"][0]["contents"][0]["params"] = [var(0)]
        quantified["files"][1]["contents"][0]["params"] = ["x"]
        ensured = next(item for item in quantified["files"][0]["contents"]
                       if item.get("name") == "ensures")
        ensured["params"] = [var(0)]
        self.rejected(quantified, node("apply-normalize"))

        precondition = copy.deepcopy(program)
        requirement = definition("requires", 0, returned(atom("true")))
        precondition["files"][0]["contents"].append(requirement)
        precondition["files"][1]["contents"][0]["requires"] = {
            "name": "requires", "purity": "pure"}
        self.verified(precondition, node("apply-normalize"))

        ensured = next(item for item in precondition["files"][0]["contents"]
                       if item.get("name") == "ensures")
        ensured["body"] = returned(atom("false"))
        self.rejected(precondition, node("apply-normalize"))
        requirement["body"] = returned(atom("false"))
        self.verified(precondition, node("apply-normalize"))

    def test_parameterized_higher_order_law_uses_finite_member_cases_and_list_induction(self):
        program = json.loads((ROOT / "test/fixtures/translations/higher_order.json").read_text())
        self.verified(program, higher_order_apply_proof())

        omitted_callback_case = copy.deepcopy(higher_order_apply_proof())
        cons = omitted_callback_case[1][4]
        member_cases = cons[1][3][3]
        member_cases[2] = member_cases[2][:1]
        self.rejected(program, omitted_callback_case)

        wrong_projection_source = copy.deepcopy(higher_order_apply_proof())
        cons = wrong_projection_source[1][4]
        cons[1][2][2][2] = "map_returns_list_ensures"
        self.rejected(program, wrong_projection_source)

        wrong_member_callback = copy.deepcopy(higher_order_apply_proof())
        cons = wrong_member_callback[1][4]
        member_fact = cons[1][3][1]
        member_fact[3][0] = node("ev-var", "not_callback")
        self.rejected(program, wrong_member_callback)

        captured_candidate = copy.deepcopy(program)
        captured_name = "-map_returns_list_requires/2-fun-1-"

        def add_capture(value):
            if isinstance(value, dict):
                if value.get("kind") == "function" and value.get("name") == captured_name:
                    value["captures"] = [integer(1)]
                for child in value.values():
                    add_capture(child)
            elif isinstance(value, list):
                for child in value:
                    add_capture(child)

        add_capture(captured_candidate)
        program_table = next(file for file in captured_candidate["files"]
                             if file["module"] == "Erlang.program")
        table_entry = next(entry for item in program_table["contents"]
                           if item.get("kind") == "fun_table"
                           for entry in item["entries"]
                           if entry["name"] == captured_name)
        table_entry["captures"] = [var("captured")]
        self.rejected(captured_candidate, higher_order_apply_proof())

        external_candidate = copy.deepcopy(program)

        def mark_callbacks_external(value):
            if isinstance(value, dict):
                if value.get("kind") == "function" and value.get("name") in {
                    "-map_returns_list_requires/2-fun-1-",
                    "-map_returns_list_requires/2-fun-0-",
                }:
                    value["external"] = True
                for child in value.values():
                    mark_callbacks_external(child)
            elif isinstance(value, list):
                for child in value:
                    mark_callbacks_external(child)

        mark_callbacks_external(external_candidate)
        self.rejected(external_candidate, higher_order_apply_proof())

        for certificate in (node("apply-map-list", node("normalize")),
                            node("apply-normalize")):
            self.rejected(program, certificate)

        mislabeled = copy.deepcopy(program)
        source = next(file for file in mislabeled["files"]
                      if file["module"] == "Erlang.higher_order")
        mapper = next(item for item in source["contents"]
                      if item.get("kind") == "def" and item.get("name") == "map")
        mapper["purity"] = "sequential"
        self.rejected(mislabeled, higher_order_apply_proof())

    def test_apply_map_list_rejects_source_ast_shape_mutations(self):
        original = json.loads((ROOT / "test/fixtures/translations/higher_order.json").read_text())
        certificate = higher_order_apply_proof()
        self.verified(original, certificate)

        def definitions(program, module):
            file = next(file for file in program["files"] if file["module"] == module)
            return file["contents"]

        def definition(program, module, name):
            return next(item for item in definitions(program, module)
                        if item.get("kind") == "def" and item.get("name") == name)

        mutations = []

        def mutate(label, edit):
            program = copy.deepcopy(original)
            edit(program)
            mutations.append((label, program))

        def wrong_callback_node(program):
            callback = definition(program, "Erlang.higher_order", "map")["body"]["cases"][1]["body"]["computation"]
            callback["kind"] = "remote_call"
            callback["module"] = "Erlang.erlang"
            callback["name"] = "apply"
            callback.pop("function")

        mutate("callback is no longer the source fun_call", wrong_callback_node)

        def wrong_recursive_target(program):
            bind_body = definition(program, "Erlang.higher_order", "map")["body"]["cases"][1]["body"]["body"]
            bind_body["computation"]["name"] = "reverse"

        mutate("cons clause recurses to another function", wrong_recursive_target)

        def wrong_cons_result_tail(program):
            bind = definition(program, "Erlang.higher_order", "map")["body"]["cases"][1]["body"]
            bind["body"]["body"]["values"][0]["tail"] = atom("improper_tail")

        mutate("cons clause discards the recursive list", wrong_cons_result_tail)

        def wrong_cons_result_binder(program):
            bind = definition(program, "Erlang.higher_order", "map")["body"]["cases"][1]["body"]
            result = bind["body"]["body"]["values"][0]
            result["tail"] = copy.deepcopy(bind["vars"][0])

        mutate("cons clause uses the callback result as the tail", wrong_cons_result_binder)

        def wrong_nil_result(program):
            nil_clause = definition(program, "Erlang.higher_order", "map")["body"]["cases"][0]
            nil_clause["body"]["values"] = [atom("not_nil")]

        mutate("nil clause does not return nil", wrong_nil_result)

        def wrong_map_dispatch_marker(program):
            definition(program, "Erlang.higher_order", "map")["dispatches"] = False

        mutate("map dispatch marker is missing", wrong_map_dispatch_marker)

        def wrong_requirement_operator(program):
            definition(program, "Erlang.higher_order", "map_returns_list_requires")["body"]["kind"] = "orelse"

        mutate("requirement is not andalso", wrong_requirement_operator)

        def wrong_list_predicate(program):
            predicate = definition(program, "Erlang.higher_order", "map_returns_list_requires")["body"]["left"]
            predicate["name"] = "is_list"

        mutate("requirement left operand is not proper_list", wrong_list_predicate)

        def wrong_member_source(program):
            member = definition(program, "Erlang.higher_order", "map_returns_list_requires")["body"]["right"]["body"]["body"]
            member["name"] = "delete"

        mutate("requirement right operand is not lists:member", wrong_member_source)

        def wrong_callback_candidate(program):
            member = definition(program, "Erlang.higher_order", "map_returns_list_requires")["body"]["right"]["body"]["body"]
            member["args"][1]["head"]["name"] = "not_a_callback"

        mutate("member candidate is not the mapped callback", wrong_callback_candidate)

        def wrong_ensure_predicate(program):
            check = definition(program, "Erlang.higher_order", "map_returns_list_ensures")["body"]["body"]
            check["name"] = "is_integer"

        mutate("expectation is not is_list", wrong_ensure_predicate)

        def wrong_ensure_map_input(program):
            map_call = definition(program, "Erlang.higher_order", "map_returns_list_ensures")["body"]["computation"]
            map_call["args"][0] = var(1)

        mutate("expectation maps a different input", wrong_ensure_map_input)

        def extra_dispatch_table(program):
            program["files"].append({
                "module": "Erlang.extra_program",
                "file": "extra_program.lean",
                "imports": [],
                "contents": [{"kind": "fun_table", "name": "other_table", "entries": []}],
            })

        mutate("dispatcher has another program table", extra_dispatch_table)

        def impure_callback_entry(program):
            table = next(entry for file in program["files"] if file["module"] == "Erlang.program"
                         for item in file["contents"] if item.get("kind") == "fun_table"
                         for entry in item["entries"]
                         if entry["name"] == "-map_returns_list_requires/2-fun-1-")
            table["purity"] = "sequential"

        mutate("callback table entry is not pure", impure_callback_entry)

        for label, program in mutations:
            with self.subTest(label=label):
                self.rejected(program, certificate)

    def test_original_upstream_sum_fixture(self):
        program = json.loads((ROOT / "test/fixtures/translations/sum.json").read_text())
        table = [
            ["Erlang.sum.laws", "sum_empty", 0, node("normalize")],
            ["Erlang.sum.laws", "sum_singleton", 1,
             node("cases-integer", "x", node("normalize"), node("vacuous"))],
            ["Erlang.sum.laws", "sum_empty_again", 0,
             node("use", "Erlang.sum.laws", "sum_empty", 0)],
        ]
        result = self.verified(program, table=table)
        self.assertEqual(result["laws"], [
            {"module": "Erlang.sum.laws", "name": row[1], "arity": row[2]}
            for row in table
        ])

    def test_cutoff_is_valid_syntax_but_cannot_prove_a_return_or_vacuity(self):
        cutoff = {"kind": "cutoff", "span": []}
        unreachable = fixture(extra_definitions=[definition("limited", 0, cutoff)])
        self.verified(unreachable)
        self.rejected(fixture(body=local("limited"),
                              extra_definitions=[definition("limited", 0, cutoff)]))
        self.rejected(fixture(requires=cutoff), node("closed-root-vacuous"))
        self.rejected(fixture(extra_definitions=[
            definition("limited", 0, {**cutoff, "value": atom("true")})
        ]))

    def test_arbitrary_term_is_not_assumed_to_be_nonfunction(self):
        body = {"kind": "bind", "vars": [var(1)],
                "computation": remote("is_function", var(0)),
                "body": remote("==", var(1), atom("false")), "span": []}
        self.rejected(fixture(arity=1, body=body))

    def test_maps_iterator_badmap_is_catchable_but_opaque_iterators_are_not(self):
        def expects(input_value):
            return {"kind": "try", "vars": [var("iterator")],
                    "computation": remote("iterator", input_value, module="Erlang.maps"),
                    "body": returned(atom("false")),
                    "exception_vars": [var("class"), var("reason")],
                    "handler": returned(atom("true")), "span": []}

        self.verified(fixture(body=expects(integer(3))))
        self.rejected(fixture(body=expects(map_literal([]))))

    def test_return_judgment_uses_only_the_original_conditional_law(self):
        program = fixture(arity=1, requires=remote("is_integer", var()))
        law = program["files"][1]["contents"][0]
        law["ensures"]["name"] = "requires"
        # Symbolic is_integer is blocked, but P implies P without evaluating P.
        self.rejected(program)
        self.verified(program, node("returns", node("intro", node("hypothesis"))))
        # A changed conclusion, or omitting the original precondition, must fail.
        law["ensures"]["name"] = "ensures"
        self.rejected(program, node("returns", node("intro", node("hypothesis"))))
        del law["requires"]
        self.rejected(program, node("returns", node("hypothesis")))
        # An arbitrary return proposition in an elimination cannot be evaluated.
        fake = node("returns", "Erlang.erlang", "is_integer",
                    [node("ev-int", 1)], node("ev-atom", "true"))
        self.rejected(program, node("returns", node("apply", fake,
                     node("intro", node("hypothesis")), node("evaluate"))))

    def test_binary_refinement_resolves_disjoint_guard_in_original_law(self):
        requires = remote("is_binary", var())
        is_number = remote("is_number", var())
        expects = bind(is_number, "number", remote("not", var("number")))
        proof = node("cases-bitstring", "x0", node("normalize"), node("vacuous"), node("vacuous"))
        self.verified(fixture(arity=1, requires=requires, body=expects), proof)
        self.rejected(fixture(arity=1, requires=requires, body=is_number), proof)
        self.rejected(fixture(arity=1, body=expects), proof)
        for operator in ("/=", "=/="):
            unequal = remote(operator, var(), integer(0))
            self.verified(fixture(arity=1, requires=requires, body=unequal), proof)
        for operator in (">", ">="):
            self.verified(fixture(arity=1, requires=requires, body=remote(operator, var(), integer(0))), proof)
        self.rejected(fixture(arity=1, requires=requires, body=remote("<", var(), integer(0))), proof)
        left = {"kind": "tuple", "elements": [var()], "span": []}
        right = {"kind": "tuple", "elements": [integer(0)], "span": []}
        self.verified(fixture(arity=1, requires=requires, body=remote(">", left, right)), proof)
        self.rejected(fixture(arity=1, requires=requires, body=remote("<", left, right)), proof)
        self.rejected(fixture(arity=1, requires=requires, body=remote("not", var())), proof)

    def test_bitstring_refinement_preserves_arithmetic_exceptions(self):
        requires = remote("is_bitstring", var())
        proof = node("cases-bitstring", "x0", node("normalize"), node("normalize"), node("vacuous"))
        for operator in ("+", "-", "*", "/", "div", "band"):
            with self.subTest(operator=operator):
                catches_badarith = {
                    "kind": "try", "vars": [var("result")],
                    "computation": remote(operator, var(), integer(1)),
                    "body": returned(atom("false")), "exception_vars": [var("class"), var("reason")],
                    "handler": remote("=:=", var("reason"), atom("badarith")), "span": [],
                }
                self.verified(fixture(arity=1, requires=requires, body=catches_badarith), proof)
                catches_badarith["handler"] = remote("=:=", var("reason"), atom("badarg"))
                self.rejected(fixture(arity=1, requires=requires, body=catches_badarith), proof)

    def test_float_refinement_preserves_integer_only_arithmetic_exceptions(self):
        requires = remote("is_float", var())
        proof = node("cases-float", "x0", node("normalize"), node("vacuous"))
        catches_badarith = {
            "kind": "try", "vars": [var("result")],
            "body": returned(atom("false")), "exception_vars": [var("class"), var("reason")],
            "handler": remote("=:=", var("reason"), atom("badarith")), "span": [],
        }
        for operator in ("div", "rem", "band", "bor", "bxor", "bsl", "bsr"):
            with self.subTest(operator=operator):
                body = {**catches_badarith, "computation": remote(operator, var(), integer(1))}
                self.verified(fixture(arity=1, requires=requires, body=body), proof)
        body = {**catches_badarith, "computation": remote("bnot", var())}
        self.verified(fixture(arity=1, requires=requires, body=body), proof)
        body = {**catches_badarith, "computation": remote("+", var(), integer(1))}
        self.rejected(fixture(arity=1, requires=requires, body=body), proof)

    def test_refinements_preserve_numeric_conversions_and_identities(self):
        is_float = remote("is_float", var())
        float_proof = node("cases-float", "x0", node("normalize"), node("vacuous"))

        def returns_identity(operator):
            return bind(remote(operator, var()), "result", remote("=:=", var("result"), var()))

        for operator in ("+", "float"):
            self.verified(fixture(arity=1, requires=is_float, body=returns_identity(operator)), float_proof)

        is_nonnegative_integer = {
            "kind": "andalso", "left": remote("is_integer", var()),
            "right": remote(">=", var(), integer(0)), "span": [],
        }
        abs_proof = node("cases-integer", "x0",
                         node("cases-integer-bound", "x0", "0", node("vacuous"), node("normalize")),
                         node("vacuous"))
        self.verified(fixture(arity=1, requires=is_nonnegative_integer, body=returns_identity("abs")), abs_proof)
        self.rejected(fixture(arity=1, requires=remote("is_integer", var()), body=returns_identity("abs")), abs_proof)

        is_bitstring = remote("is_bitstring", var())
        bits_proof = node("cases-bitstring", "x0", node("normalize"), node("normalize"), node("vacuous"))
        for operator in ("abs", "float", "ceil", "floor", "round", "trunc"):
            with self.subTest(operator=operator):
                body = {
                    "kind": "try", "vars": [var("result")],
                    "computation": remote(operator, var()),
                    "body": returned(atom("false")), "exception_vars": [var("class"), var("reason")],
                    "handler": remote("=:=", var("reason"), atom("badarg")), "span": [],
                }
                self.verified(fixture(arity=1, requires=is_bitstring, body=body), bits_proof)

    def test_integer_identities_require_integer_evidence(self):
        requires = remote("is_integer", var())
        proof = node("cases-integer", "x0", node("normalize"), node("vacuous"))
        for operator, left, right, expected in (
            ("-", var(), var(), integer(0)),
            ("*", var(), integer(0), integer(0)),
            ("*", integer(0), var(), integer(0)),
            ("*", var(), integer(1), var()),
            ("*", integer(1), var(), var()),
        ):
            with self.subTest(operator=operator, left=left, right=right):
                body = bind(remote(operator, left, right), "r", remote("=:=", var("r"), expected))
                self.verified(fixture(arity=1, requires=requires, body=body), proof)
                self.rejected(fixture(arity=1, body=body), proof)

    def test_symbolic_integer_negation_agrees_with_negative_unit_operations(self):
        requires = remote("is_integer", var())
        proof = node("cases-integer", "x0", node("normalize"), node("vacuous"))
        negation = remote("-", var())
        for alternate in (
            remote("*", var(), integer(-1)),
            remote("*", integer(-1), var()),
            remote("div", var(), integer(-1)),
        ):
            with self.subTest(alternate=alternate):
                body = bind(negation, "expected", bind(alternate, "result",
                            remote("=:=", var("result"), var("expected"))))
                self.verified(fixture(arity=1, requires=requires, body=body), proof)
        twice = bind(negation, "minus", bind(remote("-", var("minus")), "result",
                     remote("=:=", var("result"), var())))
        self.verified(fixture(arity=1, requires=requires, body=twice), proof)
        self.rejected(fixture(arity=1, body=twice), proof)

    def test_integer_sum_with_nonnegative_delta_is_not_smaller(self):
        x, delta = var(0), var(1)
        both_integers = {
            "kind": "andalso", "left": remote("is_integer", x),
            "right": remote("is_integer", delta), "span": [],
        }
        requires = {
            "kind": "andalso", "left": both_integers,
            "right": remote(">=", delta, integer(0)), "span": [],
        }
        proof = node("cases-integer", "x0",
                     node("cases-integer", "x1",
                          node("cases-integer-bound", "x1", "0", node("vacuous"), node("normalize")),
                          node("vacuous")),
                     node("vacuous"))
        for op, expected in ((">=", "true"), ("<", "false")):
            body = bind(remote("+", x, delta), "sum",
                        bind(remote(op, var("sum"), x), "answer",
                             remote("=:=", var("answer"), atom(expected))))
            with self.subTest(operator=op):
                self.verified(fixture(arity=2, requires=requires, body=body), proof)
                self.rejected(fixture(arity=2, requires=both_integers, body=body), proof)
                self.rejected(fixture(arity=2, body=body), proof)

    def test_symbolic_integer_offsets_cancel_across_a_sum(self):
        def bind(computation, name, continuation):
            return {"kind": "bind", "vars": [var(name)], "computation": computation,
                    "body": continuation, "span": []}

        x, y = var(0), var(1)
        requires = {"kind": "andalso", "left": remote("is_integer", x),
                    "right": remote("is_integer", y), "span": []}
        for offset in (1, -1):
            body = bind(remote("+", x, y), "expected",
                        bind(remote("+", x, integer(offset)), "left",
                             bind(remote("+", y, integer(-offset)), "right",
                                  bind(remote("+", var("left"), var("right")), "result",
                                       remote("=:=", var("result"), var("expected"))))))
            program = fixture(arity=2, body=body, requires=requires)
            proof = node("cases-integer", "x0",
                         node("cases-integer", "x1", node("normalize"), node("vacuous")),
                         node("vacuous"))
            self.verified(program, proof)

    def test_a_symbolic_sum_uses_both_proved_lower_bounds(self):
        x, y = var(0), var(1)

        def andalso(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        def with_sum_at_least(bound):
            return {"kind": "bind", "vars": [var("sum")], "computation": remote("+", x, y),
                    "body": remote(">=", var("sum"), integer(bound)), "span": []}

        requires = andalso(remote("is_integer", x),
                           andalso(remote("is_integer", y),
                                   andalso(remote(">=", x, integer(100)),
                                           remote(">=", y, integer(100)))))
        proof = node("cases-integer", "x0",
                     node("cases-integer", "x1",
                          node("cases-integer-bound", "x0", "100", node("vacuous"),
                               node("cases-integer-bound", "x1", "100",
                                    node("vacuous"), node("normalize"))),
                          node("vacuous")),
                     node("vacuous"))
        self.verified(fixture(arity=2, body=with_sum_at_least(200), requires=requires), proof)
        self.rejected(fixture(arity=2, body=with_sum_at_least(201), requires=requires), proof)

        square_sum = {"kind": "bind", "vars": [var("square")],
                      "computation": remote("*", x, x),
                      "body": {"kind": "bind", "vars": [var("sum")],
                               "computation": remote("+", var("square"), y),
                               "body": remote(">=", var("sum"), integer(101)), "span": []},
                      "span": []}
        self.verified(fixture(arity=2, body=square_sum, requires=requires), proof)

    def test_symbolic_product_step_preserves_the_repeated_factor(self):
        factor, count = var(0), var(1)
        requires = {
            "kind": "andalso", "left": remote("is_integer", factor),
            "right": remote("is_integer", count), "span": [],
        }
        proof = node("cases-integer", "x0",
                     node("cases-integer", "x1", node("normalize"), node("vacuous")),
                     node("vacuous"))

        def statement(offset):
            return bind(remote("*", count, factor), "product",
                        bind(remote("-", var("product"), factor), "difference",
                             bind(remote("-", count, integer(offset)), "previous",
                                  bind(remote("*", factor, var("previous")), "expected",
                                       remote("=:=", var("difference"), var("expected"))))))

        self.verified(fixture(2, statement(1), requires=requires), proof)
        self.rejected(fixture(2, statement(2), requires=requires), proof)

        sum_body = bind(remote("*", count, factor), "product",
                        bind(remote("+", factor, var("product")), "sum",
                             bind(remote("+", count, integer(1)), "next",
                                  bind(remote("*", factor, var("next")), "expected",
                                       remote("=:=", var("sum"), var("expected"))))))
        self.verified(fixture(2, sum_body, requires=requires), proof)

        equivalent = bind(remote("*", count, factor), "product",
                          bind(remote("-", var("product"), factor), "difference",
                               bind(remote("-", factor), "negative",
                                    bind(remote("+", var("product"), var("negative")), "sum",
                                         remote("=:=", var("difference"), var("sum"))))))
        self.verified(fixture(2, equivalent, requires=requires), proof)

    def test_nonnegative_remainder_uses_scoped_parity_through_an_offset(self):
        n = var(0)
        body = {"kind": "bind", "vars": [var("offset")],
                "computation": remote("-", n, integer(1)),
                "body": {"kind": "bind", "vars": [var("rem")],
                         "computation": remote("rem", var("offset"), integer(2)),
                         "body": remote(">=", var("rem"), integer(0)), "span": []},
                "span": []}
        requires = {"kind": "andalso", "left": remote("is_integer", n),
                    "right": remote(">=", n, integer(1)), "span": []}
        proof = node("cases-integer", "x0",
                     node("cases-integer-bound", "x0", "1", node("vacuous"),
                          node("cases-integer-parity", "x0",
                               node("normalize"), node("normalize"))),
                     node("vacuous"))
        self.verified(fixture(arity=1, body=body, requires=requires), proof)
        self.rejected(fixture(arity=1, body=body), proof)

    def test_integer_negation_reverses_bounds_and_preserves_abs(self):
        def requires(operator, bound):
            return {
                "kind": "andalso", "left": remote("is_integer", var()),
                "right": remote(operator, var(), integer(bound)), "span": [],
            }

        from_five = node("cases-integer", "x0",
                         node("cases-integer-bound", "x0", "5", node("vacuous"), node("normalize")),
                         node("vacuous"))
        negation = remote("-", var())
        for comparison, verify in (("=<", self.verified), ("<", self.rejected)):
            body = bind(negation, "n", remote(comparison, var("n"), integer(-5)))
            verify(fixture(arity=1, requires=requires(">=", 5), body=body), from_five)

        negative = node("cases-integer", "x0",
                        node("cases-integer-sign", "x0", node("normalize"), node("vacuous")),
                        node("vacuous"))
        positive_negation = bind(negation, "n", remote(">", var("n"), integer(0)))
        self.verified(fixture(arity=1, requires=requires("<", 0), body=positive_negation), negative)
        abs_identity = bind(negation, "n", bind(remote("abs", var()), "a", remote("=:=", var("n"), var("a"))))
        self.verified(fixture(arity=1, requires=requires("<", 0), body=abs_identity), negative)

    def test_symbolic_integer_offsets_shift_bounds_in_both_operand_orders(self):
        requires = {
            "kind": "andalso", "left": remote("is_integer", var()),
            "right": remote(">=", var(), integer(5)), "span": [],
        }
        proof = node("cases-integer", "x0",
                     node("cases-integer-bound", "x0", "5", node("vacuous"), node("normalize")),
                     node("vacuous"))
        for addends in ((var(), integer(3)), (integer(3), var())):
            offset = remote("+", *addends)
            shifted = bind(offset, "shifted", remote("=<", integer(8), var("shifted")))
            too_strict = bind(offset, "shifted", remote("<", integer(8), var("shifted")))
            negated = bind(offset, "shifted", bind(remote("-", var("shifted")), "negated",
                           remote("=<", var("negated"), integer(-8))))
            self.verified(fixture(arity=1, requires=requires, body=shifted), proof)
            self.verified(fixture(arity=1, requires=requires, body=negated), proof)
            self.rejected(fixture(arity=1, requires=requires, body=too_strict), proof)

    def test_symbolic_integer_subtraction_cancels_with_its_original_operand(self):
        requires = {
            "kind": "andalso", "left": remote("is_integer", var(0)),
            "right": remote("is_integer", var(1)), "span": [],
        }
        proof = node("cases-integer", "x0",
                     node("cases-integer", "x1", node("normalize"), node("vacuous")),
                     node("vacuous"))

        def expects(expected):
            return bind(remote("-", var(0), var(1)), "difference",
                        bind(remote("+", var("difference"), var(1)), "sum",
                             remote("=:=", var("sum"), expected)))

        self.verified(fixture(arity=2, requires=requires, body=expects(var(0))), proof)
        self.rejected(fixture(arity=2, requires=requires, body=expects(var(1))), proof)
        self.rejected(fixture(arity=2, body=expects(var(0))), proof)

    def test_symbolic_integer_order_and_equality_use_a_shared_proven_cut(self):
        def andalso(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        types = andalso(remote("is_integer", var(0)), remote("is_integer", var(1)))
        bounds = andalso(remote("<", var(0), integer(9)), remote(">=", var(1), integer(9)))
        requires = andalso(types, bounds)
        proof = node("cases-integer", "x0", node("cases-integer", "x1",
                     node("cases-integer-bound", "x0", "9",
                          node("cases-integer-bound", "x1", "9", node("vacuous"), node("normalize")),
                          node("vacuous")), node("vacuous")), node("vacuous"))
        for operator in ("<", "/=", "=/="):
            condition = remote(operator, var(0), var(1))
            self.verified(fixture(arity=2, requires=requires, body=condition), proof)
            self.rejected(fixture(arity=2, requires=types, body=condition), proof)
        self.rejected(fixture(arity=2, requires=requires, body=remote(">", var(0), var(1))), proof)

    def test_literal_pattern_matches_integer_offset_at_a_proven_singleton(self):
        def conjunction(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        at_least_two = conjunction(remote("is_integer", var()), remote(">=", var(), integer(2)))
        requires = conjunction(at_least_two, remote("<", var(), integer(3)))
        body = bind(remote("-", var(), integer(2)), "offset",
                    {"kind": "match", "expressions": [var("offset")], "span": [], "cases": [
                        {"patterns": [integer(0)], "body": returned(atom("true")), "span": []},
                        {"patterns": [var("other")], "body": returned(atom("false")), "span": []},
                    ]})
        proof = node("cases-integer", "x0",
                     node("cases-integer-bound", "x0", "2", node("vacuous"),
                          node("cases-integer-bound", "x0", "3", node("normalize"),
                               node("vacuous"))), node("vacuous"))
        self.verified(fixture(arity=1, requires=requires, body=body), proof)
        self.rejected(fixture(arity=1, requires=at_least_two, body=body), proof)

    def test_symbolic_integer_product_compares_both_operand_orders(self):
        requires = {
            "kind": "andalso", "left": remote("is_integer", var(0)),
            "right": remote("is_integer", var(1)), "span": [],
        }
        proof = node("cases-integer", "x0",
                     node("cases-integer", "x1", node("normalize"), node("vacuous")),
                     node("vacuous"))

        def expects(left, right):
            return bind(remote("*", var(0), var(1)), "a",
                        bind(remote("*", left, right), "b", remote("=:=", var("a"), var("b"))))

        self.verified(fixture(arity=2, requires=requires, body=expects(var(1), var(0))), proof)
        self.rejected(fixture(arity=2, requires=requires, body=expects(var(0), var(0))), proof)
        self.rejected(fixture(arity=2, body=expects(var(1), var(0))), proof)

    def test_symbolic_integer_square_is_nonnegative(self):
        requires = remote("is_integer", var())
        proof = node("cases-integer", "x0", node("normalize"), node("vacuous"))

        def expects(operator, bound):
            return bind(remote("*", var(), var()), "square",
                        remote(operator, var("square"), integer(bound)))

        self.verified(fixture(arity=1, requires=requires, body=expects(">=", 0)), proof)
        self.rejected(fixture(arity=1, requires=requires, body=expects(">", 0)), proof)
        self.rejected(fixture(arity=1, requires=requires, body=expects("<", 0)), proof)
        self.rejected(fixture(arity=1, body=expects(">=", 0)), proof)

    def test_symbolic_integer_square_is_positive_away_from_zero(self):
        square = bind(remote("*", var(), var()), "square",
                      remote(">", var("square"), integer(0)))
        negative = remote("<", var(), integer(0))
        positive = remote(">=", var(), integer(1))

        def integers_satisfying(condition):
            return {"kind": "andalso", "left": remote("is_integer", var()),
                    "right": condition, "span": []}

        for condition, cut, below, at_least in (
            (negative, "0", "normalize", "vacuous"),
            (positive, "1", "vacuous", "normalize"),
        ):
            proof = node("cases-integer", "x0",
                         node("cases-integer-bound", "x0", cut, node(below), node(at_least)),
                         node("vacuous"))
            self.verified(fixture(arity=1, requires=integers_satisfying(condition),
                                  body=square), proof)
            self.rejected(fixture(arity=1, requires=remote("is_integer", var()),
                                  body=square), proof)

    def test_nonzero_square_differs_from_zero_using_a_sign_split(self):
        requires = {"kind": "andalso", "left": remote("is_integer", var()),
                    "right": remote("<", var(), integer(0)), "span": []}
        proof = node("cases-integer", "x0",
                     node("cases-integer-sign", "x0", node("normalize"), node("vacuous")),
                     node("vacuous"))
        for operator in ("=/=", "/="):
            expects = bind(remote("*", var(), var()), "square",
                           remote(operator, var("square"), integer(0)))
            self.verified(fixture(arity=1, requires=requires, body=expects), proof)
            self.rejected(fixture(arity=1, requires=remote("is_integer", var()),
                                  body=expects), proof)

    def test_two_symbolic_integer_factors_with_same_strict_sign_have_positive_product(self):
        def conjunction(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        typed = conjunction(remote("is_integer", var(0)), remote("is_integer", var(1)))
        body = bind(remote("*", var(0), var(1)), "product",
                    remote(">", var("product"), integer(0)))
        for operator, bound, negative in (("<", 0, True), (">=", 1, False)):
            requires = conjunction(
                typed, conjunction(remote(operator, var(0), integer(bound)),
                                   remote(operator, var(1), integer(bound))))
            def split(name, valid):
                other = node("vacuous")
                below, at_least = (valid, other) if negative else (other, valid)
                return node("cases-integer-bound", name, str(bound), below, at_least)

            proof = node("cases-integer", "x0",
                         node("cases-integer", "x1", split("x0", split("x1", node("normalize"))),
                              node("vacuous")),
                         node("vacuous"))
            self.verified(fixture(arity=2, requires=requires, body=body), proof)
            self.rejected(fixture(arity=2, requires=typed, body=body), proof)

    def test_symbolic_integer_product_of_opposite_signs(self):
        typed = {"kind": "andalso", "left": remote("is_integer", var(0)),
                 "right": remote("is_integer", var(1)), "span": []}
        for other_bound, comparison in ((0, "=<"), (1, "<")):
            signed = {"kind": "andalso", "left": remote("<", var(0), integer(0)),
                      "right": remote(">=", var(1), integer(other_bound)), "span": []}
            requires = {"kind": "andalso", "left": typed, "right": signed, "span": []}
            proof = node("cases-integer", "x0",
                         node("cases-integer", "x1",
                              node("cases-integer-bound", "x0", "0",
                                   node("cases-integer-bound", "x1", str(other_bound),
                                        node("vacuous"), node("normalize")),
                                   node("vacuous")), node("vacuous")), node("vacuous"))
            for a, b in ((0, 1), (1, 0)):
                def body(operator):
                    return bind(remote("*", var(a), var(b)), "product",
                                remote(operator, var("product"), integer(0)))

                self.verified(fixture(arity=2, requires=requires, body=body(comparison)), proof)
                self.rejected(fixture(arity=2, requires=requires, body=body(">")), proof)
                if other_bound == 0:
                    self.rejected(fixture(arity=2, requires=requires, body=body("<")), proof)

    def test_certificate_checks_bounded_symbolic_elements_in_a_return_fact(self):
        def conjunction(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        def pair(first, second):
            return {"kind": "tuple", "elements": [first, second], "span": []}

        requires = conjunction(
            remote("is_integer", var()),
            conjunction(remote(">=", var(), integer(2)), remote("<", var(), integer(3))))
        helper = definition("pair", 1, bind(remote("-", var(), integer(1)), "offset",
                                            returned(pair(var("offset"), var()))))
        expectation = bind(local("pair", var()), "result",
                           remote("=:=", var("result"), pair(integer(1), integer(2))))
        program = fixture(arity=1, requires=requires, body=expectation, extra_definitions=[helper])

        def certificate(first):
            value = node("ev-tuple", [node("ev-int", str(first)), node("ev-int", "2")])
            fact = node("returns", "Erlang.subject", "pair", [node("ev-var", "x0")], value)
            use_fact = node("intro", node("evaluate-with", fact, node("evaluate-known")))
            vacuous = node("vacuous")
            return node("returns", node("cases-integer", "x0",
                        node("cases-integer-bound", "x0", "2", vacuous,
                             node("cases-integer-bound", "x0", "3", use_fact, vacuous)),
                        vacuous))

        self.verified(program, certificate(1))
        self.rejected(program, certificate(2))

    def test_quantified_auxiliary_is_proved_before_use(self):
        program = fixture(arity=1, requires=remote("is_integer", var()))
        program["files"][1]["contents"][0]["ensures"]["name"] = "requires"
        def ret(name):
            return node("returns", "Erlang.subject", "requires",
                        [node("ev-var", name)], node("ev-atom", "true"))
        invariant = node("forall", "x", node("implies", ret("x"), ret("x")))
        induction = node("induct-list", "head", "tail", node("vacuous"),
                         node("vacuous"), node("intro", node("hypothesis")))
        specialized = node("forall-elim", invariant, node("ev-var", "x0"), node("hypothesis"))
        proof = node("returns", node("with-aux", invariant, induction, specialized))
        self.verified(program, proof)
        false_law = fixture(arity=1, body=returned(atom("false")),
                            requires=remote("is_integer", var()))
        self.rejected(false_law, proof)
        self.rejected(program, node("returns", node("with-aux", invariant,
                           node("hypothesis"), specialized)))
        self.rejected(program, node("returns", node("with-aux", invariant,
                           induction, node("forall-elim", invariant,
                           node("ev-var", "unbound"), node("hypothesis")))))

    def test_otp_sum_totality_from_quantified_accumulator_invariant(self):
        def v(n): return node('ev-var',n)
        def r(m,n,args,val=node('ev-atom','true')): return node('returns',m,n,args,val)
        def imp(a,b): return node('implies',a,b)
        def arr(v):return node('ev-int',str(v))
        def exists(l,a):return node('exists-integer','w',r('Erlang.lists','sum',[l,a],v('w')))
        def isint(x):return r('Erlang.erlang','is_integer',[x])
        def valid(x):return r('Erlang.sum','integer_list',[x])
        def specialize(f,vv,pr):return node('forall-elim',f,vv,pr)
        def apply(a,f,p):return node('apply',a,f,p)
        h=node('ev-var','head');t=v('tail');a=v('acc');x=v('x0');l=v('l');nil=node('ev-nil');pair=node('ev-cons',h,t);add=node('ev-add',a,h)
        inner=node('forall','a',imp(isint(v('a')),imp(valid(l),exists(l,v('a')))))
        inv=node('forall','l',inner)
        IH=node('forall','a',imp(isint(v('a')),imp(valid(t),exists(t,v('a')))))
        hyp=node('hypothesis'); evaluate=node('evaluate'); intro=lambda p:node('intro',p)
        # instantiate IH and discharge both antecedents using list predicate projection
        projection=node('andalso-part','right',valid(pair),hyp)
        ih=specialize(IH,add,hyp)
        tailproof=apply(valid(t),apply(isint(add),ih,evaluate),projection)
        fact=r('Erlang.lists','sum',[t,add],v('result'))
        nextp=node('with-fact',fact,hyp,node('exists-integer-intro',v('result'),evaluate))
        step=node('exists-integer-elim',exists(t,add),'result',tailproof,nextp)
        cons=node('forall-intro','acc',node('cases-integer','acc',node('cases-integer','head',intro(intro(step)),intro(node('vacuous'))),node('vacuous')))
        base=node('forall-intro','acc',node('cases-integer','acc',intro(intro(node('exists-integer-intro',a,evaluate))),node('vacuous')))
        other=node('forall-intro','acc',node('cases-integer','acc',intro(node('vacuous')),node('vacuous')))
        proof=node('induct-list','head','tail',base,cons,other)
        # use IH instantiated at x,0 and actual original precondition
        f1=specialize(inv,x,hyp); innerx=node('forall','a',imp(isint(v('a')),imp(valid(x),exists(x,v('a')))))
        f2=specialize(innerx,arr(0),f1)
        resultproof=apply(valid(x),apply(isint(arr(0)),f2,node('evaluate-known')),hyp)
        fact0=r('Erlang.lists','sum',[x,arr(0)],v('result'))
        finish=node('exists-integer-elim',exists(x,arr(0)),'result',resultproof,node('with-fact',fact0,hyp,node('evaluate')))
        certificate=node('returns',node('with-aux',inv,proof,intro(finish)))
        program=json.loads((ROOT/'test/fixtures/translations/sum.json').read_text())
        s=program['files'][1]
        # source predicate compiled into same Core tree forms as other fixtures
        match={'kind':'match','expressions':[var(0)],'span':[],'cases':[
         {'patterns':[{'kind':'nil','span':[]}],'body':returned(atom('true')),'span':[]},
         {'patterns':[{'kind':'cons','head':var('h'),'tail':var('t'),'span':[]}],
          'body':{'kind':'andalso','left':remote('is_integer',var('h')),'right':local('integer_list',var('t')),'span':[]},'span':[]},
         {'patterns':[var('other')],'body':returned(atom('false')),'span':[]} ]}
        s['contents'].append(definition('integer_list',1,match))
        s['contents'].append(definition('sum_integer',1,{'kind':'bind','vars':[var('result')],'computation':local('sum',var(0)),'body':remote('is_integer',var('result')),'span':[]}))
        program['files'][2]['contents']=[theorem('totality',['x0'],'integer_list','sum_integer')]
        self.verified(program, certificate)
        self.rejected(program, node("returns", node("with-aux", inv, node("hypothesis"), intro(finish))))

    def test_true_andalso_allows_only_the_exact_source_operand(self):
        requires = {"kind": "andalso", "left": local("ensures", var(0), var(1)),
                    "right": remote("is_integer", var(1)), "span": []}
        program = fixture(2, remote("is_integer", var(0)), requires)
        args = [node("ev-var", "x0"), node("ev-var", "x1")]
        whole = node("returns", "Erlang.subject", "requires", args, node("ev-atom", "true"))
        def operand(side, proof, conjunction=whole):
            return node("andalso-part", side, conjunction, proof)

        self.rejected(program)
        self.verified(program, node("returns", node("intro", operand("left", node("hypothesis")))))
        self.rejected(program, node("returns", node("intro", operand("right", node("hypothesis")))))
        self.rejected(program, node("returns", node("intro", operand("left", node("evaluate")))))
        swapped = node("returns", "Erlang.subject", "requires", list(reversed(args)),
                       node("ev-atom", "true"))
        self.rejected(program, node("returns", node("intro", operand("left", node("hypothesis"), swapped))))
        requires["kind"] = "orelse"
        self.rejected(program, node("returns", node("intro", operand("left", node("hypothesis")))))

    def test_andalso_projection_obeys_constructor_match_order(self):
        cons = {"kind": "cons", "head": var("h"), "tail": var("t"), "span": []}
        andalso = {"kind": "andalso", "left": local("ensures", var()),
                   "right": remote("is_integer", var("h")), "span": []}
        selected = {"patterns": [cons], "body": andalso, "span": []}
        fallback = {"patterns": [var("other")], "body": returned(atom("false")), "span": []}
        requires = {"kind": "match", "expressions": [var()],
                    "cases": [selected, fallback], "span": []}
        program = fixture(1, remote("is_integer", var()), requires)
        pair = node("ev-cons", node("ev-var", "head"), node("ev-var", "tail"))
        whole = node("returns", "Erlang.subject", "requires", [pair], node("ev-atom", "true"))
        cons_proof = node("returns", node("intro",
                          node("andalso-part", "left", whole, node("hypothesis"))))
        proof = node("cases-list", "x0", "head", "tail", node("vacuous"),
                     cons_proof, node("vacuous"))
        self.verified(program, proof)
        requires["cases"] = [fallback, selected]
        self.rejected(program, proof)
        requires["cases"] = [selected, fallback]
        selected["guard"] = returned(atom("true"))
        self.rejected(program, proof)

    def test_andalso_projection_follows_bound_returns_to_direct_call(self):
        def requirement(right_body=None, computation=None):
            bind = {"kind": "bind", "vars": [var("bound_value")],
                    "computation": returned(var(0)) if computation is None else computation,
                    "body": local("ensures", var("bound_value")) if right_body is None else right_body,
                    "span": []}
            return {"kind": "andalso", "left": local("ensures", var(0)),
                    "right": bind, "span": []}

        program = fixture(1, remote("is_integer", var(0)), requirement())
        args = [node("ev-var", "x0")]
        whole = node("returns", "Erlang.subject", "requires", args, node("ev-atom", "true"))
        proof = node("returns", node("intro", node("andalso-part", "right", whole,
                                                    node("hypothesis"))))
        self.verified(program, proof)

        false_body = copy.deepcopy(program)
        false_body["files"][0]["contents"][1]["body"]["right"]["body"] = returned(atom("false"))
        self.rejected(false_body, proof)

        wrong_computation = copy.deepcopy(program)
        wrong_computation["files"][0]["contents"][1]["body"]["right"]["computation"] = remote(
            "is_integer", var(0))
        result = self.rejected(wrong_computation, proof)
        self.assertNotIn("runtime:", result.get("error", ""))

    def test_known_integer_premise_refines_symbols_for_recursive_arithmetic(self):
        requirement = {"kind": "andalso", "left": remote("is_integer", var()),
                       "right": returned(atom("true")), "span": []}
        expectation = {"kind": "bind", "computation": remote("+", var(), integer(1)),
                       "vars": [var("sum")], "body": remote("is_integer", var("sum")), "span": []}
        program = fixture(1, expectation, requirement)
        whole = node("returns", "Erlang.subject", "requires", [node("ev-var", "x0")],
                     node("ev-atom", "true"))
        integer_proof = node("andalso-part", "left", whole, node("hypothesis"))
        proof = node("returns", node("intro",
                     node("with-integer", "x0", integer_proof, node("evaluate"))))
        self.rejected(program)
        self.verified(program, proof)
        self.rejected(program, node("returns", node("intro",
                      node("with-integer", "free", integer_proof, node("evaluate")))))
        requirement["left"] = remote("is_atom", var())
        self.rejected(program, proof)

    def test_dictionary_roundtrip_requires_unshadowed_nondispatching_bifs(self):
        def binding(call, variable, body):
            return {"kind": "bind", "vars": [variable], "computation": call,
                    "body": body, "span": []}

        put = dict(remote("put", var(0), var(1)), purity="sequential")
        get = dict(remote("get", var(0)), purity="sequential")
        equality = remote("=:=", var("read"), var(1))
        body = binding(put, {"kind": "wildcard", "span": []},
                       binding(get, var("read"), equality))
        program = fixture(arity=2, body=body)
        program["files"][0]["contents"][0]["purity"] = "sequential"
        program["files"][-1]["contents"][0]["ensures"]["purity"] = "sequential"
        proof = node("dictionary-roundtrip", Symbol("put_get"))
        self.verified(program, proof)

        for dispatch in (False, True):
            variant = copy.deepcopy(program)
            variant["files"][0]["contents"][0]["body"]["body"]["body"]["dispatches"] = dispatch
            self.rejected(variant, proof)

        variant = copy.deepcopy(program)
        shadow = "Erlang.subject.Erlang.erlang"
        variant["files"][0]["imports"].append(shadow)
        variant["files"].insert(0, {
            "module": shadow, "file": "shadow.erl", "imports": [],
            "contents": [definition("=:=", 2, returned(atom("false")))],
        })
        self.rejected(variant, proof)

    def test_closed_sequential_dictionary_threads_state_and_starts_fresh(self):
        def seq(name, *args):
            call = remote(name, *args)
            call["purity"] = "sequential"
            return call

        def bind_call(call, name, body):
            return {"kind": "bind", "vars": [var(name)], "computation": call,
                    "body": body, "span": []}

        key, one, two = atom("key"), integer(1), integer(2)
        actual = {"kind": "tuple", "elements": [var(name) for name in
                  ["first", "previous", "read", "removed", "missing"]], "span": []}
        expected = {"kind": "tuple", "elements": [atom("undefined"), integer(1), integer(2),
                    integer(2), atom("undefined")], "span": []}
        body = remote("=:=", actual, expected)
        for call, name in reversed([(seq("put", key, one), "first"),
                                    (seq("put", key, two), "previous"),
                                    (seq("get", key), "read"),
                                    (seq("erase", key), "removed"),
                                    (seq("get", key), "missing")]):
            body = bind_call(call, name, body)
        program = fixture(0, body)
        program["files"][0]["contents"][0]["purity"] = "sequential"
        program["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
        self.verified(program)
        self.rejected(program, node("returns", node("evaluate")))
        changed = copy.deepcopy(program)
        changed["files"][0]["contents"][0]["body"]["computation"]["args"][1] = integer(2)
        self.rejected(changed)
        # A successful precondition does not carry its dictionary into ensures.
        requirement = bind_call(seq("put", key, one), "old",
                                remote("=:=", var("old"), atom("undefined")))
        expectation = bind_call(seq("get", key), "value",
                                remote("=:=", var("value"), atom("undefined")))
        fresh = fixture(0, expectation, requirement)
        for definition_node in fresh["files"][0]["contents"]:
            definition_node["purity"] = "sequential"
        law = fresh["files"][1]["contents"][0]
        law["requires"]["purity"] = law["ensures"]["purity"] = "sequential"
        self.verified(fresh)
        self.rejected(fresh, node("vacuous"))
        expectation["body"]["args"][1] = integer(1)
        self.rejected(fresh)
        # Unsupported effects and falsely declared primitive purity fail validation.
        bad = copy.deepcopy(program)
        bad["files"][0]["contents"][0]["body"]["computation"]["purity"] = "pure"
        self.rejected(bad)
        bad = copy.deepcopy(program)
        bad["files"][0]["contents"][0]["body"]["computation"]["name"] = "spawn"
        self.rejected(bad)

    def test_sequential_self_and_reference_identity_survive_dictionary_operations(self):
        def seq(name, *args):
            call = remote(name, *args)
            call["purity"] = "sequential"
            return call

        calls = [
            (seq("self"), "pid"),
            (seq("make_ref"), "first"),
            (seq("put", var("first"), var("pid")), "previous"),
            (seq("make_ref"), "second"),
            (seq("get", var("first")), "stored"),
            (seq("self"), "again"),
            (remote("is_pid", var("stored")), "is_pid"),
            (remote("is_reference", var("second")), "is_reference"),
            (remote("=:=", var("again"), var("stored")), "same_pid"),
            (remote("=/=", var("first"), var("second")), "different_refs"),
        ]
        actual = {"kind": "tuple", "elements": [var(name) for _, name in calls[-4:]], "span": []}
        expected = {"kind": "tuple", "elements": [atom("true")] * 4, "span": []}
        comparison = remote("=:=", actual, expected)
        body = comparison
        for call, name in reversed(calls):
            body = {"kind": "bind", "vars": [var(name)], "computation": call,
                    "body": body, "span": []}
        program = fixture(body=body)
        program["files"][0]["contents"][0]["purity"] = "sequential"
        program["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
        self.verified(program)
        expected["elements"][-1] = atom("false")
        self.rejected(program)

    def test_sequential_erase_all_and_errors_are_not_successes(self):
        def seq(name, *args):
            call = remote(name, *args)
            call["purity"] = "sequential"
            return call
        def bind(call, name, body):
            return {"kind": "bind", "vars": [var(name)], "computation": call,
                    "body": body, "span": []}
        def pair(key, value):
            return {"kind": "tuple", "elements": [key, value], "span": []}
        def cons(head, tail):
            return {"kind": "cons", "head": head, "tail": tail, "span": []}
        nil = {"kind": "nil", "span": []}
        entries = cons(pair(atom("b"), integer(2)), cons(pair(atom("a"), integer(1)), nil))
        output = {"kind": "tuple", "elements": [var("before"), var("erased"), var("after")], "span": []}
        expected = {"kind": "tuple", "elements": [entries, entries, nil], "span": []}
        body = remote("=:=", output, expected)
        for call, name in reversed([(seq("put", atom("a"), integer(1)), "one"),
                                    (seq("put", atom("b"), integer(2)), "two"),
                                    (seq("get"), "before"), (seq("erase"), "erased"),
                                    (seq("get"), "after")]):
            body = bind(call, name, body)
        program = fixture(0, body)
        program["files"][0]["contents"][0]["purity"] = "sequential"
        program["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
        proof = node("all-dictionary-orders")
        self.rejected(program)
        self.rejected(program, proof)

        enumeration = program["files"][0]["contents"][0]["body"]
        for _ in range(4):
            enumeration = enumeration["body"]
        enumeration["body"] = bind(remote("length", var("before")), "before_count",
            bind(remote("length", var("erased")), "removed_count",
                 remote("=:=", {"kind": "tuple", "elements": [var("before_count"),
                     var("removed_count"), var("after")], "span": []},
                     {"kind": "tuple", "elements": [integer(2), integer(2), nil], "span": []})))
        self.verified(program, proof)
        wrong = copy.deepcopy(program)
        # Erase-all must clear the dictionary, not just return its contents.
        actual_expected = wrong["files"][0]["contents"][0]["body"]
        for _ in range(7):
            actual_expected = actual_expected["body"]
        actual_expected["args"][1]["elements"][2] = entries
        self.rejected(wrong, proof)
        error = copy.deepcopy(program)
        error["files"][0]["contents"][0]["body"]["body"] = {
            "kind": "raise", "class": "error", "reason": atom("badarg"), "span": []}
        self.rejected(error, proof)
        unsupported = copy.deepcopy(program)
        unsupported["files"][0]["contents"][0]["body"]["body"] = local("ensures")
        self.rejected(unsupported, proof)

    def test_boolean_result_must_be_successful_true(self):
        self.verified(fixture())
        for body in (returned(atom("false")), returned(integer(1)),
                     {"kind": "raise", "class": "error", "reason": atom("badarg"), "span": []}):
            with self.subTest(body=body):
                self.rejected(fixture(body=body))

    def test_distinct_unicode_atom_names_do_not_collide(self):
        # Shen/JIT's n->string takes bytes below 256. Encoding Unicode scalar
        # values individually formerly conflated these distinct atom names.
        self.rejected(fixture(body=remote("==", atom("\u00c4\u008d"), atom("\u010d"))))
        self.verified(fixture(body=remote("==", atom("\u010d"), atom("\u010d"))))

    def test_unknown_rules_and_code_are_inert(self):
        for certificate in (node("sorry"), node("axiom", "false"), node("refl"),
                            node("eval", node("simple-error", "executed")),
                            node("do", node("set", Symbol("*hush*"), Symbol("false")), node("normalize"))):
            with self.subTest(certificate=certificate):
                self.rejected(fixture(), certificate)

    def test_exact_table_coverage_and_key_arity(self):
        program = fixture()
        table = key_table(program)
        for invalid in ([], table + table, table + [["Erlang.subject.laws", "extra", 0, node("normalize")]],
                        [["Erlang.subject.laws", "law", 1, node("normalize")]],
                        [["other", "law", 0, node("normalize")]],
                        [["Erlang.subject.laws", "law", 0, node("normalize"), node("axiom")]]):
            with self.subTest(table=invalid):
                self.rejected(program, table=invalid)

    def test_all_dynamic_inputs_are_retained(self):
        program = fixture(1, remote("is_integer", var()))
        self.rejected(program)
        self.rejected(program, node("cases-integer", "x0", node("normalize"), node("normalize")))
        self.rejected(program, node("cases-integer", "x0", node("normalize"), node("vacuous")))

    def test_list_split_is_exhaustive_and_requires_fresh_names(self):
        program = fixture(1, remote("is_list", var()), remote("is_list", var()))
        split = node("cases-list", "x0", "head", "tail",
                     node("normalize"), node("normalize"), node("vacuous"))
        self.verified(program, split)
        self.rejected(program, node("cases-list", "x0", "head", "tail",
                                    node("normalize"), node("normalize"), node("normalize")))
        self.rejected(fixture(1, remote("is_list", var())), split)
        for head, tail in (("x0", "tail"), ("head", "x0"), ("same", "same")):
            self.rejected(program, node("cases-list", "x0", head, tail,
                                        node("normalize"), node("normalize"), node("vacuous")))

    def test_tuple_split_excludes_only_the_selected_arity(self):
        def has_arity(arity):
            tuple_pattern = {"kind": "tuple", "elements": [var(i + 1) for i in range(arity)], "span": []}
            return {"kind": "match", "expressions": [var()], "span": [], "cases": [
                {"patterns": [tuple_pattern], "body": returned(atom("true")), "span": []},
                {"patterns": [var(arity + 1)], "body": returned(atom("false")), "span": []},
            ]}

        proof = node("cases-tuple", "x0", ["left", "right"], node("normalize"), node("vacuous"))
        binary_tuple = has_arity(2)
        program = fixture(1, body=binary_tuple, requires=binary_tuple)
        self.verified(program, proof)
        self.rejected(fixture(1, body=binary_tuple, requires=has_arity(3)), proof)
        self.rejected(fixture(1, body=binary_tuple), proof)
        for fields in (["left", "left"], ["x0", "right"]):
            self.rejected(program, node("cases-tuple", "x0", fields, node("normalize"), node("vacuous")))

    def test_atom_splits_cover_distinct_literals_and_the_remaining_domain(self):
        def supported_modes(first, second):
            return {"kind": "match", "expressions": [var()], "span": [], "cases": [
                {"patterns": [atom(first)], "body": returned(atom("true")), "span": []},
                {"patterns": [atom(second)], "body": returned(atom("true")), "span": []},
                {"patterns": [var(1)], "body": returned(atom("false")), "span": []},
            ]}

        modes = supported_modes("uppercase", "lowercase")
        proof = node("cases-atom", "x0", "uppercase", node("normalize"),
                     node("cases-atom", "x0", "lowercase", node("normalize"), node("vacuous")))
        self.verified(fixture(1, body=modes, requires=modes), proof)
        self.rejected(fixture(1, body=modes), proof)
        self.rejected(fixture(1, body=modes, requires=supported_modes("uppercase", "titlecase")), proof)

    def test_jumps_capture_the_label_environment_and_do_not_escape_scope(self):
        def jump(name):
            return {"kind": "jump", "label": name, "span": []}

        def label(name, body, continuation):
            return {"kind": "label", "label": name, "body": body,
                    "continuation": continuation, "span": []}

        check_captured = remote("=:=", var(), atom("captured"))
        inner = label("fallback", jump("fallback"), jump("fallback"))
        outer = label("fallback", bind(returned(atom("shadow")), 0, inner), check_captured)
        program = fixture(body=bind(returned(atom("captured")), 0, outer))
        self.verified(program)
        self.rejected(fixture(body=jump("fallback")))
        self.rejected(fixture(body=inner))

        unused = label("fallback", returned(atom("true")), returned(atom("false")))
        self.verified(fixture(body=unused))

        put = remote("put", atom("key"), integer(7))
        get = remote("get", atom("key"))
        put["purity"] = get["purity"] = "sequential"
        continuation = bind(get, "value", remote("=:=", var("value"), integer(7)))
        body = bind(put, "previous", jump("read"))
        sequential = fixture(body=label("read", body, continuation))
        sequential["files"][0]["contents"][0]["purity"] = "sequential"
        sequential["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
        self.verified(sequential)

        translated = json.loads((ROOT / "test/fixtures/translations/bitstring_matching.json").read_text())
        sized = next(definition for definition in translated["files"][0]["contents"]
                     if definition.get("name") == "integer_sized")
        self.assertEqual(sized["body"]["kind"], "label")
        short = {"kind": "bitstring", "bytes": [3], "last_bits": 0, "span": []}
        fallback = bind(local("integer_sized", short), "result", remote("=:=", var("result"), atom("other")))
        self.verified(fixture(body=fallback, extra_definitions=[sized]))

    def test_frontend_measure_is_validated_without_granting_a_proof(self):
        program = fixture(1, body=returned(atom("true")))
        definition = program["files"][0]["contents"][0]
        definition["measure"] = [{"param": 0, "offset": 1}, {"const": 0}]
        self.verified(program)
        definition["body"] = returned(atom("false"))
        self.rejected(program)
        definition["body"] = returned(atom("true"))
        for invalid in ([], [{"param": 1, "offset": 0}], [{"param": 0, "offset": -1}],
                        [{"const": -1}], [{"const": 0, "param": 0}], [{"param": 0}]):
            definition["measure"] = invalid
            self.rejected(program)

    def test_adjacent_integer_bounds_normalize_only_a_single_exact_value(self):
        def andalso(left, right):
            return {"kind": "andalso", "left": left, "right": right, "span": []}

        check_range = andalso(remote("is_integer", var()), andalso(
            remote(">=", var(), integer(-42)), remote("<", var(), integer(-41))))
        square = bind(remote("*", var(), var()), "square", remote("=:=", var("square"), integer(1764)))
        proof = node("cases-integer", "x0", node("cases-integer-bound", "x0", "-42",
                     node("vacuous"), node("cases-integer-bound", "x0", "-41",
                     node("normalize"), node("vacuous"))), node("vacuous"))
        self.verified(fixture(1, body=square, requires=check_range), proof)
        check_range["right"]["right"]["args"][1] = integer(-40)
        self.rejected(fixture(1, body=square, requires=check_range), proof)

    def test_symbolic_integer_subtraction_by_a_literal_normalizes(self):
        body = bind(remote("-", var(), integer(1)), "previous",
                    bind(remote("+", var("previous"), integer(1)), "original",
                         remote("=:=", var("original"), var())))
        proof = node("cases-integer", "x0", node("normalize"), node("vacuous"))
        self.verified(fixture(1, body=body, requires=remote("is_integer", var())), proof)
        self.rejected(fixture(1, body=body), proof)

    def test_integer_bounds_exclude_zero_without_choosing_a_width(self):
        body = {"kind": "nonzero_width", "size": var(), "body": returned(atom("true")), "span": []}
        requirement = {"kind": "andalso", "left": remote("is_integer", var()),
                       "right": remote(">=", var(), integer(1)), "span": []}
        proof = node("cases-integer", "x0", node("cases-integer-bound", "x0", "1",
                     node("vacuous"), node("normalize")), node("vacuous"))
        self.verified(fixture(1, body=body, requires=requirement), proof)
        requirement["right"]["args"][1] = integer(0)
        self.rejected(fixture(1, body=body, requires=requirement), proof)

    def test_integer_sign_refinements_imply_comparison_and_equality_bounds(self):
        requirement = {"kind": "andalso", "left": remote("is_integer", var()),
                       "right": remote("<", var(), integer(0)), "span": []}
        body = {"kind": "andalso", "left": remote("=/=", var(), integer(3)),
                "right": remote("<", var(), integer(5)), "span": []}
        proof = node("cases-integer", "x0", node("cases-integer-sign", "x0",
                     node("normalize"), node("vacuous")), node("vacuous"))
        self.verified(fixture(1, body=body, requires=requirement), proof)
        body["left"]["args"][1] = integer(-1)
        self.rejected(fixture(1, body=body, requires=requirement), proof)

    def test_pooled_literals_cannot_change_contents_or_capture_variables(self):
        first = {"kind": "tuple", "elements": [integer(1)], "pooled": "table", "span": []}
        second = dict(first, span=[1])
        self.verified(fixture(body=remote("=:=", first, second)))
        mismatched = dict(second, elements=[integer(2)])
        self.rejected(fixture(body=remote("=/=", first, mismatched)))
        capture = dict(first, elements=[var()])
        self.rejected(fixture(1, body=remote("=:=", capture, capture)))

    def test_multi_value_core_computations_preserve_order_and_reject_wrong_width(self):
        tuple_value = {"kind": "tuple", "elements": [var("second"), var("first")], "span": []}
        expected = {"kind": "tuple", "elements": [integer(2), integer(1)], "span": []}
        values = {"kind": "return", "values": [integer(1), integer(2)], "span": []}
        body = {"kind": "bind", "vars": [var("first"), var("second")], "computation": values,
                "body": remote("=:=", tuple_value, expected), "span": []}
        self.verified(fixture(body=body))
        self.rejected(fixture(body=values))
        self.rejected(fixture(body=dict(body, computation=returned(integer(1)))))
        self.rejected(fixture(body=dict(body, computation=remote("+", integer(1), integer(2)))))
        empty = dict(body, vars=[], computation=dict(values, values=[]), body=returned(atom("true")))
        self.verified(fixture(body=empty))

        put = dict(remote("put", atom("key"), integer(1)), purity="sequential")
        get = dict(remote("get", atom("key")), purity="sequential")
        sequential_body = dict(body, computation=bind(put, "prior", values),
                               body=bind(get, "stored", remote("=:=", var("stored"), var("first"))))
        sequential = fixture(body=sequential_body)
        sequential["files"][0]["contents"][0]["purity"] = "sequential"
        sequential["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
        self.verified(sequential)

        translated = json.loads((ROOT / "test/fixtures/translations/patterns.json").read_text())
        computed = next(definition for definition in translated["files"][0]["contents"]
                        if definition.get("name") == "map_computed")
        table = map_literal([(integer(2), atom("found"))])
        for key, result in ((integer(1), "found"), (integer(2), "missing"), (atom("badarith"), "missing")):
            check = bind(local("map_computed", key, table), "value", remote("=:=", var("value"), atom(result)))
            self.verified(fixture(body=check, extra_definitions=[computed]))

        unbound_key = {"kind": "map", "entries": [{"key": var("x"), "value": var("x"), "span": []}],
                       "span": []}
        unbound_match = {"kind": "match", "expressions": [table], "span": [], "cases": [
            {"patterns": [unbound_key], "body": returned(atom("true")), "span": []},
        ]}
        self.rejected(fixture(body=unbound_match))

    def test_in_uses_exact_equality_and_can_confirm_a_later_match(self):
        def membership(value, *elements):
            return {"kind": "in", "value": value, "elements": list(elements), "span": []}

        entries = [(atom("a"), integer(1)), (atom("b"), integer(2))]
        self.verified(fixture(body=membership(map_literal(entries), map_literal(entries[::-1]))))
        self.verified(fixture(2, body=membership(var(0), var(1), var(0))))
        self.rejected(fixture(2, body=membership(var(0), var(1))))

    def test_list_member_keeps_an_unknown_prefix_and_respects_an_improper_tail(self):
        def cons(head, tail):
            return {"kind": "cons", "head": head, "tail": tail, "span": []}

        improper = atom("tail")
        later_match = cons(var(1), cons(var(0), improper))
        unresolved = cons(var(1), improper)
        self.verified(fixture(2, body=remote("member", var(0), later_match, module="Erlang.lists")))
        attempt = remote("member", var(0), unresolved, module="Erlang.lists")
        catches_badarg = {"kind": "try", "vars": [var("result")], "computation": attempt,
                         "body": returned(atom("false")), "exception_vars": [var("class"), var("reason")],
                         "handler": remote("=:=", var("reason"), atom("badarg")), "span": []}
        self.rejected(fixture(2, body=catches_badarg))
        attempt["args"] = [atom("a"), cons(atom("b"), improper)]
        self.verified(fixture(body=catches_badarg))

    def test_keymember_can_confirm_presence_while_keyfind_needs_the_first_match(self):
        def pair(key, value):
            return {"kind": "tuple", "elements": [key, atom(value)], "span": []}

        def cons(head, tail):
            return {"kind": "cons", "head": head, "tail": tail, "span": []}

        later = pair(var(0), "later")
        entries = cons(pair(var(1), "earlier"), cons(later, atom("improper")))
        member = remote("keymember", var(0), integer(1), entries, module="Erlang.lists")
        self.verified(fixture(2, body=member))
        find = remote("keyfind", var(0), integer(1), entries, module="Erlang.lists")
        expects_later = bind(find, "found", remote("=:=", var("found"), later))
        self.rejected(fixture(2, body=expects_later))

    def test_translated_binary_generator_rejects_zero_width_before_matching(self):
        translated = json.loads((ROOT / "test/fixtures/translations/named_locals.json").read_text())
        definitions = [definition for definition in translated["files"][0]["contents"]
                       if "sized_generator" in definition.get("name", "")]
        item = {"kind": "bitstring", "bytes": [171], "last_bits": 0, "span": []}
        expected = {"kind": "cons", "head": item, "tail": {"kind": "nil", "span": []}, "span": []}
        valid = bind(local("sized_generator", integer(1), item), "result",
                     remote("=:=", var("result"), expected))
        self.verified(fixture(body=valid, extra_definitions=definitions))

        zero = {"kind": "try", "vars": [var("result")],
                "computation": local("sized_generator", integer(0), item),
                "body": returned(atom("false")), "exception_vars": [var("class"), var("reason")],
                "handler": remote("=:=", var("reason"), atom("badarg")), "span": []}
        self.rejected(fixture(body=zero, extra_definitions=definitions))

        literal_definitions = [definition for definition in translated["files"][0]["contents"]
                               if "zero_generator" in definition.get("name", "")]
        literal_zero = dict(zero, computation=local("zero_generator", item))
        self.rejected(fixture(body=literal_zero, extra_definitions=literal_definitions))

    def test_induction_requires_all_branches_and_rejects_nondecreasing_ih(self):
        program = fixture(2)
        split = lambda a, b, c: node("induct-list", "x0", "head", "tail", a, b, c)
        self.verified(program, split(node("normalize"), node("normalize"), node("normalize")))
        # The original goal on the cons, nil, or non-list input is not the
        # induction hypothesis. In particular, no certificate may claim the
        # nondecreasing call is an assumption.
        for branches in ((node("returns", node("hypothesis")), node("normalize"), node("normalize")),
                         (node("normalize"), node("returns", node("hypothesis")), node("normalize")),
                         (node("normalize"), node("normalize"), node("returns", node("hypothesis")))):
            self.rejected(program, split(*branches))
        for variable, head, tail in (("free", "head", "tail"), ("x0", "x1", "tail"),
                                     ("x0", "head", "x0"), ("x0", "same", "same")):
            self.rejected(program, node("induct-list", variable, head, tail,
                                        node("normalize"), node("normalize"), node("normalize")))

    def test_induction_uses_derived_return_inside_recursive_unfolding(self):
        nil = {"kind": "nil", "span": []}
        cons = {"kind": "cons", "head": var("h"), "tail": var("t"), "span": []}
        body = {"kind": "match", "expressions": [var()], "span": [], "cases": [
            {"patterns": [nil], "body": returned(atom("true")), "span": []},
            {"patterns": [cons], "body": local("ensures", var("t")), "span": []},
            {"patterns": [var("other")], "body": returned(atom("true")), "span": []}]}
        program = fixture(1, body)
        fact = node("returns", "Erlang.subject", "ensures",
                    [node("ev-var", "tail")], node("ev-atom", "true"))
        cons_proof = node("returns", node("evaluate-with", fact, node("hypothesis")))
        split = lambda c: node("induct-list", "x0", "head", "tail",
                               node("normalize"), c, node("normalize"))
        self.rejected(program, split(node("normalize")))
        self.verified(program, split(cons_proof))
        changed = copy.deepcopy(program)
        changed["files"][0]["contents"][0]["body"]["cases"][1]["body"]["args"] = [var("h")]
        self.rejected(changed, split(cons_proof))
        # Certificates cannot fabricate a return or use the hypothesis outside its scope.
        self.rejected(program, split(node("returns", node("evaluate-with", fact, node("axiom")))))
        self.rejected(program, node("cases-list", "x0", "head", "tail",
                                    node("normalize"), cons_proof, node("normalize")))
        wrong = node("returns", "Erlang.subject", "ensures",
                     [node("ev-var", "head")], node("ev-atom", "true"))
        self.rejected(program, split(node("returns", node("evaluate-with", wrong, node("hypothesis")))))

    def test_list_head_supports_an_integer_split_only_in_its_scope(self):
        head_is_integer = {"kind": "bind", "computation": remote("hd", var()),
                           "vars": [var("h")], "body": remote("is_integer", var("h")), "span": []}
        program = fixture(1, head_is_integer, head_is_integer)
        split_head = node("cases-integer", "head", node("normalize"), node("vacuous"))
        self.verified(program, node("cases-list", "x0", "head", "tail",
                                    node("vacuous"), split_head, node("vacuous")))
        self.rejected(program, split_head)

    def test_list_tail_can_be_split_recursively_with_fresh_fields(self):
        tail_is_list = {"kind": "bind", "computation": remote("tl", var()),
                        "vars": [var("t")], "body": remote("is_list", var("t")), "span": []}
        program = fixture(1, tail_is_list, tail_is_list)
        outer = lambda branch: node("cases-list", "x0", "head", "tail",
                                    node("vacuous"), branch, node("vacuous"))
        inner = lambda head, otherwise: node("cases-list", "tail", head, "rest",
                                             node("normalize"), node("normalize"), otherwise)
        self.verified(program, outer(inner("next", node("vacuous"))))
        self.rejected(program, outer(inner("next", node("normalize"))))
        self.rejected(program, outer(inner("head", node("vacuous"))))

    def test_integer_case_requires_both_actual_branches(self):
        program = fixture(1, remote("is_integer", var()), remote("is_integer", var()))
        proof = node("cases-integer", "x0", node("normalize"), node("vacuous"))
        self.verified(program, proof)
        for invalid in (node("cases-integer", "free", node("normalize"), node("vacuous")),
                        node("cases-integer", "x0", node("normalize")),
                        node("cases-integer", "x0", node("vacuous"), node("normalize")),
                        node("cases-integer", "x0", node("normalize"), node("normalize")),
                        node("cases-integer", "x0", node("normalize"),
                             node("cases-integer", "x0", node("normalize"), node("vacuous")))):
            with self.subTest(certificate=invalid):
                self.rejected(program, invalid)

    def test_vacuity_needs_a_definite_failed_premise(self):
        self.verified(fixture(body=returned(atom("false")), requires=returned(atom("false"))), node("vacuous"))
        self.verified(fixture(body=returned(atom("false")), requires=returned(integer(1))), node("vacuous"))
        self.verified(fixture(body=returned(atom("false")), requires=returned(atom("other"))), node("vacuous"))
        expects_integer = fixture(1, remote("is_integer", var()), returned(var()))
        self.rejected(expects_integer, node("vacuous"))
        self.rejected(expects_integer, node("cases-integer", "x0", node("vacuous"), node("vacuous")))
        self.rejected(fixture(), node("vacuous"))
        self.rejected(fixture(1, returned(atom("false")), returned(var())), node("vacuous"))
        self.rejected(fixture(body=returned(atom("false")), requires=returned(atom("true"))), node("vacuous"))

    def test_missing_precondition_cannot_be_reintroduced_by_certificate(self):
        program = fixture(1, remote("==", remote("+", integer(0), var()), var()))
        self.rejected(program, node("cases-integer", "x0", node("normalize"), node("vacuous")))

    def test_prior_law_reuse_checks_statement_and_order(self):
        program = fixture()
        program["files"][1]["contents"].append(theorem("again", []))
        table = key_table(program)
        table[1][3] = node("use", "Erlang.subject.laws", "law", 0)
        self.verified(program, table=table)
        for cert in (node("use", "Erlang.subject.laws", "again", 0),
                     node("use", "Erlang.subject.laws", "missing", 0),
                     node("use", "Erlang.subject.laws", "law", 1)):
            invalid = copy.deepcopy(table)
            invalid[0][3] = cert
            self.rejected(program, table=invalid)
        changed = copy.deepcopy(program)
        changed["files"][0]["contents"].append(definition("other", 0, returned(atom("false"))))
        changed["files"][1]["contents"][1]["ensures"]["name"] = "other"
        self.rejected(changed, table=table)
        changed = copy.deepcopy(program)
        changed["files"][0]["contents"].append(definition("requires", 0, returned(atom("true"))))
        changed["files"][1]["contents"][0]["requires"] = {"name": "requires", "purity": "pure"}
        self.rejected(changed, table=table)

    def test_helper_identity_is_not_an_arbitrary_imported_name(self):
        program = fixture()
        program["files"][0]["module"] = "Erlang.unrelated"
        program["files"][1]["imports"] = ["Erlang.unrelated"]
        self.rejected(program)
        program = fixture()
        program["files"][1]["imports"] = []
        self.rejected(program)

    def test_fuel_exhaustion_does_not_prove_a_false_or_vacuous_law(self):
        loop = definition("loop", 0, local("loop"))
        self.rejected(fixture(body=local("loop"), extra_definitions=[loop]))
        self.rejected(fixture(body=returned(atom("false")), requires=local("loop"),
                              extra_definitions=[loop]), node("vacuous"))

    def test_unsupported_operations_are_not_exceptions_for_vacuity(self):
        unsupported = remote("definitely_not_a_bif")
        self.rejected(fixture(body=returned(atom("false")), requires=unsupported), node("vacuous"))

    def test_native_trust_and_changed_statement_forms_are_rejected(self):
        for changes in ({"trust": "native"}, {"reaches": {"name": "ensures", "purity": "pure"}},
                        {"servers": 1}, {"table": "invented"}):
            program = fixture()
            program["files"][1]["contents"][0].update(changes)
            self.rejected(program)

    def test_duplicate_parameters_and_theorems_are_rejected(self):
        program = fixture(2)
        program["files"][1]["contents"][0]["params"] = ["x", "x"]
        self.rejected(program)
        program = fixture()
        program["files"][1]["contents"] *= 2
        self.rejected(program)

    def test_empty_theorem_collection_is_not_verified(self):
        program = fixture()
        program["files"][1]["contents"] = []
        self.rejected(program, table=[])

    def test_embedded_certificate_source_is_exactly_one_inert_form(self):
        self.verified(fixture(), "(normalize)")
        for source in ("", "(normalize) (normalize)", "(eval (simple-error \"executed\"))"):
            with self.subTest(source=source):
                self.rejected(fixture(), source)


if __name__ == "__main__":
    unittest.main()
