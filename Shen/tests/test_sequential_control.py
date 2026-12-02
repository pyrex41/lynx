"""Sequential Core control flow preserves process state and exception scope."""
import copy
import unittest

import test_kernel as tk
from test_kernel import HOST, atom, fixture, integer, local, node, remote, returned, var


def seq(name, *args):
    return {**remote(name, *args), "purity": "sequential"}


def bind(call, name, body):
    return {"kind": "bind", "vars": [var(name)], "computation": call,
            "body": body, "span": []}


def raised(kind, reason):
    return {"kind": "raise", "class": kind, "reason": atom(reason), "span": []}


def attempt(computation, handler):
    return {"kind": "try", "vars": [var("value")], "computation": computation,
            "body": returned(var("value")), "exception_vars": [var("class"), var("reason"), var("raw")],
            "handler": handler, "span": []}


def law(body):
    program = fixture(0, body)
    program["files"][0]["contents"][0]["purity"] = "sequential"
    program["files"][1]["contents"][0]["ensures"]["purity"] = "sequential"
    return program


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class SequentialControlTests(unittest.TestCase):
    setUp = tk.KernelBoundaryTests.setUp
    tearDown = tk.KernelBoundaryTests.tearDown
    verify = tk.KernelBoundaryTests.verify
    verified = tk.KernelBoundaryTests.verified
    rejected = tk.KernelBoundaryTests.rejected

    def test_catch_preserves_dictionary_and_raw_exception(self):
        protected = bind(seq("put", atom("k"), integer(7)), "ignored", raised("throw", "oops"))
        tuple_result = {"kind": "tuple", "elements": [var("class"), var("reason"), var("seen"), var("trace")], "span": []}
        nil = {"kind": "nil", "span": []}
        expected = {"kind": "tuple", "elements": [atom("throw"), atom("oops"), integer(7), nil], "span": []}
        stack = {"kind": "stacktrace", "exception": var("raw"), "span": []}
        handler = bind(seq("get", atom("k")), "seen",
                       bind(stack, "trace", remote("=:=", tuple_result, expected)))
        program = law(attempt(protected, handler))
        self.verified(program)
        wrong = copy.deepcopy(program)
        wrong["files"][0]["contents"][0]["body"]["handler"]["body"]["body"]["args"][1]["elements"][2] = integer(8)
        self.rejected(wrong)
        # A raw exception is a capability, never an Erlang term.
        escape = law(attempt(protected, returned(var("raw"))))
        self.rejected(escape)

    def test_guard_fallthrough_keeps_state_for_false_and_exception(self):
        for ending in (returned(atom("false")), raised("error", "badarg")):
            guard = bind(seq("put", atom("k"), integer(9)), "old", ending)
            output = bind(seq("get", atom("k")), "v", remote("=:=", var("v"), integer(9)))
            body = {"kind": "match", "expressions": [atom("input")], "span": [], "cases": [
                {"patterns": [var("p")], "guard": guard, "body": returned(atom("false")), "span": []},
                {"patterns": [var("q")], "body": output, "span": []}]}
            self.verified(law(body))
            no_state = copy.deepcopy(body)
            no_state["cases"][1]["body"]["body"]["args"][1] = atom("undefined")
            self.rejected(law(no_state))

    def test_unmatched_case_preserves_guard_effects_in_handler(self):
        guard = bind(seq("put", atom("k"), integer(9)), "old", returned(atom("false")))
        protected = {"kind": "match", "expressions": [atom("input")], "span": [], "cases": [
            {"patterns": [var("p")], "guard": guard,
             "body": returned(atom("false")), "span": []},
        ]}
        reason = {"kind": "tuple", "elements": [atom("case_clause"), atom("input")], "span": []}
        actual = {"kind": "tuple", "elements": [var("class"), var("reason"), var("v")], "span": []}
        expected = {"kind": "tuple", "elements": [atom("error"), reason, integer(9)], "span": []}
        handler = bind(seq("get", atom("k")), "v", remote("=:=", actual, expected))
        self.verified(law(attempt(protected, handler)))
        expected["elements"][2] = integer(8)
        self.rejected(law(attempt(protected, handler)))

    def test_true_guard_retains_pattern_bindings_and_effects(self):
        guard = bind(seq("put", atom("k"), integer(9)), "old", returned(atom("true")))
        actual = {"kind": "tuple", "elements": [var("p"), var("v")], "span": []}
        expected = {"kind": "tuple", "elements": [atom("input"), integer(9)], "span": []}
        output = bind(seq("get", atom("k")), "v", remote("=:=", actual, expected))
        body = {"kind": "match", "expressions": [atom("input")], "span": [], "cases": [
            {"patterns": [var("p")], "guard": guard, "body": output, "span": []},
            {"patterns": [var("q")], "body": returned(atom("false")), "span": []}]}
        self.verified(law(body))
        body["cases"][0]["guard"]["body"] = returned(atom("false"))
        self.rejected(law(body))

    def test_reraise_handler_and_uncatchable_exhaustion(self):
        protected = bind(seq("put", atom("k"), integer(3)), "old", raised("throw", "old"))
        reraise = {"kind": "reraise", "exception": var("raw"), "reason": atom("new"), "span": []}
        inner = attempt(protected, reraise)
        actual = {"kind": "tuple", "elements": [var("outer_class"), var("outer_reason"), var("seen")], "span": []}
        expected = {"kind": "tuple", "elements": [atom("throw"), atom("new"), integer(3)], "span": []}
        outer = attempt(inner, bind(seq("get", atom("k")), "seen", remote("=:=", actual, expected)))
        # Use distinct binders, since nested exception tokens are lexically scoped.
        outer["vars"] = [var("outer_value")]
        outer["body"] = returned(var("outer_value"))
        outer["exception_vars"] = [var("outer_class"), var("outer_reason"), var("outer_raw")]
        self.verified(law(outer))
        infinite = law(attempt(local("ensures"), returned(atom("true"))))
        self.rejected(infinite)

    def test_wildcard_bind_discards_value_without_losing_effect(self):
        wildcard = {"kind": "wildcard", "span": []}
        body = {"kind": "bind", "vars": [wildcard],
                "computation": seq("put", atom("key"), integer(42)),
                "body": bind(seq("get", atom("key")), "value",
                             remote("=:=", var("value"), integer(42))), "span": []}
        self.verified(law(body))
        malformed = copy.deepcopy(body)
        malformed["vars"][0]["name"] = "leaked"
        self.rejected(law(malformed))
        invalid_use = copy.deepcopy(body)
        invalid_use["body"] = returned(var("leaked"))
        self.rejected(law(invalid_use))
        # A successful try may discard its protected value too.
        branch = attempt(seq("put", atom("key"), integer(42)), returned(atom("false")))
        branch["vars"] = [wildcard]
        branch["body"] = bind(seq("get", atom("key")), "value",
                              remote("=:=", var("value"), integer(42)))
        self.verified(law(branch))

    def test_try_catches_only_its_protected_computation(self):
        protected = bind(seq("put", atom("k"), integer(1)), "old", returned(atom("value")))
        branch = attempt(protected, returned(atom("true")))
        branch["body"] = raised("error", "badarg")
        self.rejected(law(branch))
        branch["body"] = returned(atom("true"))
        self.verified(law(branch))
        branch["computation"] = bind(seq("put", atom("k"), integer(1)), "old", raised("throw", "oops"))
        branch["handler"] = raised("error", "handler_failed")
        self.rejected(law(branch))

    def test_short_circuit_threads_only_evaluated_branch(self):
        right = bind(seq("put", atom("k"), integer(1)), "old", returned(atom("true")))
        short = {"kind": "andalso", "left": returned(atom("false")), "right": right, "span": []}
        body = bind(short, "result", bind(seq("get", atom("k")), "seen",
                    remote("=:=", var("seen"), atom("undefined"))))
        self.verified(law(body))
        body["computation"]["left"] = returned(atom("true"))
        self.rejected(law(body))
