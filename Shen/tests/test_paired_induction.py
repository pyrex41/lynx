"""Adversarial checks for coordinated induction over two original parameters."""

import unittest

import test_kernel as tk
from test_kernel import HOST, atom, fixture, local, node, returned, var


def program(requires=None):
    nil = {"kind": "nil", "span": []}
    def cons(h, t):
        return {"kind": "cons", "head": var(h), "tail": var(t), "span": []}

    def split_right(recursive):
        return {"kind": "match", "expressions": [var(1)], "span": [], "cases": [
            {"patterns": [nil], "body": returned(atom("true")), "span": []},
            {"patterns": [cons("rh", "rt")],
             "body": local("ensures", var("lt"), var("rt")) if recursive
                     else returned(atom("true")), "span": []},
            {"patterns": [var("ro")], "body": returned(atom("true")), "span": []},
        ]}

    body = {"kind": "match", "expressions": [var(0)], "span": [], "cases": [
        {"patterns": [nil], "body": split_right(False), "span": []},
        {"patterns": [cons("lh", "lt")], "body": split_right(True), "span": []},
        {"patterns": [var("lo")], "body": returned(atom("true")), "span": []},
    ]}
    return fixture(2, body, requires=requires)


def proof(cc=None, **changes):
    branches = [node("normalize") for _ in range(7)]
    branches[4] = cc or node("returns", node("evaluate-with", fact("lt", "rt"),
                                              node("hypothesis")))
    for index, value in changes.items():
        branches[int(index)] = value
    return node("induct-paired-list", "x0", "x1", "lh", "lt", "rh", "rt", *branches)


def fact(left, right, helper="ensures"):
    return node("returns", "Erlang.subject", helper,
                [node("ev-var", left), node("ev-var", right)], node("ev-atom", "true"))


@unittest.skipUnless(HOST.is_file() or tk.NATIVE, "set LYNX_SHEN_HOST to the pinned Shen/JIT")
class PairedInductionTests(unittest.TestCase):
    setUp = tk.KernelBoundaryTests.setUp
    tearDown = tk.KernelBoundaryTests.tearDown
    verify = tk.KernelBoundaryTests.verify
    verified = tk.KernelBoundaryTests.verified
    rejected = tk.KernelBoundaryTests.rejected

    def test_exact_tails(self):
        self.verified(program(), proof())
        for left, right in (("lh", "rt"), ("lt", "rh"), ("rt", "lt")):
            bad = node("returns", node("evaluate-with", fact(left, right), node("hypothesis")))
            self.rejected(program(), proof(bad))

    def test_all_branches_and_scope(self):
        for index in range(7):
            self.rejected(program(), proof(**{str(index): node("hypothesis")}))
        self.rejected(program(), proof()[:-1])

    def test_conditional_hypothesis_requires_the_exact_tails(self):
        premise = fact("lt", "rt", "requires")
        conclusion = fact("lt", "rt")
        implication = node("apply", premise, node("hypothesis"), node("evaluate-known"))
        cc = node("returns", node("intro", node("evaluate-with", conclusion, implication)))
        guarded = program(returned(atom("true")))
        self.verified(guarded, proof(cc))

        wrong_premise = fact("lh", "rt", "requires")
        bogus = node("apply", wrong_premise, node("hypothesis"), node("evaluate-known"))
        self.rejected(guarded, proof(node("returns", node("intro",
            node("evaluate-with", conclusion, bogus)))))

    def test_original_distinct_parameters_and_fresh_names(self):
        for position, value in ((1, "x1"), (2, "x0"), (2, "missing"),
                                (3, "x0"), (4, "lh"), (5, "lt")):
            bad = proof()
            bad[position] = value
            self.rejected(program(), bad)
