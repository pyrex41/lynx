"""Kernel checks for induction over a list stored in a frozen tuple field."""

import unittest

import test_kernel as tk
from test_kernel import HOST, atom, fixture, local, node, returned, var


def tuple_term(items, sibling):
    return {"kind": "tuple", "elements": [items, sibling], "span": []}


def ev_tuple(items, sibling):
    return node("ev-tuple", [items, sibling])


def recursive_tuple_field_program():
    nil = {"kind": "nil", "span": []}
    cons = {"kind": "cons", "head": var("h"), "tail": var("t"), "span": []}
    pair_pattern = {"kind": "tuple", "elements": [var("items"), var("sibling")], "span": []}
    list_match = {"kind": "match", "expressions": [var("items")], "span": [], "cases": [
        {"patterns": [nil], "body": returned(atom("true")), "span": []},
        {"patterns": [cons],
         "body": local("ensures", tuple_term(var("t"), var("sibling"))), "span": []},
        {"patterns": [var("other")], "body": returned(atom("true")), "span": []},
    ]}
    body = {"kind": "match", "expressions": [var()], "span": [], "cases": [
        {"patterns": [pair_pattern], "body": list_match, "span": []},
        {"patterns": [var("not_pair")], "body": returned(atom("true")), "span": []},
    ]}
    return fixture(1, body)


def field_induction(cons_proof, other_proof=None):
    if other_proof is None:
        other_proof = node("normalize")
    return node("cases-tuple", "x0", ["items", "sibling"],
                node("induct-list-field", "pair", "items", "head", "tail",
                     node("normalize"), cons_proof, node("normalize")),
                other_proof)


@unittest.skipUnless(HOST.is_file() or tk.NATIVE,
                     "set LYNX_SHEN_HOST to the Shen/JIT executable")
class TupleFieldInductionTests(unittest.TestCase):
    setUp = tk.KernelBoundaryTests.setUp
    tearDown = tk.KernelBoundaryTests.tearDown
    verify = tk.KernelBoundaryTests.verify
    verified = tk.KernelBoundaryTests.verified
    rejected = tk.KernelBoundaryTests.rejected

    def test_induction_unfolds_recursive_call_with_exact_tuple_field_ih(self):
        recursive_call = ev_tuple(node("ev-var", "tail"), node("ev-var", "sibling"))
        ih = node("returns", "Erlang.subject", "ensures", [recursive_call],
                  node("ev-atom", "true"))
        cons_proof = node("returns", node("evaluate-with", ih, node("hypothesis")))

        self.verified(recursive_tuple_field_program(), field_induction(cons_proof))

    def test_induction_rejects_wrong_field_and_changed_frozen_sibling(self):
        recursive_call = ev_tuple(node("ev-var", "tail"), node("ev-var", "sibling"))
        false_sibling_fact = node("returns", "Erlang.subject", "ensures",
                                  [ev_tuple(node("ev-var", "tail"), node("ev-var", "head"))],
                                  node("ev-atom", "false"))
        wrong_field_proof = node("cases-tuple", "x0", ["items", "sibling"],
            node("induct-list-field", "pair", "sibling", "head", "tail",
                 node("normalize"),
                 node("returns", node("evaluate-with", node("returns",
                     "Erlang.subject", "ensures", [recursive_call],
                     node("ev-atom", "true")), node("hypothesis"))),
                 node("normalize")), node("normalize"))

        self.rejected(recursive_tuple_field_program(), wrong_field_proof)
        self.rejected(recursive_tuple_field_program(),
                      field_induction(node("returns", node("evaluate-with", false_sibling_fact,
                                                           node("hypothesis")))))

    def test_induction_hypothesis_does_not_escape_the_tuple_branch(self):
        recursive_call = ev_tuple(node("ev-var", "tail"), node("ev-var", "sibling"))
        ih = node("returns", "Erlang.subject", "ensures", [recursive_call],
                  node("ev-atom", "true"))
        in_scope = node("returns", node("evaluate-with", ih, node("hypothesis")))

        self.rejected(recursive_tuple_field_program(),
                      field_induction(in_scope, node("hypothesis")))
