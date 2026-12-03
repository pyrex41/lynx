"""Differential checks for map's callback and exception boundaries.

These tests do not prove that sj.member-candidates, scoped substitution, or the
JSON/table validator correspond to the generated Lean semantics. In particular,
that still requires a semantic bridge from accepted function references and
in-scope parameters to the actual dynamic dispatcher, including exceptional
and blocked evaluations.
"""
import shutil
import subprocess
import unittest

from test_kernel import HOST, Symbol, node
import test_runtime as runtime
from test_runtime import ok, trimmed_fixture, value


@unittest.skipUnless(HOST.is_file() and shutil.which("erl"),
                     "requires Shen/JIT and Erlang")
class HigherOrderPremiseDifferentialTests(unittest.TestCase):
    setUp = runtime.RuntimeBoundaryTests.setUp
    tearDown = runtime.RuntimeBoundaryTests.tearDown
    probe = runtime.RuntimeBoundaryTests.probe

    def test_map_callback_exception_order_matches_otp(self):
        callbacks = {"-map_returns_list_requires/2-fun-0-",
                     "-map_returns_list_requires/2-fun-1-"}
        program = trimmed_fixture("higher_order", "higher_order",
                                  callbacks | {"map"}, callbacks)
        identity = value("function", Symbol("jfalse"), "higher_order",
                         "-map_returns_list_requires/2-fun-1-", "1", [])
        wrong_arity = value("function", Symbol("jfalse"), "higher_order",
                            "-map_returns_list_requires/2-fun-1-", "2", [])
        not_function = value("atom", "not_fun")
        nil = value("nil")
        singleton = value("cons", value("int", "7"), nil)
        improper = value("cons", value("int", "7"), value("atom", "tail"))
        badarity = value("tuple", [value("atom", "badarity"),
                                    value("tuple", [wrong_arity, singleton])])
        badfun = value("tuple", [value("atom", "badfun"), not_function])
        cases = [
            ("empty ignores bad callback", "[], not_fun", nil, not_function,
             "ok", ok(nil)),
            ("non-function", "[7], not_fun", singleton, not_function,
             "badfun", node("error", "error", badfun)),
            ("wrong arity", "[7], fun(_, _) -> ok end", singleton, wrong_arity,
             "badarity", node("error", "error", badarity)),
            ("callback before improper tail", "[7|tail], not_fun", improper, not_function,
             "badfun", node("error", "error", badfun)),
            ("improper tail after callback", "[7|tail], fun(X) -> X end", improper, identity,
             "function_clause", node("error", "error", value("atom", "function_clause"))),
        ]
        for label, args, items, callback, category, expected in cases:
            with self.subTest(label=label):
                expression = (
                    "M = fun F([], _) -> []; F([H|T], C) -> [C(H)|F(T,C)] end, "
                    f"try M({args}) of _ -> io:format(\"ok\") "
                    "catch error:{badfun,_} -> io:format(\"badfun\"); "
                    "error:{badarity,_} -> io:format(\"badarity\"); "
                    "error:function_clause -> io:format(\"function_clause\") end, halt()."
                )
                otp = subprocess.run(["erl", "-noshell", "-eval", expression],
                                     capture_output=True, text=True, check=True, timeout=20)
                self.assertEqual(otp.stdout, category)
                self.probe(program, [items, callback], module="Erlang.higher_order",
                           name="map", expected=expected)
