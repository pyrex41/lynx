"""End-to-end tests for the all-runs spawn/send certificate."""
import copy
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
SHEN = ROOT / "Shen"
sys.path.insert(0, str(SHEN / "scripts"))
import runner


class SpawnCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = json.loads(
            (SHEN / "tests/fixtures/spawn_send_request.json").read_text())

    def request(self, mutate=None):
        program = copy.deepcopy(self.fixture)
        if mutate:
            mutate(program)
        return program

    def verify(self, program):
        _, record = runner.verify(
            program, checker=os.getenv("LYNX_SHEN_CHECKER"))
        return record

    def test_actual_fixture_is_certified(self):
        record = self.verify(self.request())
        self.assertEqual(record["status"], "verified", record)
        self.assertEqual(record["verdict"]["laws"], [
            {"module": "Erlang.spawn_send_probe.laws", "name": "spawn_send", "arity": 0}
        ])

    def test_spawn_reaches_checks_the_exact_portable_witness(self):
        program = self.request()
        law = program["files"][2]["contents"][0]
        law["reaches"] = law.pop("ensures")
        trace = "(spawn-send-replay ((0 spawn) (0 send) (0 handle) (0 receive) (0 parent-exit) (0 child-exit)))"
        law["proof"]["source"] = trace
        self.assertEqual(self.verify(program)["status"], "verified")

        for invalid in (
            "(spawn-send-all-runs)",
            trace.replace("(0 handle) ", ""),
            trace.replace("(0 receive)", "(1 receive)"),
            trace.replace("(0 parent-exit) (0 child-exit)", "(0 child-exit) (0 parent-exit)"),
        ):
            law["proof"]["source"] = invalid
            self.assertEqual(self.verify(program)["status"], "rejected", invalid)

    def test_spawn_guard_checks_the_same_program_even_when_vacuous(self):
        program = self.request()
        law = program["files"][2]["contents"][0]
        guard = {
            "kind": "def", "span": [], "name": "premise", "params": [], "purity": "pure",
            "body": {"kind": "return", "span": [], "values": [
                {"kind": "atom", "span": [], "value": "true"},
            ]},
        }
        program["files"][0]["contents"].append(guard)
        law["requires"] = {"name": "premise", "purity": "pure"}
        self.assertEqual(self.verify(program)["status"], "verified")
        law["proof"]["source"] = "(closed-root-vacuous)"
        self.assertEqual(self.verify(program)["status"], "rejected")
        guard["body"]["values"][0]["value"] = "false"
        self.assertEqual(self.verify(program)["status"], "verified")
        for malformed in (
            lambda p: p["files"][1]["contents"][0]["entries"].clear(),
            lambda p: p["files"][2]["contents"][0]["requires"].update(name="run"),
            lambda p: p["files"][0]["contents"].append(
                copy.deepcopy(p["files"][0]["contents"][-1])),
        ):
            variant = copy.deepcopy(program)
            malformed(variant)
            self.assertEqual(self.verify(variant)["status"], "rejected")

    def test_rejects_capture_dispatch_and_length_mutations(self):
        cases = [
            lambda p: p["files"][0]["contents"][0]["body"]["body"]
                ["computation"]["values"][0]["captures"][0].update(name="WrongParent"),
            lambda p: p["files"][1]["contents"][0]["entries"][0]["body"]
                ["args"][0].update(name="WrongCapture"),
            lambda p: p["files"][1]["contents"][0]["entries"].append(
                copy.deepcopy(p["files"][1]["contents"][0]["entries"][0])),
            lambda p: p["files"][0]["contents"].append(
                copy.deepcopy(p["files"][0]["contents"][1])),
        ]
        for mutate in cases:
            with self.subTest(mutate=mutate):
                record = self.verify(self.request(mutate))
                self.assertEqual(record["status"], "rejected", record)
