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

# The parent session wires this module into runner.py; load it locally here so
# this isolated worktree can exercise the same public runner path.
if "spawn_certificate.shen" not in runner.MODULES:
    runner.MODULES.append("spawn_certificate.shen")


class SpawnCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = json.loads(
            (SHEN / "tests/fixtures/spawn_send_request.json").read_text())

    def request(self, mutate=None):
        program = copy.deepcopy(self.fixture)
        program["files"][2]["contents"][0]["proof"]["source"] = \
            "(spawn-send-all-runs)"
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
