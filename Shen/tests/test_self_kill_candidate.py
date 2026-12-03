"""No-Lean experiment for a candidate-only dispatch; never verifies a law."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import unittest

import test_self_kill_exact_transport as transport


ROOT = transport.ROOT
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
CERT = '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs]]]'
CANDIDATE = ["candidate-only", ["Elixir.SelfKillProofsTest.laws", "self_kill_is_final", 0], "all-runs"]


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to pinned Shen/JIT")
class CandidateDispatchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # This external pin is not a proof of parser or native equivalence.
        data = transport.FIXTURE.read_bytes()
        if hashlib.sha256(data).hexdigest() != "e5a87b3f088275127fa6cd4cfcb4455a635cf114c9c939981df0ee15f1019f5b":
            raise AssertionError("unexpected request snapshot")
        cls.request = transport.runner.read_json(data.decode())
        cls.snapshot = transport.wire(cls.request)

    def run_candidate(self, request, field='"ensures"', certificates=CERT, snapshot=None):
        expression = (
            "(do (set *hush* false) (pr (ca.json (scx.candidate "
            + (self.snapshot if snapshot is None else snapshot) + " " + transport.wire(request) + " " + field + " "
            + certificates + "))))"
        )
        result = subprocess.run(
            [str(HOST), "eval", "-q",
             "-l", str(ROOT / "Shen/shen/self_kill_candidate_probe.shen"),
             "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
             "-e", expression],
            cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
        ).stdout.strip().splitlines()[-1]
        return json.JSONDecoder().raw_decode(result)[0]

    def test_exact_candidate_is_not_a_verified_verdict(self):
        self.assertEqual(self.run_candidate(self.request), CANDIDATE)

    def test_mode_and_certificate_are_exact(self):
        certs = [
            '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-witness]]]',
            '[["Elixir.SelfKillProofsTest.laws" "self_signal_may_exit" 0 [self-kill-all-runs]]]',
            '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 1 [self-kill-all-runs]]]',
            '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs]]'
            ' ["Elixir.SelfKillProofsTest.laws" "self_signal_may_exit" 0 [witness]]]',
            "[]",
        ]
        self.assertEqual(self.run_candidate(self.request, field='"reaches"'), ["rejected"])
        for cert in certs:
            with self.subTest(certificate=cert):
                self.assertEqual(self.run_candidate(self.request, certificates=cert), ["rejected"])

    def test_request_mutations_are_rejected(self):
        changes = []
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][1]["body"]["body"]["computation"]["name"] = "exit_signal"
        changes.append(item)
        item = copy.deepcopy(self.request)
        item["files"][1]["contents"][0]["entries"][0]["captures"] = []
        changes.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][0]["body"]["body"]["body"]["body"]["body"]["cases"][1]["guard"]["name"] = "=="
        changes.append(item)
        item = copy.deepcopy(self.request)
        item["files"][2]["contents"][0]["ensures"]["name"] = "other"
        changes.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["unexpected"] = True
        changes.append(item)
        for changed in changes:
            self.assertEqual(self.run_candidate(changed), ["rejected"])

    def test_span_only_change_is_ignored_by_external_normalizer(self):
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][0]["span"] = [999]
        self.assertEqual(self.run_candidate(item), CANDIDATE)

    def test_untrusted_snapshot_must_never_be_used_for_admission(self):
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][1]["body"]["body"]["computation"]["name"] = "exit_signal"
        # This deliberately demonstrates why the probe's snapshot parameter
        # cannot be exposed as a caller-controlled production checker input.
        self.assertEqual(self.run_candidate(item, snapshot=transport.wire(item)), CANDIDATE)


if __name__ == "__main__":
    unittest.main()
