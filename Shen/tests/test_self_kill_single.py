"""Fresh single-law candidate probe, separate from production verification."""
import copy
import json
import os
from pathlib import Path
import subprocess
import unittest

import test_self_kill_exact_transport as transport

ROOT = transport.ROOT
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
FIXTURE = ROOT / "Shen/tests/fixtures/self_kill_single_request.json"
CERT = '[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs 2 64]]]'


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to pinned Shen/JIT")
class SingleLawCandidateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = transport.runner.read_json(FIXTURE.read_text())

    def run_candidate(self, value, field='"ensures"', cert=CERT):
        expression = (
            "(do (set *hush* false) (pr (ca.json (scx.single-candidate "
            + transport.wire(value) + " " + field + " " + cert + "))))"
        )
        output = subprocess.run(
            [str(HOST), "eval", "-q",
             "-l", str(ROOT / "Shen/shen/codec.shen"),
             "-l", str(ROOT / "Shen/shen/self_kill_source_compare.shen"),
             "-l", str(ROOT / "Shen/shen/self_kill_single_generated.shen"),
             "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
             "-e", expression],
            cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
        ).stdout.strip().splitlines()[-1]
        return json.JSONDecoder().raw_decode(output)[0]

    def test_only_original_single_law_with_explicit_payload(self):
        source, table, laws = self.request["files"]
        self.assertEqual([item["name"] for item in source["contents"]],
                         ["self_kill", "-self_kill/0-fun-0-", "self_kill_is_final:ensures"])
        self.assertEqual(len(table["contents"][0]["entries"]), 1)
        self.assertEqual([law["name"] for law in laws["contents"]], ["self_kill_is_final"])
        self.assertEqual(laws["contents"][0]["proof"]["source"], "(self-kill-all-runs 2 64)")
        self.assertEqual(self.run_candidate(self.request), ["candidate-only", "all-runs"])

    def test_changed_core_guard_table_expectation_and_payload_reject(self):
        mutations = []
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][1]["body"]["body"]["computation"]["name"] = "exit_signal"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][0]["body"]["body"]["body"]["body"]["body"]["cases"][1]["guard"]["name"] = "=="
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][1]["contents"][0]["entries"][0]["captures"] = []
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["contents"][2]["body"]["body"]["args"][1]["value"] = "survived"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][2]["contents"][0]["proof"]["source"] = "(self-kill-all-runs 2 63)"
        mutations.append(item)
        item = copy.deepcopy(self.request)
        item["files"][0]["unexpected"] = True
        mutations.append(item)
        for item in mutations:
            self.assertEqual(self.run_candidate(item), ["rejected"])

    def test_mode_and_proof_payload_are_exact(self):
        self.assertEqual(self.run_candidate(self.request, field='"reaches"'), ["rejected"])
        self.assertEqual(self.run_candidate(
            self.request,
            cert='[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs 2 63]]]'
        ), ["rejected"])
        self.assertEqual(self.run_candidate(
            self.request,
            cert='[["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [witness]]]'
        ), ["rejected"])

    def test_only_span_changes_are_normalized_away(self):
        value = copy.deepcopy(self.request)
        value["files"][0]["contents"][0]["span"] = [123, 456]
        self.assertEqual(self.run_candidate(value), ["candidate-only", "all-runs"])


if __name__ == "__main__":
    unittest.main()
