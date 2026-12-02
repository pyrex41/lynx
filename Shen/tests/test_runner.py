"""End-to-end JSON protocol, lossless transport and failure-report checks."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SHEN = ROOT / "Shen"
RUNNER = SHEN / "scripts/runner.py"
FIXTURE = ROOT / "test/fixtures/translations/sum.json"
PROOFS = SHEN / "proofs/sum.sexp"


class RunnerIntegrationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="lynx-shen-runner-")
        self.directory = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def serve(self, data):
        result = subprocess.run([sys.executable, str(RUNNER), "--stdio"],
                                input=data + "\n", text=True, capture_output=True,
                                cwd=ROOT, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return [json.loads(line) for line in result.stdout.splitlines()]

    def shen_sum_request(self):
        request = json.loads(FIXTURE.read_text())
        request.update(command="verify", options={}, debug_dir=str(self.directory / "evidence"))
        declarations = request["files"][-1]["contents"]
        declarations[0]["proof"]["source"] = "(normalize)"
        declarations[1]["params"] = ["χ"]
        declarations[1]["proof"]["source"] = '(cases-integer "χ" (normalize) (vacuous))'
        declarations[2]["proof"]["source"] = '(use "Erlang.sum.laws" "sum_empty" 0)'
        return request

    def test_original_protocol_preserves_unicode_strings_and_law_parameters(self):
        request = self.shen_sum_request()
        request["debug_dir"] = str(self.directory / "☃-evidence")
        for file in request["files"]:
            file["file"] = 'source "雪".erl'
        messages = self.serve(json.dumps(request, ensure_ascii=False))
        self.assertEqual(messages[-1], {"status": "done"})
        self.assertEqual([message["module"] for message in messages[:-1]],
                         [file["module"] for file in request["files"]])
        self.assertTrue(all(message["status"] == "ok" for message in messages[:-1]), messages)
        self.assertTrue(all(message["file"] == 'source "雪".erl' for message in messages[:-1]))
        saved = json.loads((Path(request["debug_dir"]) / "request.json").read_text())
        self.assertEqual(saved, request)

    def test_duplicate_json_keys_and_unknown_protocol_fields_fail_closed(self):
        for data in (
            '{"version":"1.0","version":"evil","files":[]}',
            '{"version":"1.0","files":[],"axiom":"trust"}',
            '{"version":"1.0","files":[],"options":{"trust":true}}',
        ):
            with self.subTest(data=data):
                messages = self.serve(data)
                self.assertEqual(len(messages), 1)
                self.assertEqual(messages[0]["status"], "failure")

    def test_unpaired_surrogate_fails_without_poisoning_the_next_request(self):
        request = self.shen_sum_request()
        invalid = self.shen_sum_request()
        invalid["files"][0]["file"] = "\ud800"
        payload = "\n".join([json.dumps(invalid), json.dumps(request)])

        first, *reports, terminal = self.serve(payload)
        self.assertEqual(first["status"], "failure")
        self.assertIn("unpaired Unicode surrogate", first["message"])
        self.assertEqual(terminal, {"status": "done"})
        self.assertEqual([report["module"] for report in reports],
                         [file["module"] for file in request["files"]])
        self.assertTrue(all(report["status"] == "ok" for report in reports), reports)
        saved = json.loads((Path(request["debug_dir"]) / "request.json").read_text())
        self.assertEqual(saved, request)

    def test_false_recheck_never_leaves_a_verified_report(self):
        fixture = self.directory / "input.json"
        original = json.loads(FIXTURE.read_text())
        fixture.write_text(json.dumps(original))
        out = self.directory / "check"
        command = [sys.executable, str(RUNNER), "fixture", str(fixture),
                   "--proofs", str(PROOFS), "--out", str(out)]
        first = subprocess.run(command, capture_output=True, text=True, timeout=30, cwd=ROOT)
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        for definition in original["files"][1]["contents"]:
            if definition["name"] == "sum_empty_ensures":
                definition["body"] = {"kind": "return", "span": [],
                    "values": [{"kind": "atom", "value": "false", "span": []}]}
        fixture.write_text(json.dumps(original))
        second = subprocess.run(command, capture_output=True, text=True, timeout=30, cwd=ROOT)
        self.assertNotEqual(second.returncode, 0)
        self.assertEqual(json.loads((out / "report.json").read_text())["status"], "rejected")
        self.assertEqual(json.loads((out / "verdict.json").read_text())["status"], "rejected")


if __name__ == "__main__":
    unittest.main()
