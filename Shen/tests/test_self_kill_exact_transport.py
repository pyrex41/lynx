"""Executable parity probes only; this does not authorize theorem admission."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
MODELED = os.environ.get("LYNX_SELF_KILL_MODELED_TRANSPORT")
FIXTURE = ROOT / "Shen/tests/fixtures/self_kill_original_request.json"

spec = importlib.util.spec_from_file_location("lynx_runner", ROOT / "Shen/scripts/runner.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def normalize(value):
    if isinstance(value, dict):
        return {key: normalize(value[key]) for key in sorted(value) if key != "span"}
    if isinstance(value, list):
        return [normalize(item) for item in value]
    return value


def wire(value):
    return runner.json_data(normalize(value)).replace("(", "[").replace(")", "]")


@unittest.skipUnless(MODELED and Path(MODELED).is_file(), "set LYNX_SELF_KILL_MODELED_TRANSPORT to Lean emitter output")
class ExactTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = runner.read_json(FIXTURE.read_text())
        cls.snapshot = Path(MODELED).read_text().strip()

    def test_lean_emitter_matches_fixture_transport(self):
        # Executable printer/parser comparison, not a Lean proof about bytes.
        self.assertEqual(self.snapshot, wire(self.request))

    def test_parser_rejects_duplicate_fields(self):
        with self.assertRaises(runner.BackendError):
            runner.read_json('{"kind":"return","kind":"call"}')

    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to pinned Shen/JIT")
    def test_shen_jit_equality_probe_and_mutations(self):
        def run(value):
            expression = (
                "(do (set *hush* false) (pr (ca.json (sk.exact-transport "
                + self.snapshot + " " + wire(value) + "))))"
            )
            output = subprocess.run(
                [str(HOST), "eval", "-q",
                 "-l", str(ROOT / "Shen/shen/self_kill_exact_probe.shen"),
                 "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
                 "-e", expression],
                cwd=ROOT, text=True, capture_output=True, check=True, timeout=60,
            ).stdout.strip().splitlines()[-1]
            parsed, _ = json.JSONDecoder().raw_decode(output)
            return parsed

        self.assertIs(run(self.request), True)
        changed_span = copy.deepcopy(self.request)
        changed_span["files"][0]["contents"][0]["span"] = [123, 456]
        self.assertIs(run(changed_span), True)
        mutations = []
        changed = copy.deepcopy(self.request)
        changed["files"][0]["contents"][1]["body"]["body"]["computation"]["name"] = "exit_signal"
        mutations.append(changed)
        changed = copy.deepcopy(self.request)
        changed["files"][1]["contents"][0]["entries"][0]["purity"] = "pure"
        mutations.append(changed)
        changed = copy.deepcopy(self.request)
        changed["files"][1]["contents"][0]["entries"][1]["captures"] = []
        mutations.append(changed)
        changed = copy.deepcopy(self.request)
        changed["files"][0]["contents"][0]["body"]["body"]["body"]["body"]["body"]["cases"][1]["guard"]["name"] = "=="
        mutations.append(changed)
        changed = copy.deepcopy(self.request)
        changed["files"][0]["contents"][4]["body"]["computation"]["name"] = "self_signal"
        mutations.append(changed)
        changed = copy.deepcopy(self.request)
        changed["files"][0]["unexpected"] = True
        mutations.append(changed)
        for candidate in mutations:
            with self.subTest(candidate=candidate):
                self.assertIs(run(candidate), False)


if __name__ == "__main__":
    unittest.main()
