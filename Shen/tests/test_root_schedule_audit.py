"""Exhaustively enumerate the accepted root fragment and replay its traces.

This is a structural all-runs diagnostic, not a POR or certificate-acceptance
test. The OTP zero-timeout check is a separate control experiment.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import concurrent_probe
import single_root_replay

ROOT = Path(__file__).resolve().parents[2]
REQUEST = ROOT / "Shen/tests/fixtures/self_roundtrip.json"
CONCURRENT = ROOT / "Shen/shen/concurrent.shen"
ENCODER = ROOT / "Shen/tests/concurrent_oracle_encode.shen"


class RootScheduleAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.host = str(single_root_replay.runner.host())

    def lowered_root_code(self):
        request = json.loads(REQUEST.read_text())
        compiler = concurrent_probe.Compiler(request["files"], "Erlang.program.fun_table")
        code = compiler.call_source(
            "Erlang.lynx_self_roundtrip", "run", [],
            lambda value: [concurrent_probe.form("return", compiler.term(value))],
            256,
        )
        return concurrent_probe.encode(code)

    def explore(self):
        expression = (
            "(do (set *hush* false) (pr (ca.json (cc.explore (cc.start "
            + self.lowered_root_code()
            + ") 12))))"
        )
        completed = subprocess.run(
            [self.host, "eval", "-q", "-l", str(CONCURRENT), "-l", str(ENCODER),
             "-e", expression],
            cwd=ROOT, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        try:
            output = completed.stdout.strip().splitlines()[-1]
            decoded, end = json.JSONDecoder().raw_decode(output)
            while output[end:].strip():
                duplicate, consumed = json.JSONDecoder().raw_decode(output[end:].lstrip())
                self.assertEqual(duplicate, decoded, "unexpected extra Shen output")
                end = len(output) - len(output[end:].lstrip()) + consumed
            return decoded
        except json.JSONDecodeError as error:
            raise AssertionError(f"invalid Shen JSON output: {completed.stdout}") from error

    def test_every_structurally_enumerated_terminal_trace_replays(self):
        outcomes = self.explore()
        terminals = [outcome for outcome in outcomes if outcome[0] == "terminal"]
        self.assertTrue(terminals, "the accepted root fragment must have a terminal run")
        self.assertEqual(len(outcomes), 1, f"unexpected nonterminal or alternate runs: {outcomes}")
        traces = [terminal[2] for terminal in terminals]
        for events in traces:
            self.assertEqual(
                [event[0] for event in events],
                ["self", "send", "handle", "receive", "exit"],
                "the unique complete run must include queued-message handling",
            )

        # One terminal trace with no other outcome demonstrates one enabled
        # progression at each frontier for this exact single-process input.
        for events in traces:
            certificate = {
                "version": "single-root-replay-v1",
                "goal": {"kind": "atom", "value": "hello"},
                "trace": [{"index": 0, "event": event} for event in events],
            }
            with self.subTest(trace=events), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "trace.json"
                path.write_text(json.dumps(certificate))
                self.assertEqual(
                    single_root_replay.run(REQUEST, path, self.host, 12),
                    {"status": "witness", "accepted": False},
                )

    def test_otp_matching_and_mismatch_timeout_are_separate_controls(self):
        """A controlled OTP timeout distinguishes matching from mismatch.

        This is not the universal root theorem: ``after 0`` exists only to
        keep the intentionally nonmatching receive from blocking forever.
        """
        otp = os.environ.get("LYNX_OTP") or shutil.which("erl")
        if otp is None:
            self.skipTest("set LYNX_OTP to the pinned OTP executable")
        observed = []
        for sent in ("hello", "other"):
            expression = (
                f'self() ! {sent}, io:format("~p~n", '
                '[receive hello -> true after 0 -> false end]), halt().'
            )
            result = subprocess.run(
                [otp, "+S", "1:1", "+A", "0", "-noshell", "-eval",
                 expression],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            observed.append(result.stdout.strip().splitlines()[-1])
        self.assertEqual(observed, ["true", "false"])


if __name__ == "__main__":
    unittest.main()
