"""Concrete two-process spawn/send/receive scheduling diagnostics."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
OTP = os.environ.get("LYNX_OTP") or shutil.which("erl")
SCRIPT = ROOT / "Shen/scripts/concurrent_probe.py"
FIXTURE = ROOT / "Shen/tests/fixtures/monitored_spawn_request.json"


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class SpawnSendRaceTests(unittest.TestCase):
    def test_child_send_and_root_receives_allow_independent_schedules(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(FIXTURE), "--module",
             "Erlang.monitored_spawn_probe", "--function", "run",
             "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        expected = ("[tuple [[atom before_msg] [atom after_msg] "
                    "[tuple [[atom DOWN] [atom normal]]]]]")
        self.assertEqual(shen["root_outcomes_shen"], f"[{expected}]")

        # Both traces are real executions of the same root/child pair: send
        # and receive steps are independently schedulable, but the child’s
        # message order and the root’s receive order remain distinguishable.
        traces = shen["scheduler_witnesses_shen"]
        self.assertIn("[send 1 0 [atom after_msg]] [receive 0 [atom before_msg]]", traces)
        self.assertIn("[receive 0 [atom before_msg]] [send 1 0 [atom after_msg]]", traces)

        # OTP witness uses acknowledgements as barriers, not sleeps: the
        # child cannot send the second value until the root consumed the first.
        otp = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
             'Parent=self(), Child=spawn(fun()->Parent!{self(),before_msg},'
             'receive {Parent,continue}->Parent!{self(),after_msg} end end),'
             'First=receive {Child,Value1}->Value1 end, Child!{Parent,continue},'
             'Second=receive {Child,Value2}->Value2 end,'
             'io:format("~p~n",[{First,Second}]),halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[-1], "{before_msg,after_msg}")
