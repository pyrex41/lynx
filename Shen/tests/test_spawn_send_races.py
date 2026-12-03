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
        otp = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
             '{ok,M,B}=compile:file("Shen/tests/fixtures/monitored_spawn_probe.erl", [binary]),'
             '{module,M}=code:load_binary(M,"monitored_spawn_probe.erl",B),'
             '{First,Second,{\'DOWN\',Ref,process,Pid,Reason}}=M:run(),'
             'true=is_reference(Ref),true=is_pid(Pid),'
             'io:format("~w~n",[{First,Second,{\'DOWN\',Reason}}]),halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[-1], "{before_msg,after_msg,{'DOWN',normal}}")
