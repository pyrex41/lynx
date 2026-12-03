"""Positive timer delays stay outside the modeled diagnostic domain."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
OTP = os.environ.get("LYNX_OTP") or shutil.which("erl")
SCRIPT = ROOT / "Shen/scripts/concurrent_probe.py"
FIXTURE = ROOT / "Shen/tests/fixtures/timer_cancel_request.json"


def replace_timer_delays(node, delay):
    """Change only generated send_after timeout arguments."""
    if isinstance(node, dict):
        if (node.get("kind") == "remote_call"
                and node.get("module") == "Erlang.erlang"
                and node.get("name") == "send_after"):
            node["args"][0]["value"] = delay
        for value in node.values():
            replace_timer_delays(value, delay)
    elif isinstance(node, list):
        for value in node:
            replace_timer_delays(value, delay)


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class PositiveTimerDomainTests(unittest.TestCase):
    def test_generated_positive_delay_is_rejected_until_modeled(self):
        request = json.loads(FIXTURE.read_text())
        replace_timer_delays(request, 60000)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "positive_timer_request.json"
            path.write_text(json.dumps(request))
            result = subprocess.run(
                ["python3", str(SCRIPT), str(path), "--module",
                 "Erlang.timer_cancel_probe", "--function", "run",
                 "--host", str(HOST), "--fuel", "20"],
                cwd=ROOT, text=True, capture_output=True, timeout=35,
            )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        diagnostic = json.loads(result.stdout)
        self.assertEqual(diagnostic["status"], "unsupported")
        self.assertIn("only zero-delay send_after is modeled", diagnostic["reason"])
        self.assertFalse(diagnostic["accepted"])

    @unittest.skipUnless(OTP, "set LYNX_OTP or put erl on PATH for OTP controls")
    def test_otp_timer_controls_use_message_barriers(self):
        # Long deadlines provide a practical barrier window, not a guarantee
        # against arbitrary process or VM suspension.
        expression = r"""
            Parent = self(),
            Ref1 = erlang:send_after(60000, Parent, early),
            Remaining = erlang:cancel_timer(Ref1),
            Ref2 = erlang:send_after(0, Parent, fired),
            fired = receive M1 -> M1 end,
            AfterFire = erlang:cancel_timer(Ref2),
            {Dest, DestMon} = spawn_monitor(fun() -> receive stop -> ok end end),
            Ref3 = erlang:send_after(60000, Dest, destination_timer),
            Dest ! stop,
            {'DOWN', DestMon, process, Dest, normal} =
                receive D = {'DOWN', DestMon, process, Dest, normal} -> D end,
            DestinationRemaining = erlang:cancel_timer(Ref3),
            {Owner, OwnerMon} = spawn_monitor(fun() ->
                OwnerRef = erlang:send_after(60000, Parent, owner_timer),
                Parent ! {owner_armed, OwnerRef}
            end),
            {owner_armed, OwnerRef} = receive A -> A end,
            {'DOWN', OwnerMon, process, Owner, normal} =
                receive Down = {'DOWN', OwnerMon, process, Owner, normal} -> Down end,
            OwnerRemaining = erlang:cancel_timer(OwnerRef),
            io:format("~p~n", [{is_integer(Remaining) andalso Remaining > 0,
                                AfterFire,
                                DestinationRemaining,
                                is_integer(OwnerRemaining) andalso OwnerRemaining > 0}]),
            halt().
        """
        result = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval", expression],
            cwd=ROOT, text=True, capture_output=True, timeout=30,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip().splitlines()[-1],
                         "{true,false,false,true}")


if __name__ == "__main__":
    unittest.main()
