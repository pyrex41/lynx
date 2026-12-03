"""OTP diagnostic for timer return/message shapes and expiry ordering."""
import os
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OTP = os.environ.get("LYNX_OTP") or shutil.which("erl")
FIXTURE = "Shen/tests/fixtures/timer_expiry_order.erl"


@unittest.skipUnless(OTP, "set LYNX_OTP or put erl on PATH for OTP controls")
class TimerExpiryOrderTests(unittest.TestCase):
    def test_timer_shapes_and_barrier_orderings(self):
        expression = (
            f'case compile:file("{FIXTURE}", [binary]) of '
            '{ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
            'Start=Module:start_timer_shape(), Send=Module:send_after_shape(), '
            'Expiry=Module:expiry_first(), Delivery=Module:delivery_before_cancel(), '
            'Races=lists:usort([Module:cancel_race()||_<-lists:seq(1,200)]), '
            'io:format("OTP=~s~nstart=~w~nsend=~w~nexpiry=~w~n'
            'delivery=~w~nraces=~w~n", '
            '[erlang:system_info(otp_release),Start,Send,Expiry,Delivery,Races]); '
            'Other->io:format("~p~n",[Other]),halt(1) end,halt().'
        )
        result = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval", expression],
            cwd=ROOT, text=True, capture_output=True, timeout=30,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        lines = result.stdout.strip().splitlines()
        self.assertEqual(len(lines), 6, result.stdout)
        self.assertTrue(lines[0].startswith("OTP="), result.stdout)
        self.assertTrue(lines[1].startswith("start={true,{timeout,"), result.stdout)
        self.assertIn("send={true,payload}", result.stdout)
        self.assertTrue(lines[3].startswith("expiry={{timeout,"), result.stdout)
        self.assertTrue(lines[4].startswith("delivery={{timeout,"), result.stdout)
        self.assertTrue(lines[4].endswith(",false}"), result.stdout)
        self.assertTrue(lines[5].startswith("races="), result.stdout)
        # cancel_timer/1 can report 0 when cancellation wins at a sub-ms
        # deadline, and false when expiry already won. The barrier race is
        # observed, not required to exhibit both scheduler outcomes.
        self.assertRegex(lines[5], r"\{<\d+\.\d+\.\d+>,(?:0|false),")


if __name__ == "__main__":
    unittest.main()
