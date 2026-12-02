"""The diagnostic probe consumes the original workers example's Core data."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
OTP = os.environ.get("LYNX_OTP") or shutil.which("erl")
SCRIPT = ROOT / "Shen/scripts/concurrent_probe.py"
FIXTURE = ROOT / "Shen/tests/fixtures/workers_original_request.json"
MONITOR_FIXTURE = ROOT / "Shen/tests/fixtures/monitored_spawn_request.json"
MONITOR_KILL_FIXTURE = ROOT / "Shen/tests/fixtures/monitored_kill_request.json"
EXIT_SEND_RACE_FIXTURE = ROOT / "Shen/tests/fixtures/exit_send_race_request.json"
EXIT_SEND_INTERLEAVING_FIXTURE = ROOT / "Shen/tests/fixtures/exit_send_interleaving_request.json"
DEMONITOR_FLUSH_FIXTURE = ROOT / "Shen/tests/fixtures/demonitor_flush_request.json"
TIMER_CANCEL_FIXTURE = ROOT / "Shen/tests/fixtures/timer_cancel_request.json"
PERSISTENT_TERM_FIXTURE = ROOT / "Shen/tests/fixtures/persistent_term_request.json"
sys.path.insert(0, str(ROOT / "Shen/scripts"))
from concurrent_probe import shen_list_items


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class ConcurrentProbeTests(unittest.TestCase):
    def probe(self, program, fuel=32):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "request.json"
            path.write_text(json.dumps(program))
            result = subprocess.run(["python3", str(SCRIPT), str(path), "--module", "Elixir.WorkersProofsTest",
                                     "--law", "sum_workers_is_three", "--host", str(HOST), "--fuel", str(fuel)],
                                    cwd=ROOT, text=True, capture_output=True, timeout=35)
            return result.returncode, json.loads(result.stdout)

    def test_original_workers_and_mutated_worker_are_explored_but_never_accepted(self):
        program = json.loads(FIXTURE.read_text())
        status, result = self.probe(program)
        self.assertEqual(status, 0, result)
        self.assertEqual(result["accepted"], False)
        self.assertGreater(result["terminal_runs"], 0)
        self.assertEqual((result["deadlocks"], result["cutoffs"], result["blocked"]), (0, 0, 0))
        self.assertEqual(result["root_values_shen"], "[[atom true]]")
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["args"][1]["value"] = 4
        status, result = self.probe(changed)
        self.assertEqual(status, 0, result)
        self.assertEqual(result["root_values_shen"], "[[atom false]]")
        self.assertFalse(result["accepted"])

    def test_cutoff_and_unsupported_effect_never_become_verdicts(self):
        program = json.loads(FIXTURE.read_text())
        status, result = self.probe(program, fuel=2)
        self.assertEqual(status, 0, result)
        self.assertGreater(result["cutoffs"], 0)
        self.assertEqual(result["terminal_runs"], 0)
        self.assertFalse(result["accepted"])
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["name"] = "link"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        self.assertFalse(result["accepted"])

    def test_rejects_wrong_dispatch_table_and_call_purity(self):
        program = json.loads(FIXTURE.read_text())
        changed = copy.deepcopy(program)
        theorem = next(item for file in changed["files"] for item in file["contents"]
                       if item.get("kind") == "theorem")
        theorem["table"] = "Erlang.program.unrelated"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["purity"] = "pure"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        self.assertFalse(result["accepted"])

    def test_closed_monitored_spawn_core_matches_ordered_otp_witness(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(MONITOR_FIXTURE), "--module",
             "Erlang.monitored_spawn_probe", "--function", "run", "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(
            shen["root_values_shen"],
            "[[tuple [[atom before_msg] [atom after_msg] [tuple [[atom DOWN] [reference 1] "
            "[atom process] [pid 1] [atom normal]]]]]]")
        self.assertEqual(
            shen["root_receive_witnesses_shen"],
            "[[[atom before_msg] [atom after_msg] [tuple [[atom DOWN] [atom normal]]]]]")
        self.assertEqual(
            shen["root_outcomes_shen"],
            "[[tuple [[atom before_msg] [atom after_msg] [tuple [[atom DOWN] [atom normal]]]]]]")

        otp = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/monitored_spawn_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'io:format("~p~n",[Module:canonical()]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[-1], "{before_msg,after_msg,{'DOWN',normal}}")

    def test_closed_monitored_kill_core_matches_reason_and_full_scheduler_trace(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(MONITOR_KILL_FIXTURE), "--module",
             "Erlang.monitored_kill_probe", "--function", "run", "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertEqual((shen["terminal_runs"], shen["deadlocks"], shen["cutoffs"], shen["blocked"]),
                         (1, 0, 0, 0))
        self.assertEqual(shen["root_receive_witnesses_shen"],
                         "[[[tuple [[atom DOWN] [atom killed]]]]]")
        self.assertEqual(shen["root_outcomes_shen"],
                         "[[tuple [[atom DOWN] [atom killed]]]]")
        self.assertEqual(
            shen["scheduler_witnesses_shen"],
            "[[[spawn-monitor 0 1] [self 1] [exit-self 1 [atom kill]] "
            "[exit-signal 1 [atom killed]] [monitor-down 1 0 [atom killed]] "
            "[handle 0 1 [tuple [[atom DOWN] [atom killed]]]] "
            "[receive 0 [tuple [[atom DOWN] [atom killed]]]] "
            "[exit 0 [tuple [[atom DOWN] [atom killed]]]]]]")

        otp = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/monitored_kill_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'io:format("~p~n",[Module:canonical()]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[-1], "{'DOWN',killed}")

    def test_closed_exit_send_core_preserves_cross_process_message_order(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(EXIT_SEND_RACE_FIXTURE), "--module",
             "Erlang.exit_send_race_probe", "--function", "run", "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(
            shen["root_values_shen"],
            "[[tuple [[atom ready] [atom go_ack] [atom hold_ack] "
            "[tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom killed]]]]]]")
        self.assertEqual(
            shen["root_receive_witnesses_shen"],
            "[[[atom ready] [atom go_ack] [atom hold_ack] [tuple [[atom DOWN] [atom killed]]]]]")
        self.assertEqual(
            shen["root_outcomes_shen"],
            "[[tuple [[atom ready] [atom go_ack] [atom hold_ack] "
            "[tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom killed]]]]]]")

        otp = subprocess.run(
            [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/exit_send_race_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'io:format("~p~n",[Module:canonical()]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[-1], "{ready,go_ack,hold_ack,{'DOWN',killed}}")

    def test_relayed_exit_send_race_matches_both_otp_terminal_reasons(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(EXIT_SEND_INTERLEAVING_FIXTURE), "--module",
             "Erlang.exit_send_interleaving_probe", "--function", "run", "--host", str(HOST), "--fuel", "50"],
            cwd=ROOT, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(
            shen["root_values_shen"],
            "[[tuple [[atom ack] [tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom killed]]]]] "
            "[tuple [[atom ack] [tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom normal]]]]]]")
        self.assertEqual(
            shen["root_receive_witnesses_shen"],
            "[[[atom ready] [atom ack] [tuple [[atom DOWN] [atom killed]]]] "
            "[[atom ready] [atom ack] [tuple [[atom DOWN] [atom normal]]]]]")
        self.assertEqual(
            shen["root_outcomes_shen"],
            "[[tuple [[atom ack] [tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom killed]]]]] "
            "[tuple [[atom ack] [tuple [[atom DOWN] [reference 1] [atom process] [pid 1] [atom normal]]]]]]")

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/exit_send_interleaving_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Outcomes=lists:usort([Module:canonical() || _<-lists:seq(1,10000)]), '
             'io:format("~p~n",[Outcomes]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=45)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertIn(otp.stdout.strip().splitlines()[-1], {
            "[{'DOWN',killed}]", "[{'DOWN',normal}]", "[{'DOWN',killed},{'DOWN',normal}]"})

    def test_demonitor_flush_removes_queued_down_but_without_flush_keeps_it(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        cases = {
            "flush": (
                "[[tuple [[atom true] [atom timeout]]] [tuple [[atom false] [atom timeout]]]]",
                "[[[atom ready] [atom ack]]]",
            ),
            "without_flush": (
                "[[tuple [[atom true] [atom timeout]]] "
                "[tuple [[atom false] [tuple [[atom DOWN] [reference 1] [atom process] "
                "[pid 1] [atom normal]]]]]]",
                "[[[atom ready] [atom ack]] "
                "[[atom ready] [atom ack] [tuple [[atom DOWN] [atom normal]]]]]",
            ),
        }
        for function, (values, receives) in cases.items():
            with self.subTest(function=function):
                result = subprocess.run(
                    ["python3", str(SCRIPT), str(DEMONITOR_FLUSH_FIXTURE), "--module",
                     "Erlang.demonitor_flush_probe", "--function", function,
                     "--host", str(HOST), "--fuel", "50"],
                    cwd=ROOT, text=True, capture_output=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                shen = json.loads(result.stdout)
                self.assertEqual(shen["status"], "explored")
                self.assertFalse(shen["accepted"])
                self.assertEqual(shen["terminal_runs"], 31250)
                self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
                self.assertEqual(shen["root_values_shen"], values)
                self.assertEqual(shen["root_receive_witnesses_shen"], receives)

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/demonitor_flush_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Flush=lists:usort([Module:canonical_flush()||_<-lists:seq(1,10000)]), '
             'NoFlush=lists:usort([Module:canonical_without_flush()||_<-lists:seq(1,10000)]), '
             'io:format("flush=~w~nwithout=~w~n",[Flush,NoFlush]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        lines = otp.stdout.strip().splitlines()
        self.assertEqual(len(lines), 2, otp.stdout)
        self.assertTrue(lines[0].startswith("flush="), otp.stdout)
        self.assertTrue(lines[1].startswith("without="), otp.stdout)
        self.assertIn(lines[0], {"flush=[{false,timeout}]",
                                 "flush=[{false,timeout},{true,timeout}]"})
        self.assertIn(lines[1], {"without=[{false,{'DOWN',normal}}]",
                                 "without=[{false,{'DOWN',normal}},{true,timeout}]"})

    def test_closed_timer_cancel_race_and_forced_fire_before_cancel(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        expected = {
            "run": (
                "[[tuple [[integer 0] [atom timeout]]] [tuple [[atom false] [atom timeout]]] "
                "[tuple [[atom false] [atom fired]]]]",
                "[[] [[atom fired]]]",
            ),
            "fire_first": (
                "[[tuple [[atom false] [atom fired]]]]",
                "[[[atom fired]]]",
            ),
            "cross_process": (
                "[[integer 0] [atom false]]",
                "[[[integer 0]] [[atom false]]]",
            ),
            "target_exit": (
                "[[atom false]]",
                "[[[tuple [[atom DOWN] [atom normal]]]]]",
            ),
            "creator_exit": (
                "[[atom fired]]",
                "[[[tuple [[atom DOWN] [atom normal]]] [atom fired]]]",
            ),
        }
        for function, (outcomes, receives) in expected.items():
            with self.subTest(function=function):
                result = subprocess.run(
                    ["python3", str(SCRIPT), str(TIMER_CANCEL_FIXTURE), "--module",
                     "Erlang.timer_cancel_probe", "--function", function,
                     "--host", str(HOST), "--fuel", "14"],
                    cwd=ROOT, text=True, capture_output=True, timeout=35)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                shen = json.loads(result.stdout)
                self.assertEqual(shen["status"], "explored")
                self.assertFalse(shen["accepted"])
                self.assertGreater(shen["terminal_runs"], 0)
                self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
                self.assertEqual(shen["root_outcomes_shen"], outcomes)
                self.assertEqual(shen["root_receive_witnesses_shen"], receives)

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/timer_cancel_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Race=lists:usort([Module:run()||_<-lists:seq(1,10000)]), '
             'Fire=lists:usort([Module:fire_first()||_<-lists:seq(1,10000)]), '
             'Cross=lists:usort([Module:cross_process()||_<-lists:seq(1,10000)]), '
             'TargetExit=lists:usort([Module:target_exit()||_<-lists:seq(1,10000)]), '
             'CreatorExit=lists:usort([Module:creator_exit()||_<-lists:seq(1,10000)]), '
             'io:format("OTP=~s~nrace=~w~nfire=~w~ncross=~w~ntarget_exit=~w~ncreator_exit=~w~n",'
             '[erlang:system_info(otp_release),Race,Fire,Cross,TargetExit,CreatorExit]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=100)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        lines = otp.stdout.strip().splitlines()
        self.assertEqual(len(lines), 6, otp.stdout)
        self.assertTrue(lines[0].startswith("OTP="), otp.stdout)
        self.assertEqual(lines[1], "race=[{0,timeout}]")
        self.assertEqual(lines[2], "fire=[{false,fired}]")
        self.assertIn(lines[3], {"cross=[0]", "cross=[false]", "cross=[0,false]", "cross=[false,0]"})
        self.assertEqual(lines[4], "target_exit=[false]")
        self.assertEqual(lines[5], "creator_exit=[fired]")

    def test_closed_persistent_term_shared_visibility_and_commit_step(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(PERSISTENT_TERM_FIXTURE), "--module",
             "Erlang.persistent_term_probe", "--function", "run",
             "--host", str(HOST), "--fuel", "32"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertFalse(shen["accepted"])
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(shen["root_outcomes_shen"],
                         "[[tuple [[atom visible] [atom true] [atom missing]]]]")
        self.assertEqual(shen["root_receive_witnesses_shen"], "[[[atom visible]]]")
        traces = shen["scheduler_witnesses_shen"]
        for event in ("[persistent-stage 0 [atom lynx_probe_key]]",
                      "[persistent-commit 0 [atom lynx_probe_key]",
                      "[persistent-get 1 [atom lynx_probe_key]]",
                      "[persistent-stage-erase 0 [atom lynx_probe_key]]",
                      "[persistent-commit-erase 0 [atom lynx_probe_key]]"):
            self.assertIn(event, traces)
        self.assertLess(traces.index("[persistent-stage 0 [atom lynx_probe_key]]"),
                        traces.index("[persistent-commit 0 [atom lynx_probe_key]"))
        self.assertLess(traces.index("[persistent-commit 0 [atom lynx_probe_key]"),
                        traces.index("[spawn 0 1]"))
        self.assertLess(traces.index("[spawn 0 1]"),
                        traces.index("[persistent-get 1 [atom lynx_probe_key]]"))
        self.assertLess(traces.index("[persistent-stage-erase 0 [atom lynx_probe_key]]"),
                        traces.index("[persistent-commit-erase 0 [atom lynx_probe_key]]"))

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/persistent_term_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Runs=lists:usort([Module:run()||_<-lists:seq(1,1000)]), '
             'io:format("OTP=~s~nruns=~w~n",[erlang:system_info(otp_release),Runs]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        lines = otp.stdout.strip().splitlines()
        self.assertEqual(len(lines), 2, otp.stdout)
        self.assertTrue(lines[0].startswith("OTP="), otp.stdout)
        self.assertEqual(lines[1], "runs=[{visible,true,missing}]")

    def test_persistent_update_retains_message_while_staged(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(PERSISTENT_TERM_FIXTURE), "--module",
             "Erlang.persistent_term_probe", "--function", "queued_signal",
             "--host", str(HOST), "--fuel", "24"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(shen["root_outcomes_shen"], "[[atom queued]]")
        traces = shen["scheduler_witnesses_shen"]
        staged_delivery = ("[persistent-stage 0 [atom lynx_queued_key]]",
                           "[send 1 0 [atom queued]]",
                           "[handle 0 1 [atom queued]]",
                           "[persistent-commit 0 [atom lynx_queued_key]]")
        for event in staged_delivery:
            self.assertIn(event, traces)
        offsets = [traces.index(event) for event in staged_delivery]
        self.assertEqual(offsets, sorted(offsets))

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/persistent_term_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Runs=lists:usort([Module:queued_signal()||_<-lists:seq(1,1000)]), '
             'io:format("OTP=~s~nruns=~w~n",[erlang:system_info(otp_release),Runs]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=30)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        self.assertEqual(otp.stdout.strip().splitlines()[1], "runs=[queued]")

    def test_persistent_writers_serialize_while_stage_is_pending(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(PERSISTENT_TERM_FIXTURE), "--module",
             "Erlang.persistent_term_probe", "--function", "racing_puts",
             "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertGreater(shen["terminal_runs"], 0)
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(shen["root_outcomes_shen"], "[[atom one] [atom two]]")
        self.assertTrue(shen["persistent_serialization_invariant"],
                        "every terminal scheduler trace must pair each persistent stage with its matching commit")
        traces = shen["scheduler_witnesses_shen"]
        self.assertIn("[persistent-commit", traces)
        self.assertIn("[persistent-stage 1 [atom lynx_racing_key]]", traces)
        self.assertIn("[persistent-stage 2 [atom lynx_racing_key]]", traces)
        serial_updates = False
        for trace in shen_list_items(traces):
            events = shen_list_items(trace)
            stages = [i for i, event in enumerate(events) if event.startswith("[persistent-stage ")]
            commits = [i for i, event in enumerate(events) if event.startswith("[persistent-commit ")]
            if len(stages) == 2 and len(commits) == 2 and stages[0] < commits[0] < stages[1] < commits[1]:
                serial_updates = True
                break
        self.assertTrue(serial_updates,
                        "expected at least one concrete terminal path with a commit between writer stages")

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/persistent_term_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Runs=lists:usort([Module:racing_puts()||_<-lists:seq(1,10000)]), '
             'io:format("OTP=~s~none=~p~ntwo=~p~n",[erlang:system_info(otp_release),'
             'lists:member(one,Runs),lists:member(two,Runs)]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=60)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        lines = otp.stdout.strip().splitlines()
        self.assertTrue(lines[0].startswith("OTP="), otp.stdout)
        observed = {name for line in lines[1:]
                    for name, value in [line.split("=", 1)] if value == "true"}
        shen_values = {outcome[len("[atom "):-1] for outcome in
                       shen_list_items(shen["root_outcomes_shen"])
                       if outcome.startswith("[atom ") and outcome.endswith("]")}
        self.assertTrue(observed, otp.stdout)
        self.assertTrue(observed <= shen_values, (observed, shen_values, otp.stdout))

    def test_killed_staged_persistent_updater_still_commits(self):
        self.assertTrue(OTP, "set LYNX_OTP or put erl on PATH to run the OTP comparison")
        result = subprocess.run(
            ["python3", str(SCRIPT), str(PERSISTENT_TERM_FIXTURE), "--module",
             "Erlang.persistent_term_probe", "--function", "killed_while_staged",
             "--host", str(HOST), "--fuel", "40"],
            cwd=ROOT, text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        shen = json.loads(result.stdout)
        self.assertEqual(shen["status"], "explored")
        self.assertEqual((shen["deadlocks"], shen["cutoffs"], shen["blocked"]), (0, 0, 0))
        self.assertEqual(shen["root_outcomes_shen"],
                         "[[tuple [[atom missing] [atom missing]]] "
                         "[tuple [[atom missing] [atom published]]] "
                         "[tuple [[atom published] [atom published]]]]")
        traces = shen["scheduler_witnesses_shen"]
        self.assertIn("[persistent-stage 1 [atom lynx_killed_key]]", traces)
        self.assertIn("[monitor-down 1 0 [atom killed]]", traces)
        self.assertIn("[persistent-commit 1 [atom lynx_killed_key]", traces)
        self.assertTrue(shen["persistent_commit_after_root_exit"],
                        "a pending staged commit must continue after the root exits")

        otp = subprocess.run(
            [str(OTP), "+S", "2:2", "+A", "0", "-noshell", "-eval",
             'case compile:file("Shen/tests/fixtures/persistent_term_probe.erl", [binary]) '
             'of {ok,Module,Binary}->code:load_binary(Module,"fixture",Binary), '
             'Runs=lists:usort([Module:killed_while_staged()||_<-lists:seq(1,1000)]), '
             'io:format("OTP=~s~nmissing_missing=~p~nmissing_published=~p~npublished_published=~p~n",'
             '[erlang:system_info(otp_release),lists:member({missing,missing},Runs),'
             'lists:member({missing,published},Runs),lists:member({published,published},Runs)]); '
             'Other->io:format("~p~n",[Other]),halt(1) end,halt().'],
            cwd=ROOT, text=True, capture_output=True, timeout=90)
        self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
        lines = otp.stdout.strip().splitlines()
        self.assertTrue(lines[0].startswith("OTP="), otp.stdout)
        observed = {name for line in lines[1:]
                    for name, value in [line.split("=", 1)] if value == "true"}
        shen_values = {
            "missing_missing" if "[atom missing] [atom missing]" in outcome else None
            for outcome in shen_list_items(shen["root_outcomes_shen"])
        }
        shen_values |= {
            "missing_published" if "[atom missing] [atom published]" in outcome else None
            for outcome in shen_list_items(shen["root_outcomes_shen"])
        }
        shen_values |= {
            "published_published" if "[atom published] [atom published]" in outcome else None
            for outcome in shen_list_items(shen["root_outcomes_shen"])
        }
        shen_values.discard(None)
        self.assertTrue(observed, otp.stdout)
        self.assertTrue(observed <= shen_values, (observed, shen_values, otp.stdout))
