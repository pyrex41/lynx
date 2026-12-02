"""Executable checks of the isolated experimental transition explorer.

These explore inert machine programs and do not assert Core translation parity.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
SOURCE = ROOT / "Shen/shen/concurrent.shen"
OTP_CASES = ROOT / "Shen/tests/fixtures/otp_concurrent_cases.json"
OTP = os.environ.get("LYNX_OTP") or shutil.which("erl")


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class ConcurrentExplorerTests(unittest.TestCase):
    def check(self, expression, expected):
        command = [str(HOST), "eval", "-q", "-l", str(SOURCE),
                   "-e", "(do (set *hush* false) (pr " + expression + "))"]
        result = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip().splitlines()[-1], expected)

    def test_scheduler_witnesses_keep_last_occurrence_order_across_collisions(self):
        outcomes = """[[terminal [] [[receive 0 [atom "a"]]]]
                       [terminal [] [[receive 0 [atom "b"]]]]
                       [cutoff [] [[receive 0 [atom "ignored"]]]]
                       [terminal [] [[receive 0 [atom "a"]]]]]"""
        witnesses = f"""(let Outcomes {outcomes}
                             Buckets (cc.empty-trace-buckets (vector 2) 2)
                             (cc.scheduler-witnesses-loop (reverse Outcomes) Buckets 1 []))"""
        self.check(witnesses, '[[[receive 0 [atom b]]] [[receive 0 [atom a]]]]')

    def test_closed_self_send_receive_and_cutoff(self):
        code = '''[[self "me"] [send "sent" [variable "me"] [literal [atom "hello"]]]
                   [receive "message" [any]] [return [variable "message"]]]'''
        self.check(f'(length (cc.explore (cc.start {code}) 20))', '1')
        self.check(f'(hd (hd (cc.explore (cc.start {code}) 20)))', 'terminal')
        self.check(f'(hd (hd (cc.explore (cc.start {code}) 2)))', 'cutoff')
        self.check('(hd (hd (cc.explore (cc.start [[receive "x" [any]] [return [variable "x"]]]) 10)))', 'deadlock')
        self.check('(hd (hd (cc.explore (cc.start [[receive "x" [bogus]] [return [variable "x"]]]) 10)))', 'blocked')

    def test_unmonitored_return_retains_queue_and_mailbox_in_replay_state(self):
        initial = '''[configuration 1
          [[process 0 [] [[return [literal [atom "value"]]]]
            [[signal 0 [atom "pending"]]] [[atom "received"]] running]]]'''
        returned = '''[transition [exit 0 [atom "value"]] [configuration 1
          [[process 0 [] [] [[signal 0 [atom "pending"]]]
            [[atom "received"]] [done [atom "value"]]]]]]'''
        self.check(f"(element? {returned} (cc.steps {initial}))", "true")

    def test_competing_senders_produce_both_schedules(self):
        code = '''[[self "root"]
          [spawn "a" [[send "sent" [variable "root"] [literal [atom "a"]]] [return [variable "sent"]]]]
          [spawn "b" [[send "sent" [variable "root"] [literal [atom "b"]]] [return [variable "sent"]]]]
          [receive "first" [any]] [return [variable "first"]]]'''
        probe = '''(let Outcomes (cc.explore (cc.start CODE) 20)
                      As (cc.test-has-root Outcomes [atom "a"])
                      Bs (cc.test-has-root Outcomes [atom "b"])
                      [As Bs (cc.test-complete? Outcomes)])'''.replace('CODE', code)
        helpers = '''
(define cc.test-has-root
  [] _ -> false
  [[terminal [[process 0 _ _ _ _ [done Value]] | _] _] | _] Value -> true
  [_ | More] Value -> (cc.test-has-root More Value))
(define cc.test-complete?
  [] -> true
  [[terminal _ _] | More] -> (cc.test-complete? More)
  _ -> false)
'''
        with tempfile.TemporaryDirectory() as directory:
            extra = Path(directory) / 'probe.shen'
            extra.write_text(helpers)
            command = [str(HOST), 'eval', '-q', '-l', str(SOURCE), '-l', str(extra),
                       '-e', '(do (set *hush* false) (pr ' + probe + '))']
            result = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(result.stdout.strip().splitlines()[-1], '[true true true]')

    def test_enumerates_own_and_signal_handling_steps(self):
        state = """[configuration 2 [
          [process 0 [] [[send "result" [literal [pid 1]] [literal [atom "second"]]]
                         [return [variable "result"]]] [] [] running]
          [process 1 [] [[receive "msg" [any]] [return [variable "msg"]]]
                     [[signal 0 [atom "first"]]] [] running]]]"""
        self.check(f'(length (cc.steps {state}))', '2')
        # A dead local target silently discards the send and returns its value.
        dead = '''[[send "value" [literal [pid 41]] [literal [atom "sent"]]]
                  [return [variable "value"]]]'''
        self.check(f'(hd (hd (cc.explore (cc.start {dead}) 5)))', 'terminal')

    def test_same_sender_messages_keep_fifo_order_in_all_schedules(self):
        code = """[[self "root"]
          [spawn "child" [[send "first" [variable "root"] [literal [atom "a"]]]
                          [send "second" [variable "root"] [literal [atom "b"]]]
                          [return [variable "second"]]]]
          [receive "one" [any]] [receive "two" [any]] [return [variable "two"]]]"""
        expression = f'(let Outcomes (cc.explore (cc.start {code}) 25) (and (not (= Outcomes [])) (cc.test-all Outcomes)))'
        helpers = """
(define cc.test-all
  [] -> true
  [[terminal [[process 0 _ _ _ _ [done [atom "b"]]] | _] _] | More] -> (cc.test-all More)
  _ -> false)
"""
        with tempfile.TemporaryDirectory() as directory:
            extra = Path(directory) / "probe.shen"
            extra.write_text(helpers)
            result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SOURCE), "-l", str(extra),
                                     "-e", "(do (set *hush* false) (pr " + expression + "))"],
                                    capture_output=True, text=True, cwd=ROOT, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(result.stdout.strip().splitlines()[-1], "true")

    def test_selective_receive_keeps_earlier_unmatched_messages(self):
        code = '''[[self "me"]
          [send "one" [variable "me"] [literal [atom "a"]]]
          [send "two" [variable "me"] [literal [atom "b"]]]
          [receive "selected" [equals [literal [atom "b"]]]]
          [receive "remaining" [any]] [return [variable "remaining"]]]'''
        # Every explored terminal run returns the earlier unmatched message.
        expression = f'''(let Outcomes (cc.explore (cc.start {code}) 30)
          (and (not (= Outcomes [])) (cc.test-all Outcomes)))'''
        helpers = '''
(define cc.test-all
  [] -> true
  [[terminal [[process 0 _ _ _ _ [done [atom "a"]]] | _] _] | More] -> (cc.test-all More)
  _ -> false)
'''
        with tempfile.TemporaryDirectory() as directory:
            extra = Path(directory) / 'probe.shen'
            extra.write_text(helpers)
            result = subprocess.run([str(HOST), 'eval', '-q', '-l', str(SOURCE), '-l', str(extra),
                                     '-e', '(do (set *hush* false) (pr ' + expression + '))'],
                                    capture_output=True, text=True, cwd=ROOT, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(result.stdout.strip().splitlines()[-1], 'true')


@unittest.skipUnless(HOST.is_file() and OTP is not None,
                     "set LYNX_SHEN_HOST and LYNX_OTP to the pinned executables")
class OTPConcurrentCasePackTests(unittest.TestCase):
    def test_replayable_otp_process_cases_are_in_the_cc_model(self):
        pack = json.loads(OTP_CASES.read_text())
        version = subprocess.run(
            [OTP, "+S", "1:1", "+A", "0", "-noshell", "-eval",
             'Path = filename:join([code:root_dir(), "releases", '
             'erlang:system_info(otp_release), "OTP_VERSION"]), '
             '{ok, Version} = file:read_file(Path), io:put_chars(Version), halt().'],
            capture_output=True, text=True, cwd=ROOT, timeout=30, check=True)
        self.assertIn(version.stdout.strip(), pack["otp_versions"])

        helper = """
(define cc.otp-results
  [] -> []
  [[terminal [[process 0 _ _ _ _ [done Value]] | _] _] | More] ->
    [Value | (cc.otp-results More)]
  _ -> (simple-error "nonterminal exploration result"))
(define cc.otp-subset?
  [] _ -> true
  [Value | More] Allowed ->
    (and (element? Value Allowed) (cc.otp-subset? More Allowed)))
(define cc.otp-results-match?
  Actual Allowed -> (and (cc.otp-subset? Actual Allowed) (cc.otp-subset? Allowed Actual)))
(define cc.otp-exits
  [] -> []
  [[terminal Processes _] | More] ->
    [(cc.otp-find-exit Processes) | (cc.otp-exits More)]
  _ -> (simple-error "nonterminal exit exploration result"))
(define cc.otp-find-exit
  [[process _ _ _ _ _ [exited Reason]] | _] -> Reason
  [_ | More] -> (cc.otp-find-exit More)
  [] -> missing)
(define cc.otp-child-outcomes
  [] -> []
  [[terminal Processes _] | More] ->
    [(cc.otp-child-outcome Processes) | (cc.otp-child-outcomes More)]
  _ -> (simple-error "nonterminal child exploration result"))
(define cc.otp-child-outcome
  [[process 0 _ _ _ _ [done [atom "true"]]] | More] -> (cc.otp-find-child-outcome More)
  [[process 0 _ _ _ _ [done _]] | _] -> [invalid-root-return]
  [[process 0 _ _ _ _ [exited _]] | _] -> [invalid-root-exit]
  [[process 0 _ _ _ _ _] | _] -> [invalid-root-status]
  [_ | More] -> (cc.otp-child-outcome More)
  [] -> missing)
(define cc.otp-find-child-outcome
  [[process _ _ _ _ _ [exited Reason]] | _] -> Reason
  [[process _ _ _ _ _ [done _]] | _] -> [atom "normal"]
  [_ | More] -> (cc.otp-find-child-outcome More)
  [] -> missing)
"""
        with tempfile.TemporaryDirectory(prefix="lynx-otp-concurrent-") as directory:
            extra = Path(directory) / "otp_cases.shen"
            extra.write_text(helper)
            for case in pack["cases"]:
                with self.subTest(case=case["name"]):
                    machine = case.get("state") or "(cc.start " + case["shen"] + ")"
                    if case.get("kind") == "self_exit":
                        allowed = f'[[atom "{case["model_exit"]}"]]'
                        expression = ("(cc.otp-results-match? (cc.otp-exits (cc.explore " +
                                      machine + " 50)) " + allowed + ")")
                    elif case.get("kind") in ("remote_exit", "remote_exit_race", "spawn_monitor"):
                        allowed = "[" + " ".join(
                            f'[atom "{name}"]' for name in case["model_outcomes"]) + "]"
                        expression = ("(cc.otp-results-match? (cc.otp-child-outcomes "
                                      "(cc.explore " + machine + " 50)) " + allowed + ")")
                    else:
                        allowed = "[" + " ".join(
                            f'[atom "{name}"]' for name in case["model_outcomes"]) + "]"
                        expression = ("(cc.otp-results-match? (cc.otp-results (cc.explore " +
                                      machine + " 50)) " + allowed + ")")
                    shen = subprocess.run(
                        [str(HOST), "eval", "-q", "-l", str(SOURCE), "-l", str(extra),
                         "-e", "(do (set *hush* false) (pr " + expression + "))"],
                        capture_output=True, text=True, cwd=ROOT, timeout=30)
                    self.assertEqual(shen.returncode, 0, shen.stdout + shen.stderr)
                    self.assertEqual(shen.stdout.strip().splitlines()[-1], "true",
                                     shen.stdout + shen.stderr)

                    otp = subprocess.run(
                        [str(OTP), "+S", "1:1", "+A", "0", "-noshell", "-eval",
                         "io:format(\"~p~n\", [" + case["otp"] + "]), halt()."],
                        capture_output=True, text=True, cwd=ROOT, timeout=30)
                    self.assertEqual(otp.returncode, 0, otp.stdout + otp.stderr)
                    observed = otp.stdout.strip().splitlines()[-1]
                    if case.get("kind") == "self_exit":
                        self.assertEqual(observed, case["otp_outcome"])
                    elif case.get("kind") == "remote_exit":
                        self.assertEqual(observed, case["otp_outcome"])
                    elif case.get("kind") == "remote_exit_race":
                        self.assertIn(observed, case["otp_outcomes"])
                    elif case.get("kind") == "spawn_monitor":
                        self.assertEqual(observed, case["otp_outcome"])
                    else:
                        self.assertIn(observed, case["model_outcomes"])
