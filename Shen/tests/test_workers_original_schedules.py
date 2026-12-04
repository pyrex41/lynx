"""Schedule audit for the original translated workers example.

Unlike the finite message-step corpus, this checks the actual captured Core
request and retains concrete scheduler traces for each distinct root result.
The adapter is diagnostic only: it must never accept a proof verdict.
"""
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
FIXTURE = ROOT / "Shen/tests/fixtures/workers_original_request.json"
SCRIPT = ROOT / "Shen/scripts/concurrent_probe.py"
PINNED_HOST = ROOT / "Shen/.tools/shen-jit/build/shen-jit"
HOST = os.environ.get("LYNX_SHEN_HOST", str(PINNED_HOST))
ELIXIR = os.environ.get("ELIXIR") or shutil.which("elixir")
WORKERS_SOURCE = ROOT / "examples/concurrency/workers.exs"


class OriginalWorkersTranslationTests(unittest.TestCase):
    def test_translated_operations_compile_to_exact_worker_schedule_program(self):
        # Pin the actual captured Core -> diagnostic-machine link. In
        # particular, the function-table closures retain their captured parent
        # PID and the second worker sends exactly 2.
        from Shen.scripts.concurrent_probe import compile_law

        request = json.loads(FIXTURE.read_text())
        self.assertEqual(
            compile_law(request, "Elixir.WorkersProofsTest", "sum_workers_is_three"),
            [
                ["self", "probe_1"],
                ["spawn", "probe_2", [
                    ["send", "probe_3", ["variable", "probe_1"], ["literal", ["integer", 1]]],
                    ["return", ["variable", "probe_3"]],
                ]],
                ["spawn", "probe_4", [
                    ["send", "probe_5", ["variable", "probe_1"], ["literal", ["integer", 2]]],
                    ["return", ["variable", "probe_5"]],
                ]],
                ["receive", "probe_6", ["any"]],
                ["receive", "probe_7", ["any"]],
                ["builtin", "probe_8", "add", [
                    ["variable", "probe_6"], ["variable", "probe_7"],
                ]],
                ["builtin", "probe_9", "equal", [
                    ["variable", "probe_8"], ["literal", ["integer", 3]],
                ]],
                ["return", ["variable", "probe_9"]],
            ],
        )


@unittest.skipUnless(Path(HOST).is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT host")
class OriginalWorkersScheduleTests(unittest.TestCase):
    def test_changed_second_send_exposes_false_original_workers_law(self):
        # The source law still expects three. Changing the second worker's
        # message from 2 to 3 makes the actual sum four; the diagnostic should
        # report the false law outcome, not silently treat it as accepted.
        request = json.loads(FIXTURE.read_text())
        changed = copy.deepcopy(request)
        definition = next(
            item for file in changed["files"] for item in file["contents"]
            if item.get("kind") == "def" and item.get("name") == "-sum_workers/0-fun-1-"
        )
        definition["body"]["args"][1]["value"] = 3
        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "changed_workers_request.json"
            fixture.write_text(json.dumps(changed))
            result = subprocess.run(
                [
                    sys.executable, str(SCRIPT), str(fixture),
                    "--module", "Elixir.WorkersProofsTest",
                    "--law", "sum_workers_is_three",
                    "--host", HOST, "--fuel", "32",
                ],
                cwd=ROOT, text=True, capture_output=True, timeout=60,
            )

        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "explored")
        self.assertFalse(report["accepted"])
        self.assertGreater(report["terminal_runs"], 0)
        self.assertEqual((report["deadlocks"], report["cutoffs"], report["blocked"]), (0, 0, 0))
        self.assertEqual(report["root_values_shen"], "[[atom false]]")
        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "changed_workers_request.json"
            fixture.write_text(json.dumps(changed))
            result = subprocess.run(
                [
                    sys.executable, str(SCRIPT), str(fixture),
                    "--module", "Elixir.WorkersProofsTest", "--function", "sum_workers",
                    "--host", HOST, "--fuel", "32",
                ],
                cwd=ROOT, text=True, capture_output=True, timeout=60,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["root_values_shen"], "[[integer 4]]")
        self.assertEqual(
            report["root_receive_witnesses_shen"],
            "[[[integer 3] [integer 1]] [[integer 1] [integer 3]]]",
        )

    def test_all_terminal_values_have_representative_original_schedules(self):
        result = subprocess.run(
            [
                sys.executable, str(SCRIPT), str(FIXTURE),
                "--module", "Elixir.WorkersProofsTest",
                "--function", "sum_workers",
                "--host", HOST, "--fuel", "32",
            ],
            cwd=ROOT, text=True, capture_output=True, timeout=60,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "explored")
        self.assertFalse(report["accepted"])
        self.assertGreater(report["terminal_runs"], 0)
        self.assertEqual(
            (report["deadlocks"], report["cutoffs"], report["blocked"]),
            (0, 0, 0),
        )

        # The law returns true for either worker arrival order. Keep the exact
        # witnesses, rather than merely checking that the explorer found runs.
        self.assertEqual(report["root_values_shen"], "[[integer 3]]")
        self.assertEqual(report["root_outcomes_shen"], "[[integer 3]]")
        self.assertEqual(
            report["root_receive_witnesses_shen"],
            "[[[integer 2] [integer 1]] [[integer 1] [integer 2]]]",
        )
        traces = report["scheduler_witnesses_shen"]
        compact_traces = "".join(traces.split())
        # The audit's scheduler trace list is intentionally bounded; pin one
        # exact execution and separately assert both distinct receive orders.
        self.assertIn(
            "[send10[integer1]][handle01[integer1]]"
            "[receive0[integer1]][exit1[integer1]]"
            "[send20[integer2]][handle02[integer2]]"
            "[receive0[integer2]]",
            compact_traces,
        )

    @unittest.skipUnless(ELIXIR, "install Elixir to run the preserved helper on OTP")
    def test_otp_executes_the_exact_helper_ast_from_the_original_example(self):
        # Extract only `sum_workers/0` from the source AST. This avoids loading
        # the surrounding ExUnit/Lynx law module, which builds Lean by design.
        script = r'''
source = File.read!(System.argv() |> hd())
{:ok, ast} = Code.string_to_quoted(source)
forms = case ast do
  {:__block__, _, forms} -> forms
  form -> [form]
end
{:defmodule, _, [_module, [do: body]]} =
  Enum.find(forms, fn
    {:defmodule, _, [{:__aliases__, _, [:WorkersProofsTest]}, _]} -> true
    _ -> false
  end)
definitions = case body do
  {:__block__, _, forms} -> forms
  form -> [form]
end
definition = Enum.find(definitions, fn
  {:def, _, [{:sum_workers, _, args} | _]} when args in [nil, []] -> true
  _ -> false
end)
unless definition, do: raise "sum_workers/0 missing in original source"
Code.eval_quoted(
  quote do
    defmodule OriginalWorkersOtpHelper do
      unquote(definition)
    end
  end
)
unless OriginalWorkersOtpHelper.sum_workers() == 3,
  do: raise "original sum_workers/0 returned a non-3 result"
IO.puts("OTP original helper result: 3")
'''
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".exs", encoding="utf-8"
        ) as helper:
            helper.write(script)
            helper.flush()
            result = subprocess.run(
                [ELIXIR, helper.name, str(WORKERS_SOURCE)],
                cwd=ROOT, text=True, capture_output=True, timeout=30,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("OTP original helper result: 3", result.stdout)
