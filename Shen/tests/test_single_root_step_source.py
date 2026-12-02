"""Exercise loaded step decoding on valid and forged portable transports."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class StepSourceTests(unittest.TestCase):
    def test_portable_and_forged_steps(self):
        valid = '[jo [["index" [ji "0"]] ["event" [ja ["self" [ji "0"]]]]]]'
        forged_pid = '[jo [["index" [ji "0"]] ["event" [ja ["self" [ji "1"]]]]]]'
        bad_name = '[jo [["index" [ji "1"]] ["event" [ja ["exit" [ji "0"] [ja ["atom" fake]]]]]]]'
        duplicate = '[jo [["index" [ji "0"]] ["index" [ji "1"]] ["event" [ja ["self" [ji "0"]]]]]]'
        extra = '[jo [["index" [ji "0"]] ["event" [ja ["self" [ji "0"]]]] ["extra" true]]]'
        expression = "(do (set *hush* false) (pr (ca.json [" + " ".join(
            f"(cr.step {node})" for node in (valid, forged_pid, bad_name, duplicate, extra)) + "])))"
        files = ("single_root_probe.shen", "field_helper_entries.shen", "field_helper_get-list.shen",
                 "field_helper_get.shen", "field_helper_keys-ok.shen", "field_helper_fields.shen", "step_decoder_event.shen", "step_decoder_index.shen",
                 "step_decoder_step.shen", "step_decoder_step-values.shen")
        command = [str(HOST), "eval", "-q"]
        for name in files:
            command += ["-l", str(ROOT / "Shen/shen" / name)]
        command += ["-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
        output = result.stdout.strip().splitlines()[-1]
        parsed, _ = json.JSONDecoder().raw_decode(output)
        self.assertEqual(parsed, [["found", 0, ["self", 0]], "invalid", "invalid", "invalid", "invalid"])
