"""Exercise loaded field helpers on ordering, duplicate and extra keys."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class FieldSourceTests(unittest.TestCase):
    def test_order_duplicate_extra_and_first_match(self):
        normal = '[jo [["index" one] ["event" two]]]'
        reverse = '[jo [["event" two] ["index" one]]]'
        duplicate = '[jo [["index" one] ["index" two]]]'
        extra = '[jo [["index" one] ["event" two] ["extra" three]]]'
        expression = ('(do (set *hush* false) (pr (ca.json ['
                      f'(sd.fields? {normal} ["index" "event"]) '
                      f'(sd.fields? {reverse} ["index" "event"]) '
                      f'(sd.fields? {duplicate} ["index" "event"]) '
                      f'(sd.fields? {extra} ["index" "event"]) '
                      f'(sd.get {duplicate} "index") (sd.get {normal} "missing")' + '])))')
        files = ("field_helper_entries.shen", "field_helper_get-list.shen", "field_helper_get.shen",
                 "field_helper_keys-ok.shen", "field_helper_fields.shen")
        command = [str(HOST), "eval", "-q"]
        for name in files:
            command += ["-l", str(ROOT / "Shen/shen" / name)]
        command += ["-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
        output = result.stdout.strip().splitlines()[-1]
        parsed, _ = json.JSONDecoder().raw_decode(output)
        self.assertEqual(parsed, [True, True, False, False, "one", "missing"])
