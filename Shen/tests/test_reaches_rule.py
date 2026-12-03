"""Kernel acceptance is bound to the actual closed reachability theorem."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
import runner
import single_root_replay as replay

HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
SOURCE = ROOT / "Shen/tests/fixtures/self_roundtrip.json"
TRACE = ROOT / "Shen/tests/fixtures/self_roundtrip_replay.json"


def request():
    result = json.loads(SOURCE.read_text())
    receive = result["files"][0]["contents"][0]["body"]["body"]["body"]
    receive["cases"][0]["body"]["values"][0]["value"] = "true"
    module = result["files"][0]["module"]
    result["files"].append({
        "file": "law.erl", "module": module + ".laws", "imports": [module],
        "contents": [{"kind": "theorem", "name": "roundtrip", "params": [],
                      "reaches": {"name": "run", "purity": "concurrent"},
                      "proof": {"source": "(normalize)", "indentation": 0, "span": []},
                      "span": []}],
    })
    return result


def trace():
    result = json.loads(TRACE.read_text())["trace"]
    result[-1]["event"][-1][-1] = "true"
    return result


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class ReachesRuleTests(unittest.TestCase):
    def check(self, program, steps, key=None):
        module = program["files"][0]["module"] + ".laws"
        key = key or [module, "roundtrip", 0]
        files = [name for name in runner.MODULES if name not in ("driver.shen", "codec.shen")]
        args = [item for name in files for item in ("-l", str(ROOT / "Shen/shen" / name))]
        args += replay.replay_load_args()
        args += ["-l", str(ROOT / "Shen/shen/reaches.shen")]
        p = replay.transport_data(program)
        t = replay.transport_data(steps)
        k = f'[{json.dumps(key[0])} {json.dumps(key[1])} {key[2]}]'
        expr = ("(do (set *hush* false) (pr (trap-error "
                f"(let Request (lj.decode-json {p}) Trace (lj.decode-json {t}) "
                f"Key {k} "
                "(sk.closed-reaches Request [[(hd Key) (hd (tl Key)) (hd (tl (tl Key))) "
                "[single-root-replay Trace]]])) (/. E [rejected]))))")
        result = subprocess.run([str(HOST), "eval", "-q", *args, "-e", expr],
                                cwd=ROOT, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().splitlines()[-1]

    def test_valid_and_rejects_trace_mutations(self):
        p, t = request(), trace()
        self.assertIn("[verified ", self.check(p, t))
        mutations = []
        for change in ("index", "event", "incomplete", "extra", "field", "false"):
            bad = copy.deepcopy(t)
            if change == "index":
                bad[0]["index"] = 1
            elif change == "event":
                bad[1]["event"][-1][-1] = "wrong"
            elif change == "incomplete":
                bad.pop()
            elif change == "extra":
                bad.append(copy.deepcopy(bad[-1]))
            elif change == "field":
                bad[0]["extra"] = True
            else:
                bad[-1]["event"][-1][-1] = "false"
            mutations.append(bad)
        for bad in mutations:
            self.assertEqual(self.check(p, bad), "[rejected]")

    def test_rejects_wrong_binding_and_metadata(self):
        p, t = request(), trace()
        self.assertEqual(self.check(p, t, ["wrong", "roundtrip", 0]), "[rejected]")
        for mutation in ("helper", "module", "imports", "params", "extra", "version", "body"):
            bad = copy.deepcopy(p)
            law = bad["files"][1]["contents"][0]
            if mutation == "helper":
                law["reaches"]["name"] = "other"
            elif mutation == "module":
                bad["files"][1]["module"] = "wrong.laws"
            elif mutation == "imports":
                bad["files"][0]["imports"].append("Other")
            elif mutation == "params":
                law["params"] = ["X"]
            elif mutation == "extra":
                law["requires"] = {}
            elif mutation == "version":
                bad["version"] = "2.0"
            else:
                bad["files"][0]["contents"][0]["body"]["computation"]["name"] = "spawn"
            self.assertEqual(self.check(bad, t), "[rejected]")


if __name__ == "__main__":
    unittest.main()
