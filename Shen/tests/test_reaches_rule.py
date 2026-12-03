"""Kernel acceptance is bound to the actual closed reachability theorem."""
import copy
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
import runner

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
    def test_zero_timer_requires_fixed_relative_delay_and_matching_receive(self):
        program = request()
        captured = ROOT / "Shen/tests/fixtures/zero_timer_roundtrip.json"
        source = json.loads(captured.read_text())["files"][0]
        law_file = program["files"][1]
        law_file["module"] = source["module"] + ".laws"
        law_file["imports"] = [source["module"]]
        law = law_file["contents"][0]
        program["files"][0] = source
        proof = "(zero-timer-roundtrip)"
        self.assertTrue(self.check(program, [], proof=proof))
        self.assertFalse(self.check(program, []))
        law["ensures"] = law.pop("reaches")
        self.assertTrue(self.check(program, [], proof=proof))

        for mutation in ("positive delay", "different destination", "negative binder", "different payload",
                         "finite receive", "false result"):
            modified = copy.deepcopy(program)
            self_bind = modified["files"][0]["contents"][0]["body"]
            send = self_bind["body"]["computation"]
            receive = self_bind["body"]["body"]
            if mutation == "positive delay":
                send["args"][0]["value"] = 1
            elif mutation == "different destination":
                send["args"][1]["name"] = "Other"
            elif mutation == "negative binder":
                self_bind["vars"][0]["name"] = -1
                send["args"][1]["name"] = -1
            elif mutation == "different payload":
                send["args"][2]["value"] = "other"
            elif mutation == "finite receive":
                receive["timeout"] = {"kind": "integer", "span": [], "value": 0}
            else:
                receive["cases"][0]["body"]["values"][0]["value"] = "false"
            self.assertFalse(self.check(modified, [], proof=proof), mutation)

    def check(self, program, steps, key=None, proof=None):
        module = program["files"][0]["module"] + ".laws"
        key = key or [module, "roundtrip", 0]
        def certificate_value(value):
            if isinstance(value, str):
                return json.dumps(value)
            if isinstance(value, bool):
                return "jtrue" if value else "jfalse"
            if isinstance(value, int):
                return f'(ji "{value}")'
            if isinstance(value, list):
                return "(ja (" + " ".join(map(certificate_value, value)) + "))"
            return "(jo (" + " ".join(
                f"({json.dumps(field)} {certificate_value(item)})"
                for field, item in value.items()
            ) + "))"

        proof = proof or f"(single-root-replay {certificate_value(steps)})"
        with tempfile.TemporaryDirectory() as directory:
            certificates = Path(directory) / "proofs.sexp"
            certificates.write_text(runner.sexp_data([[*key, proof]]) + "\n")
            try:
                _, record = runner.verify(program, proofs=certificates)
            except runner.BackendError as error:
                if str(error) != "Unsupported Lynx protocol version":
                    raise
                return False
        return record["status"] == "verified"

    def test_closed_expects_requires_matching_receive_and_true_result(self):
        p, t = request(), trace()
        law = p["files"][1]["contents"][0]
        law["ensures"] = law.pop("reaches")
        self.assertTrue(self.check(p, t, proof="(single-root-all-runs)"))
        self.assertFalse(self.check(p, t))

        body = p["files"][0]["contents"][0]["body"]
        clause = body["body"]["body"]["cases"][0]
        clause["pattern"]["value"] = "other"
        self.assertFalse(self.check(p, t, proof="(single-root-all-runs)"))

        clause["pattern"]["value"] = "hello"
        clause["body"]["values"][0]["value"] = "false"
        self.assertFalse(self.check(p, t, proof="(single-root-all-runs)"))

    def test_literal_premise_and_vacuity_are_distinct(self):
        p, t = request(), trace()
        law = p["files"][1]["contents"][0]
        guard = {
            "kind": "def", "span": [], "name": "premise", "params": [], "purity": "pure",
            "body": {"kind": "return", "span": [], "values": [
                {"kind": "atom", "span": [], "value": "true"},
            ]},
        }
        p["files"][0]["contents"].append(guard)
        law["requires"] = {"name": "premise", "purity": "pure"}
        self.assertTrue(self.check(p, t))
        self.assertFalse(self.check(p, t, proof="(closed-root-vacuous)"))

        guard["body"]["values"][0]["value"] = "false"
        self.assertFalse(self.check(p, t))
        self.assertTrue(self.check(p, t, proof="(closed-root-vacuous)"))

        guard["body"]["values"][0] = {"kind": "var", "span": [], "name": 9}
        self.assertFalse(self.check(p, t, proof="(closed-root-vacuous)"))

    def test_valid_and_rejects_trace_mutations(self):
        p, t = request(), trace()
        self.assertTrue(self.check(p, t))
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
            self.assertFalse(self.check(p, bad))

    def test_rejects_wrong_binding_and_metadata(self):
        p, t = request(), trace()
        self.assertFalse(self.check(p, t, ["wrong", "roundtrip", 0]))
        for module in ("Erlang.erlang", "Erlang.program", "Erlang.foo.Erlang.erlang", "Fake.source"):
            bad = copy.deepcopy(p)
            bad["files"][0]["module"] = module
            bad["files"][1]["module"] = module + ".laws"
            bad["files"][1]["imports"] = [module]
            self.assertFalse(self.check(bad, t))
        for mutation in ("helper", "module", "imports", "params", "extra", "version",
                         "indentation", "proof_span", "law_span", "definition_span", "body"):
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
            elif mutation == "indentation":
                law["proof"]["indentation"] = -1
            elif mutation == "proof_span":
                law["proof"]["span"] = [0, 1]
            elif mutation == "law_span":
                del law["span"]
            elif mutation == "definition_span":
                del bad["files"][0]["contents"][0]["span"]
            else:
                bad["files"][0]["contents"][0]["body"]["computation"]["name"] = "spawn"
            self.assertFalse(self.check(bad, t))


if __name__ == "__main__":
    unittest.main()
