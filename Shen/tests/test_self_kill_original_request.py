import hashlib
import json
from pathlib import Path
import unittest


FIXTURE = Path(__file__).parent / "fixtures" / "self_kill_original_request.json"


class OriginalSelfKillRequestTest(unittest.TestCase):
    def test_capture_is_the_snapshot_used_by_the_frozen_lean_audit(self):
        # This pins the file independently of Lean's include_str. It is a
        # regression check, not a proof of Core-to-Lean translation.
        self.assertEqual(
            hashlib.sha256(FIXTURE.read_bytes()).hexdigest(),
            "e5a87b3f088275127fa6cd4cfcb4455a635cf114c9c939981df0ee15f1019f5b",
        )

    def test_original_self_kill_laws_are_in_emitted_request(self):
        request = json.loads(FIXTURE.read_text())
        modules = {item["module"]: item for item in request["files"]}
        source = modules["Elixir.SelfKillProofsTest"]
        laws = modules["Elixir.SelfKillProofsTest.laws"]["contents"]

        self.assertEqual(source["file"], "examples/concurrency/self_kill.exs")
        self.assertTrue(
            {"self_kill", "self_signal"}
            <= {item["name"] for item in source["contents"] if item["kind"] == "def"}
        )
        self.assertTrue(
            {
                "self_kill_is_final",
                "self_signal_may_survive",
                "self_signal_may_exit",
            }
            <= {item["name"] for item in laws}
        )
        self.assertFalse(any("/tmp/" in item["file"] for item in request["files"]))
        self.assertTrue(
            all(
                item["proof"]["source"] == "(capture-only)"
                for item in laws
                if item["kind"] == "theorem"
            )
        )

    def test_transported_exit_node_matches_capture(self):
        # Mirrors exitCall in ShenSelfKillSyntax. This checks capture
        # provenance; the Lean transport theorem checks the modeled value.
        request = json.loads(FIXTURE.read_text())
        source = next(f for f in request["files"] if f["module"] == "Elixir.SelfKillProofsTest")
        child = next(d for d in source["contents"] if d.get("name") == "-self_kill/0-fun-0-")
        call = child["body"]["body"]["computation"]

        def without_spans(value):
            if isinstance(value, dict):
                return {k: without_spans(v) for k, v in value.items() if k != "span"}
            if isinstance(value, list):
                return [without_spans(v) for v in value]
            return value

        self.assertEqual(without_spans(call), {
            "args": [{"kind": "var", "name": 1}, {"kind": "atom", "value": "alma"}],
            "kind": "remote_call",
            "module": "Erlang.erlang",
            "name": "exit",
            "purity": "concurrent",
        })


if __name__ == "__main__":
    unittest.main()
