import json
from pathlib import Path
import unittest


FIXTURE = Path(__file__).parent / "fixtures" / "self_kill_original_request.json"


class OriginalSelfKillRequestTest(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
