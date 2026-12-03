"""Exercise the dictionary certificate shape against live Erlang-to-leanJ JSON."""

from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]


def _live_translation():
    # Compile real Erlang with OTP's Core compiler, then pass its Core through
    # the production translator. Writing the source inside the command keeps
    # this working with the isolated host-tools wrapper.
    script = r'''
source = """
-module(dictionary_certificate_live).
-export([put_get/2, erase_get/1]).
put_get(Key, Value) -> put(Key, Value), get(Key) =:= Value.
erase_get(Key) -> erase(Key), get(Key) =:= undefined.
"""
path = "/tmp/dictionary_certificate_live.erl"
File.write!(path, source)
{:ok, module, core} = :compile.file(String.to_charlist(path), [:to_core, :binary])
translation =
  Lynx.Translation.new()
  |> Lynx.Translation.add({path, core})
  |> Lynx.Translation.translate(module, [{:put_get, 2}, {:erase_get, 1}])
IO.puts("DICTJSON:" <> JSON.encode!(%{"files" => Lynx.Translation.assemble(translation)}))
'''
    command = [shutil.which("mix") or "mix", "run", "-e", script]
    result = subprocess.run(
        command, cwd=ROOT, check=True, text=True, capture_output=True, timeout=60
    )
    line = next(
        line for line in reversed(result.stdout.splitlines())
        if line.startswith("DICTJSON:")
    )
    return json.loads(line[len("DICTJSON:"):])["files"]


def _definition(files, name):
    for file in files:
        for definition in file.get("contents", []):
            if definition.get("kind") == "def" and definition.get("name") == name:
                return definition
    raise AssertionError(f"missing translated definition {name}")


def _same_var(actual, expected):
    return (
        actual.get("kind") == expected.get("kind") == "var"
        and actual.get("name") == expected.get("name")
    )


def _remote_call(ast, name, args, purity):
    return (
        ast.get("kind") == "remote_call"
        and ast.get("module") == "Erlang.erlang"
        and ast.get("name") == name
        and ast.get("purity") == purity
        and len(ast.get("args", [])) == len(args)
        and all(_same_var(a, e) for a, e in zip(ast.get("args", []), args))
    )


def _matches(definition, operation, expected):
    params = definition.get("params", [])
    outer = definition.get("body", {})
    if definition.get("purity") != "sequential":
        return False
    if outer.get("kind") != "bind":
        return False
    if outer.get("vars") != [{"kind": "wildcard", "span": []}]:
        return False
    if len(params) != (2 if operation == "put" else 1):
        return False
    if not _remote_call(outer.get("computation", {}), operation, params, "sequential"):
        return False
    get_bind = outer.get("body", {})
    if get_bind.get("kind") != "bind":
        return False
    get_vars = get_bind.get("vars", [])
    if len(get_vars) != 1 or get_vars[0].get("kind") != "var":
        return False
    fresh = get_vars[0]
    if any(fresh.get("name") == param.get("name") for param in params):
        return False
    if not _remote_call(
        get_bind.get("computation", {}), "get", params[:1], "sequential"
    ):
        return False
    equality = get_bind.get("body", {})
    args = equality.get("args", [])
    if (
        equality.get("kind") != "remote_call"
        or equality.get("module") != "Erlang.erlang"
        or equality.get("name") != "=:="
        or equality.get("purity") != "pure"
        or len(args) != 2
        or not _same_var(args[0], fresh)
    ):
        return False
    if expected == "undefined":
        return args[1].get("kind") == "atom" and args[1].get("value") == expected
    return _same_var(args[1], expected)


class DictionaryCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not shutil.which("mix"):
            raise unittest.SkipTest("Elixir/Mix is unavailable")
        cls.files = _live_translation()

    def test_live_translated_helpers_match_exact_roundtrips(self):
        put_get = _definition(self.files, "put_get")
        erase_get = _definition(self.files, "erase_get")
        self.assertTrue(_matches(put_get, "put", put_get["params"][1]))
        self.assertTrue(_matches(erase_get, "erase", "undefined"))

    def test_rejects_different_key_for_get(self):
        definition = deepcopy(_definition(self.files, "put_get"))
        definition["body"]["body"]["computation"]["args"] = [definition["params"][1]]
        self.assertFalse(_matches(definition, "put", definition["params"][1]))

    def test_rejects_wrong_dictionary_bif(self):
        definition = deepcopy(_definition(self.files, "put_get"))
        definition["body"]["computation"]["name"] = "update"
        self.assertFalse(_matches(definition, "put", definition["params"][1]))

    def test_rejects_bare_get_wrong_comparison_and_bad_purity(self):
        definition = deepcopy(_definition(self.files, "put_get"))
        definition["body"]["body"] = definition["body"]["body"]["computation"]
        self.assertFalse(_matches(definition, "put", definition["params"][1]))

        definition = deepcopy(_definition(self.files, "erase_get"))
        definition["body"]["body"]["body"]["args"][1]["value"] = "false"
        self.assertFalse(_matches(definition, "erase", "undefined"))

        definition = deepcopy(_definition(self.files, "erase_get"))
        definition["body"]["body"]["body"]["purity"] = "sequential"
        self.assertFalse(_matches(definition, "erase", "undefined"))

    def test_rejects_extra_computation_and_non_fresh_binding(self):
        definition = deepcopy(_definition(self.files, "erase_get"))
        definition["body"]["vars"][0] = {"kind": "var", "name": 9}
        self.assertFalse(_matches(definition, "erase", "undefined"))
        definition = deepcopy(_definition(self.files, "erase_get"))
        definition["body"]["body"]["vars"][0] = definition["params"][0]
        self.assertFalse(_matches(definition, "erase", "undefined"))

        definition = deepcopy(_definition(self.files, "erase_get"))
        definition["body"]["body"]["body"] = {
            "kind": "bind",
            "computation": definition["body"]["body"]["body"],
            "vars": [{"kind": "wildcard", "span": []}],
            "body": definition["body"]["body"]["body"],
        }
        self.assertFalse(_matches(definition, "erase", "undefined"))


if __name__ == "__main__":
    unittest.main()
