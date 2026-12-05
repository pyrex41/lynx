"""Host-checker acceptance for the original sort contract."""

import copy
import json
import os
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
os.environ.pop("LYNX_SHEN_CHECKER", None)

from runner import BackendError, verify  # noqa: E402


def load(path):
    return json.loads(Path(path).read_text())


def theorem(request):
    found = []
    for file in request["files"]:
        for node in file["contents"]:
            if node.get("kind") == "theorem":
                source = node.get("proof", {}).get("source")
                found.append((file["module"], node["name"], len(node["params"]), source))
    if len(found) != 1:
        raise SystemExit(f"expected one theorem, found {found}")
    return found[0]


def split_def(request):
    def walk(node):
        if isinstance(node, dict):
            if (node.get("kind") == "def" and node.get("name") == "split_1"
                    and len(node.get("params") or []) == 5):
                return node
            for child in node.values():
                found = walk(child)
                if found is not None:
                    return found
        elif isinstance(node, list):
            for child in node:
                found = walk(child)
                if found is not None:
                    return found
        return None

    for file in request["files"]:
        if file.get("module") != "Erlang.lists":
            continue
        found = walk(file)
        if found is not None:
            return found
    raise SystemExit("Erlang.lists split_1/5 is missing")


def drop_split_element(request):
    """A split_1 clause that discards the element it had consed onto the run."""
    dropped = copy.deepcopy(request)
    found = {"ok": False}

    def walk(value):
        if found["ok"]:
            return
        if isinstance(value, dict):
            if value.get("kind") == "local_call" and value.get("name") == "split_1":
                args = value.get("args")
                if (isinstance(args, list) and len(args) >= 4
                        and isinstance(args[3], dict) and args[3].get("kind") == "cons"):
                    args[3] = args[3]["tail"]
                    found["ok"] = True
                    return
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    walk(split_def(dropped).get("body"))
    if not found["ok"]:
        raise SystemExit("could not build a split that drops an element")
    return dropped


def merge_def(request, name, arity):
    def walk(node):
        if isinstance(node, dict):
            if (node.get("kind") == "def" and node.get("name") == name
                    and len(node.get("params") or []) == arity):
                return node
            for child in node.values():
                found = walk(child)
                if found is not None:
                    return found
        elif isinstance(node, list):
            for child in node:
                found = walk(child)
                if found is not None:
                    return found
        return None

    for file in request["files"]:
        if file.get("module") != "Erlang.lists":
            continue
        found = walk(file)
        if found is not None:
            return found
    raise SystemExit(f"Erlang.lists {name}/{arity} is missing")


def self_recursive_merge(request):
    """A merge worker that recurses on the list it was given, not its tail.

    The body still denotes the same one-step merge as the model, so only the
    smaller-measure rule can reject it.
    """
    mutated = copy.deepcopy(request)
    definition = merge_def(mutated, "merge2_1", 4)
    params = copy.deepcopy(definition["params"])
    found = {"ok": False}

    def walk(value):
        if found["ok"]:
            return
        if isinstance(value, dict):
            if (value.get("kind") == "local_call"
                    and value.get("name") == "merge2_1"
                    and isinstance(value.get("args"), list)
                    and len(value["args"]) == len(params)):
                value["args"] = copy.deepcopy(params)
                found["ok"] = True
                return
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    walk(definition.get("body"))
    if not found["ok"]:
        raise SystemExit("could not build a self-recursive merge worker")
    return mutated


def run(request):
    module, name, arity, source = theorem(request)
    if source != "(returns (follow-split-merge))":
        raise SystemExit(f"unexpected proof source: {source!r}")
    if name != "sort_contract_holds" or arity != 2:
        raise SystemExit(f"unexpected theorem {name}/{arity}")
    with tempfile.TemporaryDirectory(prefix="sort-accept-") as directory:
        try:
            _reports, record = verify(request, out=Path(directory) / "out", timeout=240)
        except BackendError as error:
            raise SystemExit(f"checker failed: {error}") from error
    return module, name, arity, record


def rejected(record, module, name, arity):
    expected = (
        "certificate does not prove the original Lynx theorem: "
        f"{module}.{name}/{arity}"
    )
    verdict = record.get("verdict") or {}
    if record.get("status") != "rejected" or verdict.get("error") != expected:
        raise SystemExit(f"not rejected exactly: {record.get('status')} {verdict}")


def main():
    original = load("/tmp/sort-accept-orig.json")
    module, name, arity, record = run(original)
    if record.get("status") != "verified":
        raise SystemExit(f"original law was not verified: {record.get('verdict')}")
    mutated = load("/tmp/sort-accept-mut.json")
    mut_module, mut_name, mut_arity, mut = run(mutated)
    rejected(mut, mut_module, mut_name, mut_arity)
    if mut_name != name or mut_arity != arity:
        raise SystemExit("theorem identity changed")
    drop_module, drop_name, drop_arity, dropped = run(drop_split_element(original))
    rejected(dropped, drop_module, drop_name, drop_arity)
    if (drop_module, drop_name, drop_arity) != (module, name, arity):
        raise SystemExit("dropped-split certificate changed the theorem")
    loop_module, loop_name, loop_arity, looped = run(self_recursive_merge(original))
    rejected(looped, loop_module, loop_name, loop_arity)
    if (loop_module, loop_name, loop_arity) != (module, name, arity):
        raise SystemExit("self-recursive merge certificate changed the theorem")
    print("accepted")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
