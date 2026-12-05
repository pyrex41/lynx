#!/usr/bin/env python3
"""Lower the original DeadlockTest.receives_reply/0 request and explore it.

Prints the lowered initial configuration and the explorer result. Exit 0 only
when that configuration is the stuck infinite receive and the explorer reports
deadlock. This is not a certificate of the false law.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
HOST = Path(os.environ.get(
    "LYNX_SHEN_HOST",
    os.environ.get("ERLANG_SHEN_HOST", ROOT / ".tools/shen-jit/build/shen-jit"),
))
LOADS = [
    "codec.shen",
    "concurrent.shen",
    "field_helper_entries.shen",
    "field_helper_get-list.shen",
    "field_helper_get.shen",
    "field_helper_keys-ok.shen",
    "field_helper_fields.shen",
    "single_root_probe.shen",
    "deadlock_lower.shen",
]


def json_data(value):
    sys.path.insert(0, str(ROOT / "scripts"))
    from runner import json_data as encode
    return encode(value)


def translate(path: Path) -> dict:
    env = os.environ.copy()
    env["LYNX_BACKEND"] = "shen"
    env["MIX_ENV"] = "test"
    subprocess.run(
        ["mix", "run", str(ROOT / "scripts/deadlock_original_request.exs"), "--", str(path)],
        cwd=REPO, env=env, check=True, text=True,
    )
    return json.loads(path.read_text())


def explore(request: dict) -> str:
    transport = json_data(request).replace("(", "[").replace(")", "]")
    expression = (
        "(do (set *hush* false) "
        f"(pr (sd.deadlock-witness (lj.decode-json {transport}))))"
    )
    command = [str(HOST), "eval", "-q"]
    for name in LOADS:
        command.extend(["-l", str(ROOT / "shen" / name)])
    command.extend(["-e", expression])
    result = subprocess.run(command, cwd=REPO, text=True, capture_output=True, timeout=60)
    if result.returncode != 0:
        raise SystemExit(result.stderr.strip() or "explorer failed")
    return result.stdout.strip().splitlines()[-1]


def main() -> int:
    if not HOST.is_file():
        raise SystemExit(f"Shen host not found: {HOST}")
    with tempfile.TemporaryDirectory(prefix="lynx-deadlock-") as directory:
        request = translate(Path(directory) / "request.json")
    witness = explore(request)
    prefix = "[lowered "
    boundary = "] [] [deadlock "
    if not witness.startswith(prefix) or boundary not in witness:
        print(witness)
        raise SystemExit("original request did not lower to an initial deadlock")
    # cc.steps is [] and cc.explore's only leaf is deadlock of that same
    # state with an empty trace: no enabled transition, no sender, empty queue
    # and mailbox, and the original infinite receive still waiting.
    start = len(prefix)
    split = witness.index(boundary)
    configuration = witness[start:split + 1]
    explored = witness[split + len(boundary):-1]
    if explored != configuration + " []]":
        print(witness)
        raise SystemExit("explorer deadlock is not the initial configuration")
    required = (
        "[receive $receive [equals [literal [atom reply]]]]",
        "[builtin $equal equal [[literal [atom ok]] [literal [atom ok]]]]",
        "[return [variable $equal]]",
        "[] [] running",
    )
    if any(part not in configuration for part in required) or "[send " in configuration:
        print(configuration)
        raise SystemExit("lowered configuration is not the stuck receive")
    print("lowered configuration: " + configuration)
    print("explorer: [deadlock " + explored)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
