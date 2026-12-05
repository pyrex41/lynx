#!/usr/bin/env python3
"""Reject the original DeadlockTest.receives_reply/0 request at the checker.

Translates examples/errors/deadlock.exs and passes that request to sk.verify,
the production entry used by the Shen checker. Exit 0 only when that entry
rejects it as the initial stuck receive. A direct sd.deadlock-witness call is
not a verdict, and this is not a certificate of the false law.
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

sys.path.insert(0, str(ROOT / "scripts"))
from runner import MODULES, json_data  # noqa: E402


def translate(path: Path) -> dict:
    env = os.environ.copy()
    env["LYNX_BACKEND"] = "shen"
    env["MIX_ENV"] = "test"
    subprocess.run(
        ["mix", "run", str(ROOT / "scripts/deadlock_original_request.exs"), "--", str(path)],
        cwd=REPO, env=env, check=True, text=True,
    )
    return json.loads(path.read_text())


def rejection(request: dict) -> str:
    transport = json_data(request).replace("(", "[").replace(")", "]")
    expression = (
        "(do (set *hush* false) "
        "(trap-error (sk.verify (lj.decode-json "
        f"{transport}) []) (/. Error (error-to-string Error))))"
    )
    command = [str(HOST), "eval", "-q"]
    for name in MODULES:
        command.extend(["-l", str(ROOT / "shen" / name)])
    command.extend(["-e", expression])
    result = subprocess.run(command, cwd=REPO, text=True, capture_output=True, timeout=180)
    if result.returncode != 0:
        raise SystemExit(result.stderr.strip() or result.stdout.strip() or "checker failed")
    return result.stdout.strip().splitlines()[-1]


def main() -> int:
    if not HOST.is_file():
        raise SystemExit(f"Shen host not found: {HOST}")
    with tempfile.TemporaryDirectory(prefix="lynx-deadlock-") as directory:
        request = translate(Path(directory) / "request.json")
    verdict = rejection(request)
    receive = "[receive $receive [equals [literal [atom reply]]]]"
    required = (
        "deadlock: initial stuck receive ",
        receive,
        "[builtin $equal equal [[literal [atom ok]] [literal [atom ok]]]]",
        "[return [variable $equal]]",
        "[] [] running",
    )
    forbidden = (
        "required JSON field is absent",
        "unsupported operation",
        "unsupported Lynx",
        "[verified",
        "[send ",
    )
    if any(part not in verdict for part in required) or any(part in verdict for part in forbidden):
        print(verdict)
        raise SystemExit("production checker did not reject the initial stuck receive")
    print(verdict)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
