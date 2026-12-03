#!/usr/bin/env python3
"""Replay an experimental single-root witness. It never accepts a certificate."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

import runner

ROOT = Path(__file__).resolve().parents[2]


REPLAY_SOURCES = (
    "codec.shen",
    *runner.REPLAY_SOURCES,
)


def replay_load_args():
    """Keep the replay tool and its executable audit on the same source order."""
    return [argument for name in REPLAY_SOURCES
            for argument in ("-l", str(ROOT / "Shen/shen" / name))]


def transport_data(value):
    """Embed the runner's tagged JSON as literal Shen list data."""
    return runner.json_data(value).replace("(", "[").replace(")", "]")


def run(request_path, certificate_path, host, fuel):
    if not 0 <= fuel <= 64:
        raise ValueError("fuel must be between 0 and 64")
    request = runner.read_json(request_path.read_text())
    certificate = runner.read_json(certificate_path.read_text())
    expression = ("(do (set *hush* false) (pr (cr.check "
                  f'(sd.decode (lj.decode-json {transport_data(request)}) "Erlang.lynx_self_roundtrip" "run") '
                  f'(lj.decode-json {transport_data(certificate)}) {fuel})))')
    command = [host, "eval", "-q", *replay_load_args(), "-e", expression]
    completed = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
    output = completed.stdout.strip().splitlines()[-1].strip()
    if output == "[witness]":
        return {"status": "witness", "accepted": False}
    if output.startswith("[rejected ") and output.endswith("]"):
        return {"status": "rejected", "reason": output[10:-1], "accepted": False}
    raise ValueError("unexpected Shen replay result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--host", default=os.environ.get("LYNX_SHEN_HOST"))
    parser.add_argument("--fuel", type=int, default=64)
    args = parser.parse_args()
    try:
        if not args.host:
            raise ValueError("a Shen/JIT host is required")
        print(json.dumps(run(args.request, args.certificate, args.host, args.fuel)))
    except subprocess.SubprocessError:
        print(json.dumps({"status": "rejected", "reason": "Shen replay failed", "accepted": False}))
        return 1
    except (OSError, ValueError, runner.BackendError) as error:
        print(json.dumps({"status": "rejected", "reason": str(error), "accepted": False}))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
