#!/usr/bin/env python3
"""Drive the unmodified Lynx Lean runner, keeping stdin open until 'done'."""

from __future__ import annotations

import json
import os
from pathlib import Path
import selectors
import subprocess
import time

SCRIPT_REPO = Path(__file__).resolve().parents[3]
PROJECT = Path(os.environ.get("LYNX_EVAL_REPO", SCRIPT_REPO)).resolve()
RUNNER = Path(os.environ.get(
    "LYNX_LEAN_RUNNER", PROJECT / "Lean/.lake/build/bin/Lynx-Runner")).resolve()


def environment():
    env = dict(os.environ)
    lean_toolchain = env.get("LEAN_TOOLCHAIN")
    if lean_toolchain:
        env["PATH"] = str(Path(lean_toolchain).expanduser().resolve() / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = str(PROJECT / "Lean/.lake/build/lib/lean")
    return env


class LeanRunner:
    def __init__(self):
        self.started_ns = time.perf_counter_ns()
        self.process = subprocess.Popen(
            [str(RUNNER)], cwd=PROJECT / "Lean", env=environment(),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ, "stdout")
        self.selector.register(self.process.stderr, selectors.EVENT_READ, "stderr")
        self.buffer = b""
        self.stderr = b""

    def request(self, data, timeout=90):
        assert self.process.stdin is not None
        started_ns = time.perf_counter_ns()
        payload = json.dumps({**data, "command": "verify", "version": "1.0"},
                             ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
        self.process.stdin.write(payload)
        self.process.stdin.flush()
        messages = []
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            while b"\n" in self.buffer:
                line, self.buffer = self.buffer.split(b"\n", 1)
                if not line.strip():
                    continue
                message = json.loads(line)
                messages.append(message)
                if message.get("status") in {"done", "failure"}:
                    ended_ns = time.perf_counter_ns()
                    return {"messages": messages,
                            "request_ms": (ended_ns - started_ns) / 1e6,
                            "process_to_response_ms": (ended_ns - self.started_ns) / 1e6}
            events = self.selector.select(min(0.25, max(0, deadline - time.monotonic())))
            for key, _ in events:
                chunk = os.read(key.fileobj.fileno(), 65536)
                if not chunk:
                    self.selector.unregister(key.fileobj)
                elif key.data == "stdout":
                    self.buffer += chunk
                else:
                    self.stderr += chunk
            if self.process.poll() is not None and not self.buffer:
                raise RuntimeError(f"Lean runner exited {self.process.returncode}: "
                                   + self.stderr.decode(errors="replace"))
        raise TimeoutError(f"Lean runner exceeded {timeout}s; stderr: "
                           + self.stderr.decode(errors="replace"))

    def close(self):
        if self.process.stdin is not None:
            self.process.stdin.close()
        try:
            self.process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait(timeout=5)
        self.selector.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


def accepted(result):
    updates = [row for row in result["messages"] if "module" in row]
    return bool(updates) and all(row["status"] == "ok" for row in updates)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("request", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with LeanRunner() as runner:
        result = runner.request(json.loads(args.request.read_text()))
    result["accepted"] = accepted(result)
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text)
