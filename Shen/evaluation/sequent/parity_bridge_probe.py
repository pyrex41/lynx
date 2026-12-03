#!/usr/bin/env python3
"""Scratch-only real parity conjunction cut. Requires LYNX_SHEN_HOST."""
import os
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
HOST = Path(os.environ["LYNX_SHEN_HOST"]).resolve(strict=True)
SOURCE = ROOT / "Shen/shen/return_judgment.shen"
COMPILER = ROOT / "Shen/evaluation/sequent/compile_rules.py"
ORIGINAL = """  Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts Left LeftProof)
         (sj.derive-scoped Files Allowed Refinements Context Facts Right RightProof))"""
BRIDGED = """  Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts Left LeftProof)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts Right RightProof)
        (seq.check [[atom left-seal] [atom right-seal]]
          [and [atom left-seal] [atom right-seal]]
          [and-intro [assume] [assume]])))"""


def run(command, env, expected):
    print("+", " ".join(command), flush=True)
    result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    if (result.returncode == 0) != expected:
        raise RuntimeError(f"unexpected exit status {result.returncode}")
    return result.stdout


def main():
    lock = json.loads((ROOT / "Shen/toolchains.json").read_text())["shen_jit"]
    version = subprocess.check_output([str(HOST), "--version"], text=True).strip()
    if not version.startswith(lock["kernel"] + " ") or \
            f'"shen-jit" "{lock["version"]}"' not in version:
        raise RuntimeError(f"host does not match toolchains.json: {version}")
    print("host:", version, flush=True)
    source = SOURCE.read_text()
    if source.count(ORIGINAL) != 1:
        raise RuntimeError("unexpected sj conjunction clause; refusing to patch")
    generated = subprocess.check_output(["python3", str(COMPILER)], text=True)
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0",
               ERL_FLAGS="+S 2:2")
    with tempfile.TemporaryDirectory(prefix="parity-bridge-") as temp:
        temp = Path(temp)
        seq = temp / "generated.shen"
        seq.write_text(generated)
        bridge = temp / "return_judgment.shen"
        bridge.write_text(source.replace(ORIGINAL, BRIDGED))
        # The runner still uses its normal module list and exact source paths.
        # Only the host invocation is wrapped; no cache or production file is copied.
        wrapper = temp / "shen-host"
        wrapper.write_text("""#!/usr/bin/env python3
import os, sys
args = sys.argv[1:]
source = os.environ["PARITY_ORIGINAL"]
for i, arg in enumerate(args):
    if arg == source:
        args[i:i+1] = [os.environ["PARITY_BRIDGE"], "-l", os.environ["PARITY_SEQ"]]
        break
else:
    if args and args[0] == "eval":
        raise SystemExit("expected return judgment source path missing")
os.execv(os.environ["PARITY_HOST"], [os.environ["PARITY_HOST"], *args])
""")
        wrapper.chmod(0o755)
        env.update(LYNX_SHEN_HOST=str(wrapper), PARITY_HOST=str(HOST),
                   PARITY_ORIGINAL=str(SOURCE), PARITY_BRIDGE=str(bridge),
                   PARITY_SEQ=str(seq))
        positive = ["mix", "run", "examples/svbench/recursive/even_odd.exs"]
        mutation = ["mix", "test", "test/lynx/shen_even_odd_mutation_test.exs"]
        run(positive, env, True)
        run(mutation, env, True)
        # A broken generated checker must make the original fail: demonstrates
        # that the unchanged original certificate actually traversed the cut.
        broken = generated.replace("(seq.derives Context Goal Proof)", "false")
        if broken == generated:
            raise RuntimeError("generated checker shape changed")
        seq.write_text(broken)
        output = run(positive, env, False)
        if "certificate does not prove the original Lynx theorem" not in output:
            raise RuntimeError("disabled-cut control failed for another reason")
    print("parity bridge probe passed (host); scratch files removed", flush=True)


if __name__ == "__main__":
    main()
