#!/usr/bin/env python3
"""Scratch-only bridge for original parity; requires LYNX_SHEN_HOST."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
HOST = Path(os.environ["LYNX_SHEN_HOST"]).resolve(strict=True)
SOURCE = ROOT / "Shen/shen/return_judgment.shen"
COMPILER = ROOT / "Shen/evaluation/sequent/compile_rules.py"
HELPER = ROOT / "Shen/evaluation/sequent/parity_bridge_scratch.shen"
CASES = ROOT / "Shen/evaluation/sequent/parity_bridge_cases.shen"

CLAUSES = [
    ("""  Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts Left LeftProof)
         (sj.derive-scoped Files Allowed Refinements Context Facts Right RightProof))""",
     """  Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof] ->
    (sb.check Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof])"""),
    ("""  Files Allowed Refinements Context Facts [implies Antecedent Consequent] [intro Proof] ->
    (sj.derive-scoped Files Allowed Refinements [Antecedent | Context] Facts Consequent Proof)""",
     """  Files Allowed Refinements Context Facts [implies Antecedent Consequent] [intro Proof] ->
    (sb.check Files Allowed Refinements Context Facts [implies Antecedent Consequent] [intro Proof])"""),
    ("""  _ _ _ Context _ Goal [hypothesis] -> (element? Goal Context)""",
     """  Files Allowed Refinements Context Facts Goal [hypothesis] ->
    (sb.check Files Allowed Refinements Context Facts Goal [hypothesis])"""),
]


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise RuntimeError(f"expected exactly one occurrence: {old}")
    return text.replace(old, new)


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
    for old, new in CLAUSES:
        source = replace_once(source, old, new)
    generated = subprocess.check_output(["python3", str(COMPILER)], text=True)
    # Extend only the scratch copy of the generated rules with an explicit,
    # first-order checked leaf. All generated logical clauses remain intact.
    generated = replace_once(generated, "  N -> (integer? N))",
                             "  [opaque _] -> true\n  _ -> false)")
    generated = generated.replace("seqgen.derives ", "seqgen.derives Files Allowed Refinements Facts ")
    head, tail = generated.split("(define seqgen.check", 1)
    generated = head.replace("\n  Context ", "\n  Files Allowed Refinements Facts Context ") + "(define seqgen.check" + tail
    generated = replace_once(generated, "  _ _ _ -> false)",
                             "  _ _ _ _ _ _ _ -> false)")
    generated = replace_once(generated, "(define seqgen.derives\n",
        """(define seqgen.derives
  Files Allowed Refinements Facts Context Goal [sealed RawContext RawGoal Proof] ->
    (and (= Context (sb.context RawContext))
      (and (= Goal (sb.formula RawGoal))
        (sj.derive-scoped Files Allowed Refinements RawContext Facts RawGoal Proof)))
""")
    generated = replace_once(generated, "  Context Goal Proof ->\n    (and (seqgen.context Context)",
        "  Files Allowed Refinements Facts Context Goal Proof ->\n    (and (seqgen.context Context)")
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0", ERL_FLAGS="+S 2:2")
    with tempfile.TemporaryDirectory(prefix="parity-bridge-") as name:
        temp = Path(name)
        seq = temp / "generated.shen"
        seq.write_text(generated + "\n" + HELPER.read_text())
        run([str(HOST), "eval", "-l", str(seq), "-l", str(CASES)], os.environ, True)
        bridge = temp / "return_judgment.shen"
        bridge.write_text(source)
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
        broken = replace_once(generated,
            "(seqgen.derives Files Allowed Refinements Facts Context Goal Proof))))",
            "false)))")
        seq.write_text(broken + "\n" + HELPER.read_text())
        output = run(positive, env, False)
        if "certificate does not prove the original Lynx theorem" not in output:
            raise RuntimeError("disabled-checker control failed for another reason")
    print("parity bridge probe passed (host); scratch files removed", flush=True)


if __name__ == "__main__":
    main()
