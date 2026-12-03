#!/usr/bin/env python3
"""Scratch-only bridge for original parity; requires LYNX_SHEN_HOST."""
import json
import argparse
import os
from pathlib import Path
import runpy
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
HOST = Path(os.environ.get("LYNX_SHEN_HOST",
            ROOT / "Shen/.tools/shen-jit/build/shen-jit")).resolve()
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


def run(command, env, expected, cwd=ROOT):
    print("+", " ".join(command), flush=True)
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    if (result.returncode == 0) != expected:
        raise RuntimeError(f"unexpected exit status {result.returncode}")
    return result.stdout


def export_native(destination, source, generated):
    # Explicit tracked inputs only: no .tools, _build, native binaries or caches.
    files = [
        "mix.exs", "mix.lock", "lean-toolchain", "Lean/modules.json",
        "lib/lynx.ex", "lib/lynx/application.ex", "lib/lynx/bytecode.ex",
        "lib/lynx/case.ex", "lib/lynx/client.ex", "lib/lynx/commands.ex",
        "lib/lynx/lean.ex", "lib/lynx/shen.ex", "lib/lynx/translation.ex",
        "lib/lynx/var.ex", "src/lynx_core_to_leanj.erl",
        "test/support/fixtures.ex", "test/support/protocols.ex",
        "test/support/servers.ex", "test/support/sum_append_fixture.ex",
        "test/test_helper.exs", "test/lynx/shen_even_odd_mutation_test.exs",
        "examples/svbench/recursive/even_odd.exs",
        "Shen/proofs/svbench_even_odd.sexp", "Shen/toolchains.json",
        "Shen/scripts/runner.py",
    ]
    modules = runpy.run_path(str(ROOT / "Shen/scripts/runner.py"))["MODULES"]
    files += ["Shen/shen/" + module for module in modules]
    for name in files:
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    (destination / "Shen/shen/return_judgment.shen").write_text(
        source + "\n" + generated + "\n" + HELPER.read_text())


def benchmark(commands, configurations, rounds, cwd=ROOT):
    samples = {label: {name: [] for name, _ in commands} for label, _, _ in configurations}
    for round_number in range(rounds + 1):
        # Warm up both variants, then reverse their order on alternating rounds.
        order = configurations if round_number % 2 == 0 else configurations[::-1]
        for label, env, prepare in order:
            prepare()
            for name, command in commands:
                started = time.perf_counter_ns()
                result = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                                        text=True, timeout=120)
                elapsed = (time.perf_counter_ns() - started) / 1e6
                if result.returncode != 0:
                    raise RuntimeError(f"{label}: {name} failed:\n{result.stdout}{result.stderr}")
                if round_number:
                    samples[label][name].append(round(elapsed, 1))
    print(json.dumps({
        "rounds": rounds,
        "boundary": "fresh Mix process including frontend translation and verification",
        "results": {
            label: {
                name: {"median_ms": statistics.median(values), "samples_ms": values}
                for name, values in workloads.items()
            } for label, workloads in samples.items()
        },
    }, indent=2), flush=True)


def native_probe(temp, source, generated, broken, env, rounds):
    export = temp / "export"
    export_native(export, source, generated)
    env = dict(env, LYNX_SHEN_HOST=str(HOST),
               LYNX_SHEN_YGGDRASIL=str((ROOT / "Shen/.tools/yggdrasil").resolve()))
    env.pop("LYNX_SHEN_CHECKER", None)
    runner = export / "Shen/scripts/runner.py"
    positive = ["mix", "run", "examples/svbench/recursive/even_odd.exs"]
    mutation = ["mix", "test", "test/lynx/shen_even_odd_mutation_test.exs"]

    def build(directory):
        run(["python3", str(runner), "build-checker", "--out", str(directory)],
            env, True, cwd=export)
        manifest = (directory / "slice/yggdrasil.manifest.txt").read_text().splitlines()
        if "needs-eval=false" not in manifest or "cannot-reach=eval" not in manifest:
            raise RuntimeError("native manifest permits eval")
        print("native manifest: needs-eval=false; cannot-reach=eval", flush=True)
        return str(directory / "lynx-shen-checker")

    checker = build(temp / "native")
    test_env = dict(env, LYNX_SHEN_CHECKER=checker)
    run(positive, test_env, True, cwd=export)
    run(mutation, test_env, True, cwd=export)
    exported_source = export / "Shen/shen/return_judgment.shen"
    bridge_source = exported_source.read_text()
    baseline_source = SOURCE.read_text()
    if rounds:
        exported_source.write_text(baseline_source)
        baseline = build(temp / "native-baseline")
        benchmark(
            [("original", positive), ("original_and_false_mutation", mutation)],
            [
                ("baseline-native", dict(env, LYNX_SHEN_CHECKER=baseline),
                 lambda: exported_source.write_text(baseline_source)),
                ("bridge-native", test_env, lambda: exported_source.write_text(bridge_source)),
            ],
            rounds,
            cwd=export,
        )
    # Build a second image from a separately hashed scratch source, so the
    # native positive control cannot accidentally reuse the first binary.
    exported_source.write_text(
        source + "\n" + broken + "\n" + HELPER.read_text())
    disabled = build(temp / "native-disabled")
    output = run(positive, dict(env, LYNX_SHEN_CHECKER=disabled), False, cwd=export)
    if "certificate does not prove the original Lynx theorem" not in output:
        raise RuntimeError("native disabled control failed for another reason")
    print("parity bridge native probe passed; scratch export removed", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", action="store_true",
                        help="build and exercise isolated native checker images")
    parser.add_argument("--benchmark-rounds", type=int, default=0,
                        help="compare production and bridge wall time after one warmup round")
    args = parser.parse_args()
    if args.benchmark_rounds < 0:
        parser.error("--benchmark-rounds must be nonnegative")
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
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0", ERL_FLAGS="+S 2:2",
               MIX_ENV="test")
    for name in ("LYNX_DEBUG", "LYNX_EXPORT", "LYNX_SHEN_CHECKER",
                 "LYNX_SHEN_EVEN_ODD_CERTIFICATE"):
        env.pop(name, None)
    with tempfile.TemporaryDirectory(prefix="parity-bridge-") as name:
        temp = Path(name)
        seq = temp / "generated.shen"
        seq.write_text(generated + "\n" + HELPER.read_text())
        run([str(HOST), "eval", "-l", str(seq), "-l", str(CASES)], os.environ, True)
        broken = replace_once(generated,
            "(seqgen.derives Files Allowed Refinements Facts Context Goal Proof))))",
            "false)))")
        if args.native:
            native_probe(temp, source, generated, broken, env, args.benchmark_rounds)
            return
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
        bridge_env = dict(env, LYNX_SHEN_HOST=str(wrapper), PARITY_HOST=str(HOST),
                          PARITY_ORIGINAL=str(SOURCE), PARITY_BRIDGE=str(bridge),
                          PARITY_SEQ=str(seq))
        positive = ["mix", "run", "examples/svbench/recursive/even_odd.exs"]
        mutation = ["mix", "test", "test/lynx/shen_even_odd_mutation_test.exs"]
        run(positive, bridge_env, True)
        run(mutation, bridge_env, True)
        if args.benchmark_rounds:
            benchmark(
                [("original", positive), ("original_and_false_mutation", mutation)],
                [
                    ("baseline-host", env, lambda: None),
                    ("bridge-host", bridge_env, lambda: None),
                ],
                args.benchmark_rounds,
            )
        seq.write_text(broken + "\n" + HELPER.read_text())
        output = run(positive, bridge_env, False)
        if "certificate does not prove the original Lynx theorem" not in output:
            raise RuntimeError("disabled-checker control failed for another reason")
    print("parity bridge probe passed (host); scratch files removed", flush=True)


if __name__ == "__main__":
    main()
