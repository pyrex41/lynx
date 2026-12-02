#!/usr/bin/env python3
"""Kernel-check exception-token source snapshots and reject guard mutations."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import json

from test_exception_token_source import CLAUSES, MUTATIONS, extract

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "Lean"
MODULE = LEAN / "LynxTest/ShenExceptionTokenSource.lean"
LAKE = os.environ.get("LAKE") or shutil.which("lake")
LEAN_BIN = shutil.which("lean")


def check(path: Path, succeeds: bool) -> str:
    result = subprocess.run(
        [LEAN_BIN, str(path)], cwd=LEAN, text=True,
        capture_output=True, timeout=90,
    )
    if (result.returncode == 0) != succeeds:
        raise RuntimeError(
            f"unexpected Lean result for {path}:\n{result.stdout}\n{result.stderr}"
        )
    return result.stdout + result.stderr


def main() -> None:
    if not LAKE:
        raise RuntimeError("lake must be available on PATH or set through LAKE")
    global LEAN_BIN
    if not LEAN_BIN:
        result = subprocess.run([LAKE, "env", "which", "lean"], cwd=LEAN,
                                text=True, capture_output=True, timeout=60)
        if result.returncode != 0:
            raise RuntimeError(f"could not locate Lean through lake: {result.stderr}")
        LEAN_BIN = result.stdout.strip()
    for name, (source_file, _definition, _branch, snapshot_file) in CLAUSES.items():
        source = (ROOT / "Shen/shen" / source_file).read_text()
        snapshot = (ROOT / "Shen/shen" / snapshot_file).read_text().rstrip("\n")
        if extract(source, name) != snapshot:
            raise RuntimeError(f"live Shen clause differs from snapshot: {name}")

    check(MODULE, True)
    with tempfile.TemporaryDirectory(prefix="lynx-exception-token-kernel-") as temporary:
        overlay = Path(temporary)
        module_dir = overlay / "Lean/LynxTest"
        module_dir.mkdir(parents=True)
        shen = overlay / "Shen/shen"
        shen.mkdir(parents=True)
        for _name, (_source_file, _definition, _branch, snapshot_file) in CLAUSES.items():
            shutil.copyfile(ROOT / "Shen/shen" / snapshot_file, shen / snapshot_file)
        for name, (_source_file, _definition, _branch, snapshot_file) in CLAUSES.items():
            if name not in MUTATIONS:
                continue
            snapshot_path = shen / snapshot_file
            snapshot = snapshot_path.read_text()
            before, after = MUTATIONS[name]
            if before not in snapshot:
                raise RuntimeError(f"mutation anchor missing in {name}")
            changed = snapshot.replace(before, after, 1)
            snapshot_path.write_text(changed)
            expected = json.dumps(snapshot, ensure_ascii=False)
            source_text = (
                "import Init\nset_option maxRecDepth 10000\n"
                f'private def actual : String := include_str "../../Shen/shen/{snapshot_file}"\n'
                f"private def expected : String := {expected}\n"
                "theorem exact_snapshot : actual = expected := by decide +kernel\n"
            )
            mutation_module = module_dir / "Mutation.lean"
            mutation_module.write_text(source_text)
            error = check(mutation_module, False)
            if "Tactic `decide` proved that the proposition" not in error and \
                    "kernel) application type mismatch" not in error:
                raise RuntimeError(f"mutation failed outside the kernel source check ({name}): {error}")
            snapshot_path.write_text(snapshot)
    print(f"kernel checked {len(CLAUSES)} source snapshots and rejected {len(MUTATIONS)} clause mutations")


if __name__ == "__main__":
    main()
