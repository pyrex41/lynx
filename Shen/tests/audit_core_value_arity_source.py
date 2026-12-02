#!/usr/bin/env python3
"""Kernel-check the frozen source correspondence and reject clause mutations."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

from test_core_value_arity_source import CLAUSES, MUTATIONS, extract


ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "Lean"
MODULE = LEAN / "LynxTest/ShenCoreValueAritySource.lean"
LAKE = os.environ.get("LAKE") or shutil.which("lake")


def check(path: Path, succeeds: bool) -> str:
    result = subprocess.run(
        [LAKE, "env", "lean", str(path)], cwd=LEAN, text=True,
        capture_output=True, timeout=60,
    )
    if (result.returncode == 0) != succeeds:
        raise RuntimeError(
            f"unexpected Lean result for {path}:\n{result.stdout}\n{result.stderr}"
        )
    return result.stdout + result.stderr


def main() -> None:
    if not LAKE:
        raise RuntimeError("lake must be available on PATH or set through LAKE")
    # Make sure the immutable snapshots still match the actual runtime files.
    for name, (source_file, snapshot_file) in CLAUSES.items():
        source = (ROOT / "Shen/shen" / source_file).read_text()
        snapshot = (ROOT / "Shen/shen" / snapshot_file).read_text().rstrip("\n")
        if extract(source, name) != snapshot:
            raise RuntimeError(f"live Shen definition differs from snapshot: {name}")

    check(MODULE, True)
    with tempfile.TemporaryDirectory(prefix="lynx-core-arity-kernel-") as temporary:
        overlay = Path(temporary)
        module = overlay / "Lean/LynxTest/ShenCoreValueAritySource.lean"
        module.parent.mkdir(parents=True)
        shutil.copyfile(MODULE, module)
        shen = overlay / "Shen/shen"
        shen.mkdir(parents=True)
        for _name, (_source_file, snapshot_file) in CLAUSES.items():
            shutil.copyfile(ROOT / "Shen/shen" / snapshot_file, shen / snapshot_file)
        for name, (_source_file, snapshot_file) in CLAUSES.items():
            snapshot_path = shen / snapshot_file
            snapshot = snapshot_path.read_text()
            before, after = MUTATIONS[name]
            if before not in snapshot:
                raise RuntimeError(f"mutation anchor missing in {name}")
            snapshot_path.write_text(snapshot.replace(before, after, 1))
            error = check(module, False)
            if "kernel) application type mismatch" not in error:
                raise RuntimeError(f"mutation failed outside the kernel source check: {error}")
            snapshot_path.write_text(snapshot)
    print(f"kernel checked source snapshots and rejected {len(MUTATIONS)} clause mutations")


if __name__ == "__main__":
    main()
