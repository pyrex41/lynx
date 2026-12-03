#!/usr/bin/env python3
"""Invoke the exact original array law in a scratch copy using Shen.

Run under the shared toolchain, e.g.
  bash ../lynx-shen-team python3 Shen/evaluation/array_original_probe.py
This is a negative progress probe, not a certificate for the law.
"""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
source = (root / "examples/otp/array.exs").read_text()
assert source.count("  use Lynx.Case\n") == 1
assert source.count("requires: can_set(index, first, array)") == 1
assert source.count("expects: update_contract(index, first, last, array)") == 1
assert source.count("law set_obeys_update_contract(index, first, last, array)") == 1
source = source.replace("  use Lynx.Case\n", "  use Lynx.Case, backend: :shen\n", 1)
# Lean-only elaborator options are rejected by the Shen backend.
source, suffixes = re.subn(r'^    termination_suffix .*?\n', '', source,
                           flags=re.MULTILINE)
assert suffixes == 6
source, count = re.subn(r'proof: ~LEAN""".*?"""', 'proof: "(normalize)"',
                        source, count=1, flags=re.DOTALL)
assert count == 1
with tempfile.TemporaryDirectory(prefix="array-original-") as tmp:
    path = Path(tmp) / "array.exs"
    path.write_text(source)
    result = subprocess.run(["mix", "run", str(path)], cwd=root, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout)
    if result.returncode == 0:
        raise SystemExit("unexpectedly proved the unrestricted original law")
    if "certificate does not prove the original Lynx theorem" not in result.stdout:
        raise SystemExit("probe failed before reaching the original theorem")
    print("Expected rejection: unrestricted prepared-array judgment is still missing.")
