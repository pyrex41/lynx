# McCarthy 91 certificate

`Shen/proofs/svbench_mccarthy91.sexp` checks both original law expressions
without changing `examples/svbench/recursive/mccarthy91.exs`. The scratch
driver `Shen/evaluation/mccarthy_original_probe.py` selects the Shen backend,
removes the Lean-only termination suffix, and installs that certificate. It
first requires both original laws to pass, then changes the low-branch result
from 91 to 92 and requires both mutations to be rejected.

The auxiliary proposition is the exact return `f91(n + 101) = 91` for
nonpositive integers `n`. Negative strong induction splits the step at
`p < -11`. In the far branch, the induction hypothesis checks the inner call
at `p + 11`, and a closed evaluator proof checks the outer call `f91(91)`.
In the near branch, the checked induction hypothesis at `p + 1` supplies the
outer return. The original low branch uses the witness `x - 101`; the high
branch evaluates directly. The nonpositive witness checker accepts signed
integer offsets only when the integer bound proves the result nonpositive.

With the pinned toolchain, run:

```sh
bash ../lynx-shen-team python3 Shen/evaluation/mccarthy_original_probe.py
bash ../lynx-shen-team Shen/bin/lynx-shen build-checker
bash ../lynx-shen-team python3 Shen/evaluation/mccarthy_original_probe.py \
  --checker /tmp/teams-shen-resume-mccarthy/Shen/build/checker/lynx-shen-checker
bash ../lynx-shen-team env PYTHONPATH=Shen/tests \
  python3 -m unittest -v test_mccarthy_induction_probe test_negative_induction
```

The native checker path above reflects this worktree's name; use the build
output path for a differently named worktree.
