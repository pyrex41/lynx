# McCarthy 91 certificate

`examples/svbench/recursive/mccarthy91.exs` selects
`Shen/proofs/svbench_mccarthy91.sexp` under `LYNX_BACKEND=shen`. The probe
first runs the original example, then verifies that changing each law's
expected low-branch result from 91 to 92 is rejected.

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
bash ../lynx-shen-team sh -ec 'python3 Shen/evaluation/mccarthy_original_probe.py \
  --checker "$PWD/Shen/build/checker/lynx-shen-checker"'
bash ../lynx-shen-team env PYTHONPATH=Shen/tests \
  python3 -m unittest -v test_mccarthy_induction_probe test_negative_induction
```
