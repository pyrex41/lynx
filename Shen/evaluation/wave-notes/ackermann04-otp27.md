# Ackermann04 on OTP 27

Evidence only. The integrated certificate `Shen/proofs/svbench_ackermann04.sexp`
and the rules were not edited. The existing probe
`Shen/evaluation/ackermann04_probe.py` was replayed in container
`lynx-shen-otp29` from disposable copy `/tmp/teams-ackermann27-wave3` (base
`0fd1d7d8ad01b3df11e8f35ebd58772cf144eac7`). `PATH` used
`/tmp/lynx-resume-tools27/.tools/elixir/bin` and
`/tmp/lynx-resume-tools27/.tools/otp-packages/usr/bin`. `LYNX_SHEN_HOST` was
`/tmp/lynx-resume-tools27/.tools/shen-jit/build/shen-jit` and
`LYNX_SHEN_YGGDRASIL` was `/tmp/lynx-resume-tools27/.tools/yggdrasil`.
`ERL_FLAGS` was `"+S 2:2"`. Elixir reported OTP 27 and Elixir 1.18.4. The
container's default `/usr/local` OTP is 29 and was not on `PATH`.

```
Erlang/OTP 27 [erts-15.2.7] [source] [64-bit] [smp:2:2] [ds:2:2:10] [async-threads:1] [jit]

Elixir 1.18.4 (compiled with Erlang/OTP 27)
```

Host (`LYNX_SHEN_CHECKER` unset):

```
HOST PROBE otp=27
OTP 27: false base case violates ackermann04
original: accepted
false base case: rejected
nondecreasing induction index: rejected
```

Native checker built with `python3 Shen/scripts/runner.py build-checker`:

```
Shaking the Shen backend with Yggdrasil...
Built /tmp/teams-ackermann27-wave3/Shen/build/checker/lynx-shen-checker: 2,998,040 bytes; 178 retained kernel definitions
```

Native (`LYNX_SHEN_CHECKER` set to that binary):

```
NATIVE PROBE checker=/tmp/teams-ackermann27-wave3/Shen/build/checker/lynx-shen-checker
OTP 27: false base case violates ackermann04
original: accepted
false base case: rejected
nondecreasing induction index: rejected
NATIVE_PROBE_EXIT:0
```

Both runs exit 0. The original law is accepted. The false base-case mutation
(`n + 1` to `n - 1`) and the nondecreasing induction-index mutation are
rejected. OTP 27 itself shows `AckMutant.ackermann(2, 0) >= 3` is false.
`Shen/evaluation/ackermann04_otp27.sh` repeats this replay and exits 0 only
when host and native both accept the original and reject both mutations.
