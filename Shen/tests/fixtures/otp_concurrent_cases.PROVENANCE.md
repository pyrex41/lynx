# OTP process case pack

The replayable cases in `otp_concurrent_cases.json` were checked against
Erlang/OTP 27.3.4.1 (ERTS 15.2.7), from the pinned toolchain. The pack covers
per-sender FIFO delivery, selective receive preserving an earlier unmatched
message, and the two permitted first-message outcomes from competing senders.

Each case contains both a normal Erlang expression and the corresponding
closed `cc` instruction program. `test_concurrent.py` runs the OTP expression
and checks that its result belongs to the expected outcome set. Exhaustive
`cc.explore` scheduling must produce exactly that set of terminal root results. The competing-sender case accepts either atom because
OTP may schedule either sender first. The case pack is a finite executable
differential check, not a proof of Core-to-model refinement.

Run from the repository root with the pinned executables:

```sh
LYNX_SHEN_HOST=/path/to/shen-jit \
LYNX_OTP=/path/to/otp/bin/erl \
PYTHONPATH=Shen/tests python3 -m unittest -v test_concurrent.OTPConcurrentCasePackTests
```
