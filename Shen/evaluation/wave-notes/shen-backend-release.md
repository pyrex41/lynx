# Shen backend lane integration

This note records the cherry-picks onto `shen-backend`. It does not declare
the release complete. The full release ledger was not refreshed, and this
note does not report ledger counts.

## Cherry-picks

Each lane was already on its worktree and was applied with `git cherry-pick -x`
onto `6257cfac493e5e862b2379bef20dac7917d0b33c`, in this order:

| Lane | Source SHA | Integrated SHA |
| --- | --- | --- |
| ackermann04 | `dc36d18e9e3fa9eece3bec060f5a95e7a94f67d5` | `8899ee959280e35467faa46d7dc09aac9f4abc91` |
| deadlock | `a42482980ce3f193202bfe5f6f75934714efc3b6` | `7f3e959a944d733d3626a68a8b38f15f7bfcb4b3` |
| soundness | `c423cfbc30cfd5453518566d9717ee3d4b234875` | `5734da4e1f53452c01d5c65086ec3949e6e2b7eb` |

## Acceptance commands

These are the checks named by the integrated sources. They were not re-run
for this note.

- ackermann04: `Shen/evaluation/ackermann04.md` documents the host probe as
  `bash ../lynx-shen-team python3 Shen/evaluation/ackermann04_probe.py`.
  The same probe is the native check after the checker is built with the
  wrapper and `LYNX_SHEN_CHECKER` is set to the reported path.
  `Shen/evaluation/ackermann04_probe.py` exits unless the working directory
  is a pinned wrapper copy under `/tmp/teams-`.
- deadlock: `python3 Shen/scripts/deadlock_original_lower.py`. The script
  exits 0 only when the original `DeadlockTest.receives_reply/0` request
  lowers to the stuck infinite receive and the explorer reports deadlock of
  that configuration. It uses `LYNX_SHEN_HOST` (or
  `Shen/.tools/shen-jit/build/shen-jit`) and translates through
  `mix run Shen/scripts/deadlock_original_request.exs`.
- soundness: `LynxTest.ShenProductionSoundness` is part of the `LynxTest`
  library (`Lean/lakefile.toml`, glob `LynxTest.+`). Elaborating it runs
  `run_cmd LynxTest.ProofAudit.checkModule`. The suite command is
  `lake test` from `Lean/`.

## Release ledger

`Shen/evaluation/README.md` documents:

```sh
elixir Shen/evaluation/original_laws.exs > inventory.json
python3 Shen/evaluation/check_original_laws.py --otp 29 \
  --inventory inventory.json --reference reference-29 \
  --host host-29 --native native-29 > ledger-29.json
```

That ledger command is not reproducible from an isolated git archive.
`reference-29`, `host-29`, and `native-29` are retained evidence directories,
and the README does not give a closed command that creates them from the
archive. It was not run. The full release ledger was not refreshed.
