# Finite Shen/Lean message-step audit

This executable audit compares the exact ordered transition lists and finished
flags from `cc.steps` and `cc.finished?` with the Lean definitions `choices`
and `finished` in `Lynx.Shen.ConcurrentMachine`. It starts from the 11 closed,
fixed configurations in `audit_concurrent_oracle.py` and follows every Shen
transition until no new configuration is found. The corpus includes self-send,
selective receive, two racing senders, a dead target, unbound and non-PID
errors, and a process that can both receive a handled message and handle a
queued signal. The race starts with three already-existing processes; spawn is
outside the formal subset.

The supported term subset is atoms and local PIDs. The supported instructions
are `self`, `send`, infinite `receive`, and `return`. Spawn, builtin arithmetic,
Core lowering, exception handling, timeouts, and the broader Erlang term
universe are outside this audit. The small Shen JSON encoder is test-only and
assumes the corpus strings have no JSON escape characters.

From the repository root, with Lean 4.36 and the Shen/JIT 0.13 executable from
`Shen/toolchains.json` on the host:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit LYNX_LAKE=/absolute/path/to/lake \
  python3 Shen/tests/audit_concurrent_oracle.py
```

On a workspace based at commit `45ccc54`, the audit compared 103 reachable configurations and 171
ordered branches, with exact matches. It is a finite cross-executable check,
not a kernel proof of Shen execution or a proof of refinement against Core,
OTP, or `Lynx.Concurrent.Step`. The kernel-checked `choices_iff_enabled`
theorem characterizes scheduling in terms of the concrete Lean `own` and
`handle` operations; it does not independently prove those operations match
Shen.
