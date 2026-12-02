# Finite Shen/Lean message-step audit

This executable audit compares exact ordered transition lists and finished
flags from `cc.steps` and `cc.finished?` with Lean's `choices` and `finished`
in `Lynx.Shen.ConcurrentMachine`. It begins with 20 closed fixed configurations
in `audit_concurrent_oracle.py` and follows every Shen transition until no new
configuration is found. In addition to self-send, selective receive, dead
targets and blocked operations, it covers spawn, a shadowed capture, bounded
integer builtins, and every reachable configuration of the workers law
compiled by `Shen/scripts/concurrent_probe.py` from the pinned translated
`examples/concurrency/workers.exs` fixture.

The supported terms are atoms, integers, and local PIDs; addition operands are
restricted to the probe’s fixed bound. The supported
instructions are `self`, `spawn`, `send`, bounded integer addition and equality,
infinite `receive`, and `return`. Core lowering, exception handling, timeouts,
and the broader Erlang term universe are outside the kernel-checked oracle.
The small Shen JSON encoder is test-only and assumes corpus strings have no
JSON escape characters.

From the repository root, with Lean 4.36 and the Shen/JIT 0.13 executable from
`Shen/toolchains.json` on the host:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit LYNX_LAKE=/absolute/path/to/lake \
  python3 Shen/tests/audit_concurrent_oracle.py
```

On a workspace based at commit `01fcaef`, the audit compared 217 reachable
configurations and 377 ordered branches, with exact matches. This is a finite
cross-executable check, not a kernel proof of Shen execution or a proof of
refinement against Core, OTP, or `Lynx.Concurrent.Step`. The kernel-checked
`choices_iff_enabled` theorem characterizes scheduling in terms of the
concrete Lean `own` and `handle` operations; it does not independently prove
those operations match Shen.

A Core-to-oracle refinement still needs, at minimum:

* Correct decoding and validation of each supported Core node, including call
  purity, arity, and the law's selected function table.
* Preservation of lexical scope through alpha-renaming, substitution, function
  inlining, wildcard binds and receive binders, including shadowing.
* Preservation of the closure's values at creation: table entry identity,
  capture order and arity, and immutability of the alpha-renamed bindings used
  when the child later starts. The oracle copies the parent environment at
  spawn; equality with Core closure capture is not proved here.
* A fresh PID correspondence between the oracle's counters and Lean's process
  identifiers, plus correspondence of task status, signal queues and mailboxes.
* A stuttering simulation for pure Core evaluation and oracle builtin steps,
  and agreement on errors, unsupported operations, cutoffs, deadlocks, and
  terminal results for all supported executions.

The probe remains diagnostic: its result always reports `accepted: false`, and
neither this audit nor the reference oracle is wired into certificate
acceptance.
