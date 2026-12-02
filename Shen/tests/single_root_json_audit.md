# Narrow JSON-to-concurrency diagnostic audit

`Shen/shen/single_root_probe.shen` implements a diagnostic decoder for the
single closed self-send and literal-receive grammar in Lean's
`Lynx.Shen.SingleRootJson.decode`. It accepts the runner's already-parsed,
tagged JSON transport and returns either `unsupported` or the same normalized
instruction list as Lean. It is not imported by the kernel and never accepts a
certificate. It uses the existing standalone `cc.explore`; its summary keeps
terminal, deadlock, cutoff and blocked outcomes distinct.

The pinned fixture is `Shen/tests/fixtures/self_roundtrip.json`, generated from
`self_roundtrip.erl` as described in its provenance file. The differential
audit decodes the fixture and 17 mutations on each side. It compares the entire
normalized instruction list and summary at fuel 0, 1, 4, 5 and 8. It then
explores every state reached by the successfully decoded programs, comparing
exact ordered choices and finished flags with `Lynx.Shen.ConcurrentMachine`.
The corpus covers self, send, FIFO signal handling, receive and exit.

The pinned Linux x86-64 run reported 18 requests at five fuel levels and 20
reachable states with 16 ordered branches, all matching. It also checked a
known conservative difference: Lean's `Json.getNat?` accepts a binder written
as JSON `0e0`; the runner transports that token as a floating lexeme and this
Shen decoder rejects it. Ordinary translator-produced integral identifiers use
the exact integer transport. Other transport and Unicode corners are not
covered by this finite audit. Its simple test JSON encoder is limited to the
ASCII corpus and does not provide a general escaping implementation.

From the repository root, with Lean 4.36 and the Shen/JIT 0.13 executable pinned
by `Shen/toolchains.json`:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit LYNX_LAKE=/absolute/path/to/lake \
  python3 Shen/tests/audit_single_root_json.py
LYNX_SHEN_HOST=/absolute/path/to/shen-jit \
  python3 -m unittest discover -s Shen/tests -p test_single_root_json.py
```

The Linux test used the locally pinned `lynx-baseline-pinned:local` image and
`/tmp/lynx-baseline-022a770/Shen/.tools/shen-jit/build/shen-jit`; when using
Docker the host wrapper must map the worktree to `/work` and forward arguments
to that pinned executable. The audit's Lean oracle and generated step audit are
ordinary executable comparisons, while Lean's separately audited JSON grammar,
startup and scheduler theorems remain kernel checked. This comparison proves no
JSON-byte, executable Shen, translator, or OTP refinement.

The existing `concurrent_probe.py` is a broader, separate diagnostic adapter:
it inlines source functions, alpha-renames variables, and supports programs and
instructions outside the verified single-root grammar. Its generated names and
self-target expressions therefore need not match this decoder's normalized
`$self`, `$send`, `$receive` names and literal root PID, even on the same
fixture. Agreement of their final sample outcome does not establish equivalence
of their decoders or of the broader probe's supported language.

## Source-shaped Lean model

`Lynx.Shen.SingleRootSourceModel` is a constrained, manually transcribed model
of the root clauses in `concurrent.shen`: `cc.lookup`, `cc.value`, `cc.select`,
`cc.own`, `cc.send-values`, `cc.receive-ready`, `cc.receive-selected`,
`cc.return-value`, `cc.handle` and `cc.process-steps`. The source reviewed for
this model has SHA-256
`ac77aae245d9836edb30cdf97926000216e4bdb46078b7cfbed7f2ccdd5892cb`.

For a safe single-root state with literal atom receives, Lean proves that the
model's ordered choices match the reference oracle and that its finite runs and
logical fragment runs are equivalent, and source-shaped deadlock agrees with
the absence of a Lynx step. The existing simulation therefore gives
an actual Lynx run for each model run, and the bounded oracle verdict applies
to its terminal runs. The source-shaped model's lookup and selective scan are
separate recursive definitions, and atom matching uses structural equality.
Their correspondence with the reference functions is kernel checked.

The audit also compares actual Shen's choices with the source-shaped Lean
model, independently of the reference comparison. It includes a state with a
pending signal and a matching mailbox message, where receive and handle are
both enabled, and a state with a skipped selective mailbox entry. The current
pinned run compares 29 root states and 24 ordered branches against both Lean
models. These comparisons sample executions: there is still no mechanically
checked semantics of Shen or proof that the transcribed model corresponds to
all actual `cc.*` executions. The source SHA is provenance, not a theorem or a
replacement for executable refinement. Certificate acceptance remains disabled.
