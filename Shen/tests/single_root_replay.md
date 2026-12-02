# Diagnostic single-root replay

`Shen/scripts/single_root_replay.py` replays a portable JSON witness against
the standalone Shen concurrency machine. It requires Python and Shen/JIT, not
Lean. It returns `status: witness` or `status: rejected`, always with
`accepted: false`; it is not a theorem certificate and is not imported by the
kernel.

The request is the narrow single-root translated JSON accepted by
`single_root_probe.shen`. A witness has version `single-root-replay-v1`, an
atom goal, and a `trace` of steps. Each step has a zero-based `index` into the
current ordered `cc.steps` result and an exact `event`; replay checks both.
The accepted event shapes are root-only `self`, `send`, FIFO `handle`,
`receive`, and `exit` with atom payloads. Only indices 0 and 1 are supported.
The trace must fit the explicit fuel limit and end with the single root done
with exactly the requested atom. A missing step, wrong event, invalid index,
extra step, unsupported source or wrong terminal goal is rejected. A fuel
cutoff is not a witness. JSON duplicate keys are rejected by the runner's
transport parser.

Example with the pinned Shen/JIT 0.13 host from `Shen/toolchains.json`:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit \
  python3 Shen/scripts/single_root_replay.py \
  Shen/tests/fixtures/self_roundtrip.json \
  Shen/tests/fixtures/self_roundtrip_replay.json --fuel 5
LYNX_SHEN_HOST=/absolute/path/to/shen-jit \
  python3 -m unittest discover -s Shen/tests -p test_single_root_replay.py
```

The fixture succeeds diagnostically. Its Lean `Choice` list is generated from
the same JSON by `generate_single_root_replay_lean.py`; `--check` checks that
the committed Lean value remains synchronized. Lean's
`SingleRootReplay.replay_run` proves successful index/event replay is a run of
its source-shaped scheduler, and `accepts_reaches` proves that a terminal goal
replay in the scoped fragment yields an actual `Lynx.reachable` outcome. The
fixture's Lean theorem additionally uses the separately proved equality with
the generated Erlang `run/0` Result. Axiom audits cover these theorems.

This does not prove the JSON byte parser, the generated JSON-to-Lean fixture,
the Python transport, the separate Shen replay implementation, or the manually
transcribed scheduler model correct. The two implementations and selected
mutations are tested against the same portable fixture; this is finite
executable evidence, not a refinement proof. The broader standalone explorer
and unsupported concurrent programs remain outside this witness format.
