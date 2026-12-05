# Shen backend rule lanes

This note records cherry-picks of cleared rule lanes onto `shen-backend`.
It does not declare the release complete. The full 109-law ledger was not
refreshed.

## Cherry-picks

Each lane was applied with `git cherry-pick -x` onto
`57fa59311a8d631344ab3d4376400ea1f8bfb90d`, in this order. A conflict would
have stopped the stack; this lane applied cleanly. The resulting tree matches
the source commit.

| Lane | Source SHA | Integrated SHA |
| --- | --- | --- |
| deadlock | `e5656b25ee18cea7f657153d4ea78242a0f4b9ee` | `c24585d6b2a23c0fd6d1965dd17d994d41b1fbfd` |

## Acceptance commands re-run

After the cherry-pick, the deadlock lane command was re-run from its worktree
`/tmp/lynx-shen-wave2-deadlock`. Exit code 0. The production checker printed
the initial stuck receive for the translated `DeadlockTest.receives_reply/0`
request.

```sh
cd /tmp/lynx-shen-wave2-deadlock && LYNX_SHEN_HOST=/tmp/shen-host-wave2 python3 Shen/scripts/deadlock_original_lower.py
```

## Release ledger

The full 109-law ledger was not refreshed. `Shen/evaluation/check_original_laws.py`
was not run.
