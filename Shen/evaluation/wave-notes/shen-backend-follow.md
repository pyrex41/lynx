# Shen backend follow lanes

This note records cherry-picks of cleared lanes onto `shen-backend`.
It does not declare the release complete. The release ledger was not
refreshed, and this note does not report ledger counts.

## Cherry-picks

Each lane was applied with `git cherry-pick -x` onto
`0fd1d7d8ad01b3df11e8f35ebd58772cf144eac7`, in this order. A conflict would
have stopped the stack; both lanes applied cleanly.

| Lane | Source SHA | Integrated SHA |
| --- | --- | --- |
| calendar | `3c6d42684369290f936cd5a8209984ddd0d52de9` | `fb808f1a7b55f82c6c60d7d0866e45d5536f061d` |
| ackermann27 | `7b6964073a19ce77c938c64039c1061e83951ace` | `6b17787975b0d8719c4c91d002ca3f347faec577` |

## Acceptance commands re-run

After each cherry-pick, that lane's acceptance command was re-run. Both exited 0.

- calendar: `/tmp/lynx-shen-wave3-calendar/Shen/evaluation/calendar_daystime_accept.sh`
  printed `original accepted`, `OTP: original true and mutation false, including a negative day`, and `false mutation rejected`.
- ackermann27: `/tmp/lynx-shen-wave3-ackermann27/Shen/evaluation/ackermann04_otp27.sh`
  printed host and native acceptance of the original law and rejection of the false base case and the nondecreasing induction index, then `HOST_PROBE_EXIT:0` and `NATIVE_PROBE_EXIT:0`.

## Release ledger

The release ledger was not refreshed. This note does not report ledger counts.
