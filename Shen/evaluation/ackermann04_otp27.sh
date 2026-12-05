#!/bin/bash
# Replay Shen/evaluation/ackermann04_probe.py on OTP 27 inside lynx-shen-otp29.
# Exit 0 only when host and native both accept the original law and reject the
# false base case and the nondecreasing induction index.
set -eu

root="$(cd "$(dirname "$0")/../.." && pwd)"
container="lynx-shen-otp29"
copy="/tmp/teams-ackermann27-wave3"
remote_host="/tmp/ackermann04-otp27-remote.sh"
remote_guest="/tmp/ackermann04-otp27-remote.sh"

cat > "$remote_host" << 'REMOTE'
#!/bin/bash
set -eu
cd /tmp/teams-ackermann27-wave3
PATH="/tmp/lynx-resume-tools27/.tools/elixir/bin:/tmp/lynx-resume-tools27/.tools/otp-packages/usr/bin:${PATH}"
ERL_FLAGS="+S 2:2"
LYNX_BACKEND="shen"
LYNX_CACHE="0"
MIX_ENV="test"
LYNX_SHEN_HOST="/tmp/lynx-resume-tools27/.tools/shen-jit/build/shen-jit"
LYNX_SHEN_YGGDRASIL="/tmp/lynx-resume-tools27/.tools/yggdrasil"
export PATH
export ERL_FLAGS
export LYNX_BACKEND
export LYNX_CACHE
export MIX_ENV
export LYNX_SHEN_HOST
export LYNX_SHEN_YGGDRASIL
unset LYNX_SHEN_CHECKER
erl_bin="$(command -v erl)"
test "$erl_bin" = "/tmp/lynx-resume-tools27/.tools/otp-packages/usr/bin/erl"
elixir --version
otp="$(elixir -e 'IO.write(System.otp_release())')"
test "$otp" = "27"
echo "HOST PROBE otp=${otp}"
python3 Shen/evaluation/ackermann04_probe.py > /tmp/ackermann04-otp27-host.log
cat /tmp/ackermann04-otp27-host.log
python3 Shen/scripts/runner.py build-checker
checker="/tmp/teams-ackermann27-wave3/Shen/build/checker/lynx-shen-checker"
test -x "$checker"
LYNX_SHEN_CHECKER="$checker"
export LYNX_SHEN_CHECKER
echo "NATIVE PROBE checker=${LYNX_SHEN_CHECKER}"
python3 Shen/evaluation/ackermann04_probe.py > /tmp/ackermann04-otp27-native.log
cat /tmp/ackermann04-otp27-native.log
python3 - << 'PY'
from pathlib import Path
def require(label, text):
    needed = [
        "OTP 27: false base case violates ackermann04",
        "original: accepted",
        "false base case: rejected",
        "nondecreasing induction index: rejected",
    ]
    missing = [line for line in needed if line not in text]
    if missing:
        raise SystemExit(label + " missing: " + repr(missing))
    if "original: rejected" in text:
        raise SystemExit(label + " rejected the original")
    if "false base case: accepted" in text or "nondecreasing induction index: accepted" in text:
        raise SystemExit(label + " accepted a mutation")
require("host", Path("/tmp/ackermann04-otp27-host.log").read_text())
require("native", Path("/tmp/ackermann04-otp27-native.log").read_text())
print("HOST_PROBE_EXIT:0")
print("NATIVE_PROBE_EXIT:0")
PY
REMOTE

docker exec "$container" rm -rf "$copy"
docker exec "$container" mkdir -p "$copy"
docker cp "$root/." "$container:$copy"
docker cp "$remote_host" "$container:$remote_guest"
docker exec "$container" bash "$remote_guest"
