#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
docker exec lynx-shen-otp29 rm -rf /tmp/lynx-q-digits
docker exec lynx-shen-otp29 mkdir -p /tmp/lynx-q-digits
git -C "$root" archive --format=tar HEAD | docker exec -i lynx-shen-otp29 tar -xf - -C /tmp/lynx-q-digits
docker exec lynx-shen-otp29 bash -lc 'cd /tmp/lynx-q-digits && export LYNX_BACKEND=shen LYNX_CACHE=0 LYNX_SHEN_HOST=/opt/lynx-tools/shen-jit/shen-jit && mix compile && mix run Shen/evaluation/digits_round_trip_probe.exs'
