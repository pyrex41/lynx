#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
WORK=$(mktemp -d "${TMPDIR:-/tmp}/daystime-archive.XXXXXX")
cleanup() { rm -rf "$WORK"; }
trap cleanup EXIT
git -C "$ROOT" archive --format=tar HEAD | tar -x -C "$WORK"
docker exec lynx-shen-otp29 rm -rf /tmp/daystime-archive
docker cp "$WORK/." lynx-shen-otp29:/tmp/daystime-archive
docker exec lynx-shen-otp29 bash -lc 'cd /tmp/daystime-archive && export LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit && python3 Shen/evaluation/calendar_daystime_probe.py'
