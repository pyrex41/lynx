#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
cd "$ROOT"
if [ ! -e "$ROOT/_build" ]; then
  ln -s /tmp/lynx-otp29-build/_build "$ROOT/_build"
fi
export LYNX_BACKEND=shen
export MIX_ENV=test
export LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit
mix run --no-deps-check Shen/scripts/accept_sort_contract.exs
python3 Shen/scripts/accept_sort_contract.py
