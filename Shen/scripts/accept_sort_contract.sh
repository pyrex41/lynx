#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
git -C "$ROOT" diff --exit-code -- examples/otp/lists.exs
docker cp "$ROOT/." lynx-shen-otp29:/tmp/lynx-shen-wave3-sort/
docker exec -w /tmp/lynx-shen-wave3-sort \
  -e LYNX_BACKEND=shen \
  -e MIX_ENV=test \
  -e LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit \
  lynx-shen-otp29 \
  sh -c "mix run --no-deps-check Shen/scripts/accept_sort_contract.exs && python3 Shen/scripts/accept_sort_contract.py"
