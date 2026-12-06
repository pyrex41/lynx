#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: refresh_ledger.sh --otp 29 [options]

Options:
  --otp VERSION             Pinned OTP major version (required)
  --evidence-root PATH      New/empty directory for captures, logs, and ledger
  --reference-tree PATH     Read-only pinned checkout containing examples/
  --inventory PATH          Committed original-law inventory JSON
  --checker PATH            Native Shen checker executable
  --host PATH               Shen/JIT host executable
  --repo-root PATH          Lynx checkout or clean git archive (default: script root)
  -h, --help                Show this help

The checker and host may also be supplied via LYNX_SHEN_CHECKER and
LYNX_SHEN_HOST. The evidence root must be new or empty.
EOF
}

otp=
evidence_root=${LYNX_EVIDENCE_ROOT:-}
reference_tree=
inventory=
checker=${LYNX_SHEN_CHECKER:-}
host=${LYNX_SHEN_HOST:-}
repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)

while (($#)); do
  case "$1" in
    --otp) otp=${2:?missing value for --otp}; shift 2 ;;
    --evidence-root) evidence_root=${2:?missing value for --evidence-root}; shift 2 ;;
    --reference-tree) reference_tree=${2:?missing value for --reference-tree}; shift 2 ;;
    --inventory) inventory=${2:?missing value for --inventory}; shift 2 ;;
    --checker) checker=${2:?missing value for --checker}; shift 2 ;;
    --host) host=${2:?missing value for --host}; shift 2 ;;
    --repo-root) repo_root=${2:?missing value for --repo-root}; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) printf 'Unknown option: %s\n' "$1" >&2; usage >&2; exit 2 ;;
  esac
done

if [[ "$otp" != 29 ]]; then
  printf 'Error: --otp must be 29\n' >&2
  exit 2
fi

repo_root=$(cd "$repo_root" && pwd)
inventory=${inventory:-$repo_root/Shen/evaluation/original-law-inventory.json}
reference_tree=${reference_tree:-/tmp/lynx-reference-$otp}
evidence_root=${evidence_root:-${TMPDIR:-/tmp}/lynx-ledger-refresh-otp${otp}-$$}

for command in python3 elixir mix cp mv mkdir env; do
  command -v "$command" >/dev/null || {
    printf 'Error: required command not found: %s\n' "$command" >&2
    exit 2
  }
done
[[ -f "$inventory" ]] || { printf 'Error: inventory not found: %s\n' "$inventory" >&2; exit 2; }
[[ -d "$reference_tree/examples" ]] || {
  printf 'Error: reference tree must contain examples/: %s\n' "$reference_tree" >&2
  exit 2
}
[[ -n "$host" && -x "$host" ]] || {
  printf 'Error: pass an executable Shen/JIT host with --host or LYNX_SHEN_HOST\n' >&2
  exit 2
}
[[ -n "$checker" && -x "$checker" ]] || {
  printf 'Error: pass an executable native checker with --checker or LYNX_SHEN_CHECKER\n' >&2
  exit 2
}

if [[ -e "$evidence_root" ]]; then
  if [[ ! -d "$evidence_root" || -n "$(find "$evidence_root" -mindepth 1 -maxdepth 1 -print -quit)" ]]; then
    printf 'Error: evidence root must be new or empty: %s\n' "$evidence_root" >&2
    exit 2
  fi
else
  mkdir -p "$evidence_root"
fi

evidence_root=$(cd "$evidence_root" && pwd)
capture_root=$evidence_root/reference
project_root=$evidence_root/reference-project
mkdir -p "$capture_root" "$project_root" "$evidence_root/capture-logs"

python3 - "$inventory" "$reference_tree" "$otp" <<'PY'
import hashlib
import json
import sys
from pathlib import Path

inventory_path, reference_tree, otp = sys.argv[1:]
inventory = json.loads(Path(inventory_path).read_text())
pins = [pin for pin in inventory["pins"] if pin["otp"].split(".")[0] == otp]
if len(pins) != 1:
    raise SystemExit(f"inventory does not contain exactly one OTP {otp} pin")
if inventory.get("law_count") != len(inventory.get("laws", [])) or len(inventory["laws"]) != 113:
    raise SystemExit("inventory must contain exactly 113 laws")
root = Path(reference_tree)
for source in sorted({law["file"] for law in inventory["laws"]}):
    path = root / source
    if not path.is_file():
        raise SystemExit(f"pinned reference source is missing: {path}")
    expected = next(law["source_sha256"] for law in inventory["laws"] if law["file"] == source)
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"pinned reference source hash mismatch: {source}")
print(f"Validated 113 inventory rows and {len({law['file'] for law in inventory['laws']})} pinned source files.")
PY

# Use the exact reference examples in an isolated copy of the clean archive.
# This preserves the caller's archive and the reference checkout.
cp -R "$repo_root/." "$project_root/"
mv "$project_root/examples" "$project_root/examples-backend"
cp -R "$reference_tree/examples" "$project_root/examples"

python3 - "$inventory" > "$evidence_root/source-files.txt" <<'PY'
import json
import sys
for source in sorted({law["file"] for law in json.load(open(sys.argv[1]))["laws"]}):
    print(source)
PY

capture_failures=0
source_number=0
translation_run_log=
translation_run_status=
while IFS= read -r source; do
  source_number=$((source_number + 1))
  log_name=$(printf '%03d-%s' "$source_number" "${source//\//_}")
  log="$evidence_root/capture-logs/$log_name.log"
  printf 'Capture %s\n' "$source"
  set +e
  if [[ "$source" == examples/deps/* ]]; then
    (
      cd "$project_root"
      LYNX_BACKEND=shen LYNX_DEBUG=lean LYNX_CACHE=0 LYNX_CAPTURE_TRANSLATED_LAWS="$capture_root" \
        elixir "$source"
    ) >"$log" 2>&1
  else
    (
      cd "$project_root"
      # LYNX_BACKEND=shen skips Mix's eager Lake build only. Lynx.Case in the
      # pinned examples still defaults to Lean, so the capture is written
      # before the expected missing/prebuilt Lean-runner failure.
      MIX_ENV=test LYNX_BACKEND=shen LYNX_DEBUG=lean LYNX_CACHE=0 \
        LYNX_CAPTURE_TRANSLATED_LAWS="$capture_root" mix run "$source"
    ) >"$log" 2>&1
  fi
  status=$?
  set -e
  if [[ "$source" == examples/errors/failed_translation.exs ]]; then
    translation_run_log=$log
    translation_run_status=$status
  fi
  if ((status != 0)); then
    capture_failures=$((capture_failures + 1))
    printf '  exited %d after capture attempt; log: %s\n' "$status" "$log"
  fi
done <"$evidence_root/source-files.txt"

python3 - "$inventory" "$capture_root" "$otp" <<'PY'
import json
import sys
from pathlib import Path

inventory_path, capture_root, otp = sys.argv[1:]
inventory = json.loads(Path(inventory_path).read_text())
pin = next(pin for pin in inventory["pins"] if pin["otp"].split(".")[0] == otp)
expected = {
    (law["module"] + ".laws", law["name"], law["arity"])
    for law in inventory["laws"]
    if law["expected"] != "translation_rejected"
}
found = {}
for path in sorted(Path(capture_root).rglob("*.json")):
    capture = json.loads(path.read_text())
    if any(capture.get(key) != value for key, value in pin.items()):
        raise SystemExit(f"{path}: capture is from the wrong pin")
    for file in capture.get("files", []):
        for node in file.get("contents", []):
            if node.get("kind") == "theorem":
                key = (file["module"], node["name"], len(node["params"]))
                if key in found:
                    raise SystemExit(f"duplicate translated law capture: {key}")
                found[key] = str(path)
unexpected = set(found) - expected
if unexpected:
    raise SystemExit(f"captures contain laws outside the inventory: {sorted(unexpected)}")
missing = expected - set(found)
if not found:
    raise SystemExit("reference capture produced no translated laws")
print(f"Captured {len(found)} of {len(expected)} laws requiring translation; {len(missing)} have no reference translation.")
for module, name, arity in sorted(missing):
    print(f"  missing capture: {module}.{name}/{arity}")
PY

ported_project_root=$evidence_root/ported-capture-project
ported_capture_root=$evidence_root/ported-captures
mkdir -p "$ported_project_root" "$ported_capture_root" \
  "$evidence_root/ported-capture-logs"
cp -R "$repo_root/." "$ported_project_root/"

python3 - "$ported_project_root/examples" >"$evidence_root/ported-source-files.txt" <<'PY'
import sys
from pathlib import Path

root = Path(sys.argv[1])
files = []
for path in sorted(root.rglob("*.exs")):
    source = path.read_text()
    if (
        "use Lynx.Case, backend: @backend" in source
        and 'System.get_env("LYNX_BACKEND") == "shen"' in source
    ):
        files.append(path.relative_to(root.parent).as_posix())
if not files:
    raise SystemExit("no ported example proof attachments were found")
print("\n".join(files))
PY

# These are capture-only invocations. The failing host prevents them from
# contributing verdict evidence; only the translated proof.source attachments
# are consumed by derive_certificates.py.
port_capture_failures=0
port_source_number=0
while IFS= read -r source; do
  port_source_number=$((port_source_number + 1))
  log_name=$(printf '%03d-%s' "$port_source_number" "${source//\//_}")
  log="$evidence_root/ported-capture-logs/$log_name.log"
  printf 'Capture attached proof sources from %s\n' "$source"
  set +e
  (
    cd "$ported_project_root"
    env -u LYNX_SHEN_CHECKER -u LYNX_DEBUG \
      MIX_ENV=test LYNX_BACKEND=shen LYNX_CACHE=0 \
      LYNX_CAPTURE_TRANSLATED_LAWS="$ported_capture_root" \
      LYNX_SHEN_HOST=/bin/false mix run "$source"
  ) >"$log" 2>&1
  status=$?
  set -e
  if ((status != 0)); then
    port_capture_failures=$((port_capture_failures + 1))
    printf '  capture-only run exited %d; its verdict output is discarded: %s\n' \
      "$status" "$log"
  fi
done <"$evidence_root/ported-source-files.txt"

python3 "$repo_root/Shen/evaluation/derive_certificates.py" \
  --inventory "$inventory" \
  --wave "$repo_root/Shen/evaluation/original-wave-2026-12-05.json" \
  --proofs "$repo_root/Shen/proofs" \
  --examples "$repo_root/examples" \
  --captures "$ported_capture_root" \
  --otp "$otp" \
  --out "$repo_root/Shen/evaluation/certificates.json"

translation_control_root=$evidence_root/translation-control
mkdir -p "$translation_control_root"
if [[ -z "$translation_run_log" || "$translation_run_status" != 2 ]]; then
  printf 'Error: the pinned failed-translation example did not exit 2; see %s/capture-logs\n' \
    "$evidence_root" >&2
  exit 1
fi
cp "$translation_run_log" "$translation_control_root/translation.log"
python3 - "$repo_root" "$inventory" "$translation_control_root" "$capture_root" "$otp" <<'PY'
import hashlib
import importlib
import json
import sys
from pathlib import Path

repo_root, inventory_path, control_root, capture_root, otp = sys.argv[1:]
repo_root = Path(repo_root)
inventory = json.loads(Path(inventory_path).read_text())
law = next(law for law in inventory["laws"] if law["expected"] == "translation_rejected")
pin = next(pin for pin in inventory["pins"] if pin["otp"].split(".")[0] == otp)
log = Path(control_root) / "translation.log"
text = log.read_text()
if hashlib.sha256((repo_root / law["file"]).read_bytes()).hexdigest() != law["source_sha256"]:
    raise SystemExit("failed-translation example in repo does not match the pinned inventory")
required = [
    "** (CompileError) examples/errors/failed_translation.exs:12: unsupported Core expression:",
    "primop 'nif_start'",
    "Lynx.Translation.translate/3",
    "Result: 0/1 passed\nFailed: 1 laws",
]
if any(part not in text for part in required):
    raise SystemExit("failed-translation output did not match the expected rejection")
for path in Path(capture_root).rglob("*.json"):
    capture = json.loads(path.read_text())
    for file in capture.get("files", []):
        if any(node.get("kind") == "theorem" and node["name"] == law["name"]
               for node in file.get("contents", [])
               if file["module"] == law["module"] + ".laws"):
            raise SystemExit("failed-translation law unexpectedly produced a capture")

sys.path.insert(0, str(repo_root / "Shen" / "scripts"))
sys.path.insert(0, str(repo_root / "Shen" / "evaluation"))
checker = importlib.import_module("check_original_laws")
receipt = {
    "pin": pin,
    "source_sha256": law["source_sha256"],
    "frontend_sha256": {
        name: checker.sha(checker.REPO / name)
        for name in [*checker.FRONTEND, "lib/lynx/case.ex"]
    },
    "exit": 2,
    "capture_count": 0,
    "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
}
(Path(control_root) / "translation-rejection.json").write_text(
    json.dumps(receipt, indent=2) + "\n"
)
print("Validated and recorded the failed-translation negative control.")
PY

availability=$evidence_root/runtime-availability.txt
(
  cd "$project_root"
  elixir Shen/evaluation/runtime_availability.exs
) >"$availability"

replay_root=$evidence_root/replay
set +e
LYNX_SHEN_HOST="$host" python3 "$repo_root/Shen/evaluation/replay_original_laws.py" \
  --otp "$otp" \
  --inventory "$inventory" \
  --reference "$capture_root" \
  --certificates "$repo_root/Shen/evaluation/certificates.json" \
  --rejections "$repo_root/Shen/evaluation/rejection-certificates.json" \
  --out "$replay_root" \
  --checker "$checker" >"$evidence_root/replay-results.json"
replay_status=$?
set -e
if ((replay_status > 1)); then
  printf 'Error: replay failed unexpectedly (exit %d); see %s/replay-results.json\n' \
    "$replay_status" "$evidence_root" >&2
  exit "$replay_status"
fi

ledger=$evidence_root/ledger-$otp.json
set +e
python3 "$repo_root/Shen/evaluation/check_original_laws.py" \
  --otp "$otp" \
  --inventory "$inventory" \
  --reference "$capture_root" \
  --host "$replay_root/host" \
  --native "$replay_root/native" \
  --availability "$availability" \
  --translation-control "$translation_control_root" >"$ledger"
ledger_status=$?
set -e
if ((ledger_status > 1)); then
  printf 'Error: ledger checker failed unexpectedly (exit %d); see %s\n' \
    "$ledger_status" "$ledger" >&2
  exit "$ledger_status"
fi

python3 - "$inventory" "$evidence_root/replay-results.json" "$ledger" <<'PY'
import json
import sys
from pathlib import Path

inventory_path, replay_path, ledger_path = map(Path, sys.argv[1:])
inventory = json.loads(inventory_path.read_text())
replay = json.loads(replay_path.read_text())
ledger = json.loads(ledger_path.read_text())
if len(ledger.get("laws", [])) != 113:
    raise SystemExit(f"ledger has {len(ledger.get('laws', []))} rows, expected 113")
if sum(ledger.get("counts", {}).values()) != 113:
    raise SystemExit("ledger counts do not sum to 113")
if len({row["module"] + ".laws." + row["name"] + "/" + str(row["arity"])
        for row in ledger["laws"]}) != 113:
    raise SystemExit("ledger contains duplicate law identities")
passing = sum(
    replay.get(key) == {"host": "verified", "native": "verified"}
    for key in json.loads((inventory_path.parent / "certificates.json").read_text())
)
if ledger["counts"].get("verified", 0) != passing:
    raise SystemExit(
        f"ledger verified count {ledger['counts'].get('verified', 0)} "
        f"does not equal passing certificates {passing}"
    )
print(json.dumps({
    "counts": ledger["counts"],
    "law_rows": len(ledger["laws"]),
    "passing_certificates": passing,
    "ledger": str(ledger_path),
}, indent=2))
PY

printf 'Capture commands with nonzero exit: %d (captures were validated above).\n' "$capture_failures"
printf 'Capture-only ported-source invocations: %d; their verdict output was not used.\n' \
  "$port_capture_failures"
printf 'Replay exit: %d; ledger checker exit: %d (exit 1 denotes unresolved reason-coded rows).\n' \
  "$replay_status" "$ledger_status"
printf 'Wrote %s\n' "$ledger"
cat <<'EOF'

Artifacts this run regenerated. Commit them together or the committed ledger
and map will disagree with each other:
  Shen/evaluation/certificates.json
  Shen/evaluation/ledger-29.json
Then run: python3 Shen/evaluation/check_verified_forms.py
EOF
