"""Check the hex accumulator recurrence and its actual OTP block worker."""

import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
from runner import json_data


def check_opaque_suffix(request, expected, varying_field=None):
    """Check the translated block step with the same unknown suffix and return.

    When varying_field is set, exhaust that one byte position over the full
    byte range while keeping the other seven block bytes fixed. This is
    deliberately a one-field-at-a-time check, not a symbolic-byte rule.
    """
    host = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
    worker = '"Erlang.binary" "-encode_hex1/2-lbc$^0/2-"'
    suffix = '[ev-var "suffix"]'
    result = '[ev-var "result"]'
    mode = '[ev-int "1"]'
    fixed = list(bytes.fromhex("123456789ABCDEF0"))
    values = range(256) if varying_field is not None else [None]
    if varying_field is not None and not 0 <= varying_field < len(fixed):
        raise ValueError("varying hex block field must be in [0, 8)")
    checks = []
    for value in values:
        block = fixed.copy()
        if value is not None:
            block[varying_field] = value
        encoded = " ".join(f'"{byte}"' for byte in bytes(block).hex().upper().encode("ascii"))
        octets = " ".join(f'"{byte}"' for byte in block)
        prior = f'[returns {worker} [{suffix} [ev-bitstring [{encoded}] "0"] {mode}] {result}]'
        actual = (
            f'[returns {worker} [[ev-var [byte-prefix [{octets}] {suffix}]] '
            f'[ev-bitstring [] "0"] {mode}] {result}]'
        )
        checks.append(
            f'(sj.check-context Files [validated-calls] '
            f'[["suffix" binary] ["result" bound]] [] [implies {prior} {actual}] '
            f'[intro [with-fact {prior} [hypothesis] [evaluate]]])'
        )
    combined = checks[0]
    for check in checks[1:]:
        combined = f'(and {combined} {check})'
    with tempfile.TemporaryDirectory() as directory:
        data = Path(directory) / "request.sexp"
        data.write_text(json_data(request), encoding="utf-8")
        expression_file = Path(directory) / "check.shen"
        expression = (
            f'(let Request (lj.decode-json (hd (read-from-string-unprocessed '
            f'(read-file-as-string "{data}")))) Files (sr.array (sr.get Request "files")) '
            f'(do (set *hush* false) (pr {combined})))'
        )
        eval_source = expression
        if len(expression) > 10000:
            expression_file.write_text(expression, encoding="utf-8")
            eval_source = (
                f'(do (set *hush* false) (eval (hd (read-from-string-unprocessed '
                f'(read-file-as-string "{expression_file}")))))'
            )
        command = [host, "eval", "-q"]
        for source in ("codec", "runtime", "numeric", "terms", "logic", "control", "return_judgment"):
            command.extend(["-l", str(ROOT / "Shen/shen" / f"{source}.shen")])
        completed = subprocess.run(command + ["-e", eval_source], text=True, capture_output=True, timeout=60)
        if completed.returncode or completed.stdout.strip() != expected:
            raise AssertionError(
                f"opaque hex suffix expected {expected}: {completed.stdout} {completed.stderr}"
            )


def check(request, expected, scope="encode_hex2", step="induction-hypothesis", restrict_ih=False,
          block_step=False):
    host = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
    with tempfile.TemporaryDirectory() as directory:
        data = Path(directory) / "request.sexp"
        data.write_text(json_data(request), encoding="utf-8")
        witness = (
            f'[byte-induction [scope "Erlang.binary" "{scope}" [offsets 1 257] '
            '[bytes prefix] [bytes rest] [bytes acc]] '
            f'[base normalize] [step normalize {step} normalize]]'
        )
        files = '(sr.array (sr.get R "files"))'
        claim = (f'(he.block-step {files})' if block_step else
                 f'(he.check {files} [scalar-encoder-append "Erlang.binary" "encode_hex2"] {witness})')
        expression = (f'(let R (lj.decode-json (hd (read-from-string-unprocessed '
                      f'(read-file-as-string "{data}")))) '
                      f'(do (set *hush* false) (pr {claim})))')
        command = [host, "eval", "-q"]
        for source in ("codec", "runtime", "numeric", "terms"):
            command.extend(["-l", str(ROOT / "Shen/shen" / f"{source}.shen")])
        command.extend(["-l", str(ROOT / "Shen/evaluation/shen/hex_chunk.shen")])
        induction = ROOT / "Shen/evaluation/shen/hex_encoder_induction.shen"
        if restrict_ih:
            original = induction.read_text(encoding="utf-8")
            modified = original.replace(
                "[loop [append tail rest] mode Acc] -> [loop rest mode [loop tail mode Acc]]",
                "[loop [append tail rest] mode acc] -> [loop rest mode [loop tail mode acc]]",
            )
            assert modified != original
            induction = Path(directory) / "restricted_ih.shen"
            induction.write_text(modified, encoding="utf-8")
        command.extend(["-l", str(induction)])
        result = subprocess.run(command + ["-e", expression], text=True, capture_output=True, timeout=60)
        if result.returncode or result.stdout.strip() != expected:
            raise AssertionError(f"encoder induction expected {expected}: {result.stdout} {result.stderr}")


def main(request):
    check_opaque_suffix(request, "true")
    # Generalize exactly one real byte field in the fixed 8-byte OTP block;
    # retain the other seven fields and the suffix/result as in the opaque-tail
    # recurrence check.
    check_opaque_suffix(request, "true", varying_field=0)
    check(request, "true")
    check(request, "false", scope="other")
    check(request, "false", step="false-hypothesis")
    check(request, "false", restrict_ih=True)
    # The primary check composes the explicit tail-result induction premise
    # with the real block worker. Keep the isolated shape check as a control.
    check(request, "true", block_step=True)
    mutated = copy.deepcopy(request)
    module = next(f for f in mutated["files"] if f["module"] == "Erlang.binary")
    function = next(f for f in module["contents"] if f.get("name") == "encode_hex2")
    constructor = function["body"]["cases"][0]["body"]["body"]["computation"]
    segments = constructor["segments"]
    segments[0], segments[1] = segments[1], segments[0]
    check(mutated, "false")
    mutated = copy.deepcopy(request)
    module = next(f for f in mutated["files"] if f["module"] == "Erlang.binary")
    function = next(f for f in module["contents"] if f.get("name") == "-encode_hex1/2-lbc$^0/2-")
    body = function["body"]["cases"][0]["body"]
    while body["computation"]["kind"] != "bitstring_constructor":
        body = body["body"]
    segments = body["computation"]["segments"]
    segments[1], segments[2] = segments[2], segments[1]
    check(mutated, "false")
    check_opaque_suffix(mutated, "false")
    check_opaque_suffix(mutated, "false", varying_field=0)
    print("unbounded tail-result recurrence and one-field OTP block check passed; mutations rejected")


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        main(json.load(source))
