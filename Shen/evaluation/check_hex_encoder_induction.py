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
    print("unbounded tail-result recurrence and ordered OTP block step checked; mutations rejected")


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        main(json.load(source))
