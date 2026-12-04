"""Check conditional OTP Base64 encoder and decoder block equations.

Usage: python3 Shen/evaluation/check_base64_worker.py PATH/TO/request.json

The request must contain the pinned OTP 29 translation of base64:decode/1.
It can be captured from the positive Base64 block probe with a debug directory.
The tail result is a hypothesis, not a proof of the whole round-trip law.
"""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
from runner import json_data  # noqa: E402

HOST = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
SOURCES = ("codec", "runtime", "numeric", "terms", "logic", "control", "return_judgment", "driver")


def run(files_path, expression):
    command = [HOST, "eval", "-q"]
    for name in SOURCES:
        command.extend(["-l", str(ROOT / "Shen/shen" / f"{name}.shen")])
    files = f'(sr.array (lj.decode-json (sd.read {json.dumps(str(files_path))})))'
    command.extend(["-e", f'(do (set *hush* false) (pr {expression.replace("FILES", files)}))'])
    result = subprocess.run(command, text=True, capture_output=True, timeout=60, check=True)
    return result.stdout.strip().splitlines()[-1]


def binary_prefix(values, tail="tail"):
    prefix = " ".join(json.dumps(str(value)) for value in values)
    return f'[ev-var [byte-prefix [{prefix}] [ev-var "{tail}"]]]'


def literal(values):
    return '[ev-bitstring [' + " ".join(json.dumps(str(value)) for value in values) + '] "0"]'


def call(name, input_value, accumulator, result='[ev-var "result"]'):
    return (
        f'[returns "Erlang.base64" "{name}" '
        f'[[ev-int "1"] [ev-atom "true"] {input_value} {accumulator}] {result}]'
    )


def conditional(fact, goal):
    return (
        '(sj.derive-scoped FILES [validated-calls] '
        '[["tail" binary] ["tail" bound] ["other" binary] ["other" bound] '
        '["result" bound]] '
        f'[{fact}] [] {goal} [evaluate-with {fact} [hypothesis]])'
    )


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    request = json.loads(Path(sys.argv[1]).read_text())
    with tempfile.TemporaryDirectory(prefix="lynx-base64-worker-") as directory:
        path = Path(directory) / "files.sexp"
        path.write_text(json_data(request["files"]))
        empty = literal([])
        acc = literal([0, 0, 0])
        tail = '[ev-var "tail"]'
        hypothesis = call("decode_binary", tail, acc)
        goal = call("decode_binary", binary_prefix(b"AAAA"), empty)

        # The actual private OTP worker evaluates one four-character block
        # and reaches the stated hypothesis, with no constraint on tail.
        assert run(path, conditional(hypothesis, goal)) == "true"

        # A nonzero block also checks sextet ordering and byte reconstruction.
        man_hypothesis = call("decode_binary", tail, literal(b"Man"))
        man_goal = call("decode_binary", binary_prefix(b"TWFu"), empty)
        assert run(path, conditional(man_hypothesis, man_goal)) == "true"

        # Neither a changed decoded byte nor a different suffix justifies it.
        wrong_acc = call("decode_binary", tail, literal([0, 0, 1]))
        wrong_tail = call("decode_binary", '[ev-var "other"]', acc)
        assert run(path, conditional(wrong_acc, goal)) == "false"
        assert run(path, conditional(wrong_tail, goal)) == "false"

        # The actual encoder consumes eight six-bit fields and keeps exactly
        # the same arbitrary suffix and accumulator order.
        encoded_acc = literal(b"AAAAAAAA")
        enc_hypothesis = call("encode_binary", tail, encoded_acc)
        enc_goal = call("encode_binary", binary_prefix([0] * 6), empty)
        assert run(path, conditional(enc_hypothesis, enc_goal)) == "true"
        wrong_encoded = call("encode_binary", tail, literal(b"AAAAAAAB"))
        assert run(path, conditional(wrong_encoded, enc_goal)) == "false"

        man_enc_hypothesis = call("encode_binary", tail, literal(b"TWFuTWFu"))
        man_enc_goal = call("encode_binary", binary_prefix(b"ManMan"), empty)
        assert run(path, conditional(man_enc_hypothesis, man_enc_goal)) == "true"
        print("encoder and decoder recurrences: checked for two fixed blocks")
        print("altered accumulator, suffix, and encoded output: rejected")


if __name__ == "__main__":
    main()
