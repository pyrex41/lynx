"""Exercise isolated unbounded byte-list induction on the translated OTP fixture."""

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

MODULE = "Erlang.shen_codec_symbolic"
FUNCTION = "roundtrip"


def check(request, expected, forged=False, function=FUNCTION):
    host = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
    with tempfile.TemporaryDirectory() as directory:
        data = Path(directory) / "request.sexp"
        data.write_text(json_data(request), encoding="utf-8")
        goal = f'[returns "{MODULE}" "{function}" [[ev-var "n"]] [ev-atom "true"]]'
        refinements = ('[[integer-bound "n" "256" below] '
                       '[integer-bound "n" "0" at-least] ["n" integer]]')
        proof_scope = f'[scope [validated-calls] {refinements} [] [] {goal}]'
        name = "forged" if forged else function
        induct_scope = (f'[scope "{MODULE}" "{name}" [validated-calls] '
                        f'{refinements} [] [] {goal}]')
        witness = f'[byte-list-induct {induct_scope} [enumerate-byte "n" {proof_scope}]]'
        expression = (
            f'(let R (lj.decode-json (hd (read-from-string-unprocessed '
            f'(read-file-as-string "{data}")))) '
            f'(do (set *hush* false) (pr (bi.check (sr.array (sr.get R "files")) '
            f'[all-byte-returns "{MODULE}" "{function}"] {witness}))))'
        )
        sources = ("codec", "runtime", "numeric", "terms", "logic", "control", "return_judgment")
        command = [host, "eval", "-q"]
        for source in sources:
            command.extend(["-l", str(ROOT / "Shen/shen" / f"{source}.shen")])
        command.extend(["-l", str(ROOT / "Shen/evaluation/shen/byte_list_invariant.shen")])
        result = subprocess.run(command + ["-e", expression], text=True, capture_output=True, timeout=60)
        if result.returncode or result.stdout.strip() != expected:
            raise AssertionError(f"byte list induction expected {expected}: {result.stdout} {result.stderr}")


def main(request):
    check(request, "true")
    check(request, "false", forged=True)
    mutant = copy.deepcopy(request)
    module = next(file for file in mutant["files"] if file["module"] == MODULE)
    function = next(item for item in module["contents"] if item.get("name") == FUNCTION)
    function["body"] = {"kind": "atom", "value": "false", "span": []}
    check(mutant, "false")
    print("unbounded byte-list return invariant checked; false body and forged scope rejected")


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        request = json.load(source)
    if len(sys.argv) == 3:
        check(request, "false", function=sys.argv[2])
        print("unbounded invariant rejected for false translated function")
    else:
        main(request)
