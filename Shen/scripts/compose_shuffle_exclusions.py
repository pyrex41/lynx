"""Check the original non-short branches, without assuming the guard."""
import subprocess
import sys
import json
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "Shen/scripts"))
import runner

request = Path(sys.argv[1]).resolve() / "request.sexp"
pure = '[["Elixir.RandProofsTest" "at_most_one" 1]]'
dispatch = '[]'
cases = {
    "nonlist": ('[["list" nonlist]]', '[ev-var "list"]'),
    "long": ('[["second" bound] ["rest" bound] '
             '["tail" [value [ev-cons [ev-var "second"] [ev-var "rest"]]]] '
             '["head" bound] ["tail" bound] '
             '["list" [value [ev-cons [ev-var "head"] [ev-var "tail"]]]]]',
             '[ev-cons [ev-var "head"] [ev-cons [ev-var "second"] [ev-var "rest"]]]'),
    "improper": ('[["tail" nonlist] ["head" bound] ["tail" bound] '
                 '["list" [value [ev-cons [ev-var "head"] [ev-var "tail"]]]]]',
                 '[ev-cons [ev-var "head"] [ev-var "tail"]]'),
}
checks = []
proofs = {}
for name, (refs, xs) in cases.items():
    args = f'[{xs} [ev-var "alg"] [ev-var "seed"]]'
    premise = ('[returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" '
               f'{args} [ev-atom "true"]]')
    short = ('[returns "Elixir.RandProofsTest" "at_most_one" '
             f'[{xs}] [ev-atom "true"]]')
    proof = f'[intro [apply {short} [vacuous] [andalso-part "right" {premise} [hypothesis]]]]'
    proofs[name] = proof
    checks.append(f'(output "{name}: ~S~%" (sk.apply-rule Files Law {refs} '
                  f'[apply-returns-checked {pure} {dispatch} {proof}]))')

if "--emit" in sys.argv:
    print(json.dumps(proofs))
    sys.exit(0)

expr = f'''(let Files (sr.files (lj.decode-json (sd.read "{request}")))
  Law (hd (sk.laws Files Files))
  (do {" ".join(checks)}))'''
cmd = [runner.host(), "eval", "-q"]
for name in runner.MODULES:
    cmd += ["-l", str(root / "Shen/shen" / name)]
cmd += ["-e", "(do (set *hush* false) " + expr + ")"]
result = subprocess.run(cmd, cwd=root, text=True, capture_output=True)
print(result.stdout, end="")
print(result.stderr, end="", file=sys.stderr)
if result.returncode or any(f"{name}: true" not in result.stdout for name in cases):
    sys.exit(1)
