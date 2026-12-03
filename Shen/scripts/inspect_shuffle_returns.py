"""Inspect checked branch outcomes from a live Lynx debug directory."""
import subprocess
import sys
import json
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "Shen/scripts"))
import runner

request = Path(sys.argv[1]).resolve() / "request.sexp"
context = '''(let Files (sr.files (lj.decode-json (sd.read "@REQUEST@")))
  Law (hd (sk.laws Files Files))
  Nil [["list" [value [ev-nil]]]]
  One [["tail" [value [ev-nil]]] ["head" bound] ["tail" bound]
       ["list" [value [ev-cons [ev-var "head"] [ev-var "tail"]]]]]
  Long [["tail" [value [ev-cons [ev-var "second"] [ev-var "rest"]]]]
        ["second" bound] ["rest" bound] ["head" bound] ["tail" bound]
        ["list" [value [ev-cons [ev-var "head"] [ev-var "tail"]]]]]
  Other [["list" nonlist]]
  SeedRange [[integer-bound "x" "0" at-least]
             [integer-bound "x" "288230376151711744" below] ["x" integer]]
  SeedState [ev-tuple
    [[ev-map [[[ev-atom "uniform_n"] [ev-function jfalse "rand" "dummy_uniform" "2" []]]
              [[ev-atom "uniform"] [ev-function jfalse "rand" "dummy_uniform" "1" []]]
              [[ev-atom "next"] [ev-function jfalse "rand" "dummy_next" "1" []]]
              [[ev-atom "bits"] [ev-int "58"]] [[ev-atom "type"] [ev-atom "dummy"]]]]
     [ev-var "x"]]]
  (do (output "law: ~S~%" Law)
      (output "dispatcher table valid: ~S~%" (sk.dispatch-table? Files))
      (output "seed witness from original premise: ~S~%"
        (sj.check-context Files [validated-calls]
          [["list" bound] ["alg" bound] ["seed" bound]] [[apply-dispatch]]
          [implies
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
              [[ev-var "list"] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
            [exists "state" [returns "Erlang.rand" "seed_s"
              [[ev-var "alg"] [ev-var "seed"]] [ev-var "state"]]]]
          [intro [required-call
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
              [[ev-var "list"] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
            [hypothesis]]]))
      (output "wrong seed witness from original premise: ~S~%"
        (sj.check-context Files [validated-calls]
          [["list" bound] ["alg" bound] ["seed" bound]] [[apply-dispatch]]
          [implies
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
              [[ev-var "list"] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
            [exists "state" [returns "Erlang.rand" "seed_s"
              [[ev-var "seed"] [ev-var "alg"]] [ev-var "state"]]]]
          [intro [required-call
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
              [[ev-var "list"] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
            [hypothesis]]]))
      (output "nil original law after seed inversion: ~S~%"
        (sj.check-context Files [validated-calls]
          [["alg" bound] ["seed" bound]] [[apply-dispatch]]
          [implies
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
              [[ev-nil] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
            [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:ensures"
              [[ev-nil] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]]
          [intro [exists-elim
            [exists "state" [returns "Erlang.rand" "seed_s"
              [[ev-var "alg"] [ev-var "seed"]] [ev-var "state"]]]
            "fresh-state"
            [required-call
              [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
                [[ev-nil] [ev-var "alg"] [ev-var "seed"]] [ev-atom "true"]]
              [hypothesis]]
            [evaluate-with
              [returns "Erlang.rand" "seed_s"
                [[ev-var "alg"] [ev-var "seed"]] [ev-var "fresh-state"]]
              [hypothesis]]]]))
      (output "args nil: ~S~%" (sk.arguments (sk.law-parameters Law) Nil))
      (output "require nil: ~S~%"
        (sr.eval-call Files "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
          (sk.arguments (sk.law-parameters Law) Nil) [[apply-dispatch] [nested-pure-dispatch] | Nil] 1000))
      (output "shuffle_r nil: ~S~%"
        (sr.eval-call Files "Erlang.rand" "shuffle_r"
          [[ev-nil] [ev-nil] [ev-var "p"] [ev-var "s"]] [[apply-dispatch] ["p" bound] ["s" bound]] 1000))
      (output "shuffle_r one: ~S~%"
        (sr.eval-call Files "Erlang.rand" "shuffle_r"
          [[ev-cons [ev-var "h"] [ev-nil]] [ev-nil] [ev-var "p"] [ev-var "s"]]
          [[apply-dispatch] ["h" bound] ["p" bound] ["s" bound]] 1000))
      (output "nil quantified proof: ~S~%"
        (sj.check-context Files [validated-calls] [] [[apply-dispatch]]
          [forall "p" [forall "s"
            [returns "Erlang.rand" "shuffle_r"
              [[ev-nil] [ev-nil] [ev-var "p"] [ev-var "s"]]
              [ev-tuple [[ev-nil] [ev-var "p"] [ev-var "s"]]]]]]
          [forall-intro "P" [forall-intro "S" [evaluate]]]))
      (output "one quantified proof: ~S~%"
        (sj.check-context Files [validated-calls] [] [[apply-dispatch]]
          [forall "h" [forall "p" [forall "s"
            [returns "Erlang.rand" "shuffle_r"
              [[ev-cons [ev-var "h"] [ev-nil]] [ev-nil] [ev-var "p"] [ev-var "s"]]
              [ev-tuple [[ev-cons [ev-var "h"] [ev-nil]] [ev-var "p"] [ev-var "s"]]]]]]]
          [forall-intro "H" [forall-intro "P" [forall-intro "S" [evaluate]]]]))
      (output "nil false-state mutation: ~S~%"
        (sj.check-context Files [validated-calls] [] [[apply-dispatch]]
          [forall "p" [forall "s"
            [returns "Erlang.rand" "shuffle_r"
              [[ev-nil] [ev-nil] [ev-var "p"] [ev-var "s"]]
              [ev-tuple [[ev-nil] [ev-var "p"] [ev-nil]]]]]]
          [forall-intro "P" [forall-intro "S" [evaluate]]]))
      (output "dispatcher identity mutation: ~S~%"
        (sj.check-context Files [validated-calls] [] [[apply-dispatch]]
          [forall "s"
            [returns "Erlang.rand" "shuffle_r"
              [[ev-nil] [ev-nil] [ev-function jtrue "rand" "dummy_next" "1" []] [ev-var "s"]]
              [ev-tuple [[ev-nil] [ev-function jtrue "rand" "dummy_seed" "1" []] [ev-var "s"]]]]]
          [forall-intro "S" [evaluate]]))
      (output "dispatcher identity exact: ~S~%"
        (sj.check-context Files [validated-calls] [] [[apply-dispatch]]
          [forall "s"
            [returns "Erlang.rand" "shuffle_r"
              [[ev-nil] [ev-nil] [ev-function jtrue "rand" "dummy_next" "1" []] [ev-var "s"]]
              [ev-tuple [[ev-nil] [ev-function jtrue "rand" "dummy_next" "1" []] [ev-var "s"]]]]]
          [forall-intro "S" [evaluate]]))
      (output "dummy seed exact range: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Erlang.rand" "dummy_seed" [[ev-cons [ev-var "x"] [ev-nil]]] [ev-var "x"]]
          [evaluate]))
      (output "seed_s existential range: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [exists "state" [returns "Erlang.rand" "seed_s"
            [[ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]] [ev-var "state"]]]
          [exists-evaluate]))
      (output "seed_s symbolic state: ~S~%"
        (sr.eval-call Files "Erlang.rand" "seed_s"
          [[ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]]
          [[apply-dispatch] [nested-pure-dispatch] | SeedRange] 1000))
      (output "seed_s explicit state: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Erlang.rand" "seed_s"
            [[ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]] SeedState]
          [evaluate]))
      (output "seeded shuffle nil: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Erlang.rand" "shuffle_s" [[ev-nil] SeedState]
            [ev-tuple [[ev-nil] SeedState]]]
          [evaluate]))
      (output "seeded shuffle singleton: ~S~%"
        (sj.check-context Files [validated-calls] [["h" bound] | SeedRange] [[apply-dispatch]]
          [returns "Erlang.rand" "shuffle_s" [[ev-cons [ev-var "h"] [ev-nil]] SeedState]
            [ev-tuple [[ev-cons [ev-var "h"] [ev-nil]] SeedState]]]
          [evaluate]))
      (output "original ensure nil dummy: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:ensures"
            [[ev-nil] [ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]]
            [ev-atom "true"]]
          [evaluate]))
      (output "original ensure singleton dummy: ~S~%"
        (sj.check-context Files [validated-calls] [["h" bound] | SeedRange] [[apply-dispatch]]
          [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:ensures"
            [[ev-cons [ev-var "h"] [ev-nil]] [ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]]
            [ev-atom "true"]]
          [evaluate]))
      (output "original ensure false mutation: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:ensures"
            [[ev-nil] [ev-atom "dummy"] [ev-cons [ev-var "x"] [ev-nil]]]
            [ev-atom "false"]]
          [evaluate]))
      (output "dummy seed false target: ~S~%"
        (sj.check-context Files [validated-calls] SeedRange [[apply-dispatch]]
          [returns "Erlang.rand" "dummy_seed" [[ev-cons [ev-var "x"] [ev-nil]]] [ev-int "0"]]
          [evaluate]))
      (pr (cn "nil: " (cn (str (sk.apply-rule Files Law Nil [apply-returns [intro [evaluate]]])) "\\n")))
      (pr (cn "one: " (cn (str (sk.apply-rule Files Law One [apply-returns [intro [evaluate]]])) "\\n")))
      (pr (cn "long-vacuous: " (cn (str (sk.apply-rule Files Law Long [apply-vacuous])) "\\n")))
      (pr (cn "other-vacuous: " (cn (str (sk.apply-rule Files Law Other [apply-vacuous])) "\\n")))))'''.replace("@REQUEST@", str(request))
cmd = [runner.host(), "eval", "-q"]
for name in runner.MODULES:
    cmd += ["-l", str(root / "Shen/shen" / name)]
cmd += ["-e", "(do (set *hush* false) " + context + ")"]
result = subprocess.run(cmd, cwd=root, text=True, capture_output=True)
print(result.stdout, end="")
print(result.stderr, end="", file=sys.stderr)
expected = [
    "dispatcher table valid: true",
    "seed witness from original premise: true",
    "wrong seed witness from original premise: false",
    "nil quantified proof: true",
    "one quantified proof: true",
    "nil false-state mutation: false",
    "dispatcher identity mutation: false",
    "dispatcher identity exact: true",
    "dummy seed exact range: true",
    "seed_s existential range: true",
    "seed_s explicit state: true",
    "seeded shuffle nil: true",
    "seeded shuffle singleton: true",
    "original ensure nil dummy: true",
    "original ensure singleton dummy: true",
    "original ensure false mutation: false",
    "dummy seed false target: false",
]
if result.returncode or any(line not in result.stdout for line in expected):
    sys.exit(1)

# Remove the mandatory seed call from the actual translated helper. This
# mutates the AST rather than merely asking for an opposite conclusion.
sys.path.insert(0, str(root))
from Shen.tests.test_kernel import atom, json_data, returned, sexp

program = json.loads((request.parent / "request.json").read_text())
helper = next(item for file in program["files"]
              if file["module"] == "Elixir.RandProofsTest"
              for item in file["contents"] if item.get("name") == "shuffle_returns")
helper["body"] = returned(atom("true"))
with tempfile.NamedTemporaryFile(mode="w") as data:
    data.write(sexp(json_data(program)))
    data.flush()
    mutation = f'''(let Files (sr.files (lj.decode-json (sd.read "{data.name}")))
      (sj.required-call? Files
        "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires"
        [[ev-var "list"] [ev-var "alg"] [ev-var "seed"]]
        "Erlang.rand" "seed_s" [[ev-var "alg"] [ev-var "seed"]] 64))'''
    changed = subprocess.run(cmd[:-1] + ["(do (set *hush* false) (pr " + mutation + "))"],
                             cwd=root, text=True, capture_output=True)
    print("removed seed-call mutation:", changed.stdout.strip())
    if changed.returncode or changed.stdout.strip() != "false":
        print(changed.stderr, file=sys.stderr)
        sys.exit(1)
