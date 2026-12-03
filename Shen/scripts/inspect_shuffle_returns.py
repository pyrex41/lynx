"""Inspect checked branch outcomes from a live Lynx debug directory."""
import subprocess
import sys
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
  (do (output "law: ~S~%" Law)
      (output "dispatcher table valid: ~S~%" (sk.dispatch-table? Files))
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
    "nil quantified proof: true",
    "one quantified proof: true",
    "nil false-state mutation: false",
    "dispatcher identity mutation: false",
    "dispatcher identity exact: true",
]
if result.returncode or any(line not in result.stdout for line in expected):
    sys.exit(1)
