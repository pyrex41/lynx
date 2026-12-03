"""Scratch composition of the original nil branch; not a production gate."""
import ast
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "Shen/scripts"))
import runner

request = Path(sys.argv[1]).resolve() / "request.sexp"
singleton = len(sys.argv) > 2 and sys.argv[2] == "singleton"
source = ast.parse((root / "Shen/scripts/inspect_shuffle_returns.py").read_text())
context = next(n.value.func.value.value for n in source.body
               if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", None) == "context")

def take_proof(label):
    start = context.index(f'(output "{label}:')
    start = context.index("[intro", start)
    depth = 0
    for index in range(start, len(context)):
        if context[index] == "[":
            depth += 1
        elif context[index] == "]":
            depth -= 1
            if not depth:
                return context[start:index + 1]
    raise ValueError(label)

v = lambda name: f'[ev-var "{name}"]'
ret = lambda m, n, args, value: f'[returns "{m}" "{n}" [{args}] {value}]'
ex = lambda name, body: f'[exists "{name}" {body}]'
and_ = lambda a, b: f'[and {a} {b}]'
pair = lambda a, b: f'[ev-tuple [{a} {b}]]'
elim = lambda e, fresh, p, q: f'[exists-elim {e} "{fresh}" {p} {q}]'
app = lambda premise, p, q: f'[apply {premise} {p} {q}]'
left = lambda right, p="[hypothesis]": f'[and-left {right} {p}]'
right = lambda left_, p="[hypothesis]": f'[and-right {left_} {p}]'
fact = lambda f, p, q: f'[with-fact {f} {p} {q}]'

nil, true = "[ev-nil]", '[ev-atom "true"]'
alg, seed, handler, r = map(v, ("alg", "seed", "handler", "r"))
lst = '[ev-cons [ev-var "head"] [ev-nil]]' if singleton else nil
refinements = ('[["tail" [value [ev-nil]]] ["head" bound] ["tail" bound] '
               '["list" [value [ev-cons [ev-var "head"] [ev-var "tail"]]]]]'
               if singleton else '[["list" [value [ev-nil]]]]')
parameters = '[["head" bound] ["alg" bound] ["seed" bound]]' if singleton else '[["alg" bound] ["seed" bound]]'
state = pair(handler, r)
req = ret("Elixir.RandProofsTest", "shuffle_short_consumes_nothing:requires", f"{lst} {alg} {seed}", true)
goal = ret("Elixir.RandProofsTest", "shuffle_short_consumes_nothing:ensures", f"{lst} {alg} {seed}", true)
seedret = ret("Erlang.rand", "seed_s", f"{alg} {seed}", state)
shufret = ret("Erlang.rand", "shuffle_s", f"{lst} {state}", v("shuffle-output"))
initial = ret("Erlang.rand", "shuffle_init_bitstream", f'{r} {handler}', v("out"))
initargs = " ".join(map(v, ("r", "next", "shift", "mask0")))
init4 = ret("Erlang.rand", "shuffle_init_bitstream", initargs, v("out"))
shape = f'[ev-cons [ev-int "1"] [ev-cons {r} [ev-tuple [{v("next")} {v("shift")} {v("masked")}]]]]'
init4shape = ret("Erlang.rand", "shuffle_init_bitstream", initargs, shape)
init2shape = ret("Erlang.rand", "shuffle_init_bitstream", f"{r} {handler}", shape)

substitution = take_proof("deterministic initializer result substitution")
condition = and_(initial, and_(init4, init4shape))
compose_shape = app(condition, substitution,
                    f'[and-intro [hypothesis] [and-intro [hypothesis] [hypothesis]]]')
finish = fact(seedret, left(shufret), fact(init2shape, compose_shape, "[evaluate]"))

shape_prop = ex("mask", ret("Erlang.rand", "shuffle_init_bitstream", initargs,
    f'[ev-cons [ev-int "1"] [ev-cons {r} [ev-tuple [{v("next")} {v("shift")} {v("mask")}]]]]'))
shape_proof = app(init4, take_proof("successful initializer preserves original r"), "[hypothesis]")
step = elim(shape_prop, "masked", shape_proof, finish)
tail_m = ex("bound-mask", init4.replace(v("mask0"), v("bound-mask")))
tail_s = ex("bound-shift", tail_m.replace(v("shift"), v("bound-shift")))
tail_n = ex("bound-next", tail_s.replace(v("next"), v("bound-next")))
tail_proof = f'[required-tail-branches {initial} [hypothesis]]'
step = elim(tail_n, "next", tail_proof,
       elim(tail_s, "shift", "[hypothesis]",
       elim(tail_m, "mask0", "[hypothesis]", step)))

init_ex = ex("initial", ret("Erlang.rand", "shuffle_init_bitstream", f"{r} {handler}", v("initial")))
init_proof = f'[required-call {shufret} {right(seedret)}]'
step = elim(init_ex, "out", init_proof, step)
joint = and_(seedret, shufret)
joint_r = and_(seedret.replace(v("r"), v("r0")), shufret.replace(v("r"), v("r0")))
joint_h = joint_r.replace(v("handler"), v("h0"))
res_ex = ex("shuffle-result", joint.replace(v("shuffle-output"), v("shuffle-result")))
r_ex = ex("r0", ex("shuffle-result", joint_r.replace(v("shuffle-output"), v("shuffle-result"))))
h_ex = ex("h0", ex("r0", ex("shuffle-result", joint_h.replace(v("shuffle-output"), v("shuffle-result")))))
pairproof = f'[required-bind-pair "seed-pair" 1 {req} [hypothesis]]'
step = elim(h_ex, "handler", pairproof,
       elim(r_ex, "r", "[hypothesis]",
       elim(res_ex, "shuffle-output", "[hypothesis]", step)))
proof = f'[intro {step}]'
formula = f'[implies {req} {goal}]'
if "--emit" in sys.argv:
    print(json.dumps({"proof": proof}))
    sys.exit(0)
expr = f'''(let Files (sr.files (lj.decode-json (sd.read "{request}")))
  PureSpecs [["Erlang.rand" "shuffle_init_bitstream" 2]
             ["Erlang.rand" "shuffle_init_bitstream" 4]
             ["Erlang.erlang" "bsr" 2] ["Erlang.erlang" "band" 2]]
  DispatchSpecs [["Erlang.rand" "seed_s" 2] ["Erlang.rand" "shuffle_s" 2]]
  Law (hd (sk.laws Files Files))
  Proof {proof}
  Checked (and (sk.dispatch-table? Files)
    (and (sk.apply-helper? Files "Erlang.rand")
      (and (st.pure-closure! Files "Erlang.rand" "seed_s" 2 [] true)
        (and (st.pure-closure! Files "Erlang.rand" "shuffle_s" 2 [] true)
             (sk.checked-pure-specs? Files PureSpecs)))))
  Allowed (append [[checked-dispatch "Erlang.rand" "seed_s" 2]
                   [checked-dispatch "Erlang.rand" "shuffle_s" 2]
                   {req} {goal}
                   {goal.replace(true, '[ev-atom "false"]')}]
                  (sk.checked-pure-markers PureSpecs))
  (do (output "checked dispatch and pure closures: ~S~%" Checked)
      (output "gate arguments: ~S~%" (sk.arguments (sk.law-parameters Law) {refinements}))
      (output "original nil composition: ~S~%"
        (and Checked (sj.check-context Files Allowed {parameters}
          [[apply-dispatch]] {formula} {proof})))
      (output "original nil apply-return gate: ~S~%"
        (sk.apply-rule Files Law {refinements}
          [apply-returns-checked PureSpecs DispatchSpecs Proof]))
      (output "false nil composition: ~S~%"
        (and Checked (sj.check-context Files Allowed {parameters}
          [[apply-dispatch]] [implies {req} {goal.replace(true, '[ev-atom "false"]')}] {proof})))))'''
cmd = [runner.host(), "eval", "-q"]
for name in runner.MODULES:
    cmd += ["-l", str(root / "Shen/shen" / name)]
cmd += ["-e", "(do (set *hush* false) " + expr + ")"]
Path("/tmp/shuffle-nil-expression.shen").write_text(cmd[-1])
result = subprocess.run(cmd, cwd=root, text=True, capture_output=True)
print(result.stdout, end="")
print(result.stderr, end="", file=sys.stderr)
if (result.returncode or "original nil composition: true" not in result.stdout
        or "original nil apply-return gate: true" not in result.stdout
        or "false nil composition: false" not in result.stdout):
    sys.exit(1)
