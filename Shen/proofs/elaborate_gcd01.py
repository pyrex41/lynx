#!/usr/bin/env python3
"""Print the certificate for the original subtraction-based gcd01_1 law."""
M = '"Elixir.SVBench.GcdTest"'


def v(name): return f'[ev-var "{name}"]'
def i(n): return f'[ev-int "{n}"]'
def add(a, b): return f'[ev-add {a} {b}]'
def neg(a): return f'[ev-var [integer-negation {a}]]'
def sub(a, b): return add(a, neg(b))
def ret(a, b, c): return f'[returns {M} "gcd" [{a} {b}] {c}]'
def positive(a): return f'[returns "Erlang.erlang" ">" [{a} {i(0)}] [ev-atom "true"]]'


a, b, x, y, r = map(v, ("a", "b", "x", "y", "r"))
exists = f'[exists-nonnegative-integer "r" {ret(a, b, add(r, i(1)))}]'
body = f'[implies {positive(a)} [implies {positive(b)} {exists}]]'
motive = f'[forall-integer "a" [forall-integer "b" {body}]]'


def recursive(u, w):
    inner = f'[exists-nonnegative-integer "r" {ret(u, w, add(r, i(1)))}]'
    result = add(v("q"), i(1))
    fact = ret(u, w, result)
    return (f'[exists-nonnegative-integer-elim {inner} "q" '
            f'[use-positive-pair-induction {u} {w}] '
            f'[exists-nonnegative-integer-intro {v("q")} '
            f'[evaluate-with {fact} [hypothesis]]]]')


less = recursive(x, sub(y, x))
greater = recursive(sub(x, y), y)
equal = (f'[exists-nonnegative-integer-intro {add(x, i(-1))} '
         f'[normalize-return [evaluate-known]]]')
induction = f'[induct-positive-pair "x" "y" [cases-integer-order "x" "y" {less} {equal} {greater}]]'
m, n = v("m"), v("n")
ex = exists.replace(a, m).replace(b, n)
apply_motive = (f'[apply {positive(n)} [apply {positive(m)} '
                f'[forall-elim-many {motive} [{m} {n}] [hypothesis]] '
                f'[evaluate-known]] [evaluate-known]]')
fact = ret(m, n, add(v("q"), i(1)))
positive_goal = (f'[exists-nonnegative-integer-elim {ex} "q" {apply_motive} '
                 f'[evaluate-with {fact} [hypothesis]]]')
full = (f'[with-aux {motive} {induction} [cases-integer-bound "m" "1" [evaluate] '
        f'[cases-integer-bound "n" "1" [evaluate] {positive_goal}]]]')
certificate = f'[cases-integer "m" [cases-integer "n" [returns [intro {full}]] [vacuous]] [vacuous]]'
print(certificate.replace("[", "(").replace("]", ")"))
