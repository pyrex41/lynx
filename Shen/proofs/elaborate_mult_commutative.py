#!/usr/bin/env python3
"""Print the expanded certificate for the unchanged multiplication law."""

M = '"Elixir.SVBench.MultCommutativeTest"'


def v(name): return f'[ev-var "{name}"]'
def i(number): return f'[ev-int "{number}"]'
def add(left, right): return f'[ev-add {left} {right}]'
def neg(value): return f'[ev-var [integer-negation {value}]]'
def mul(left, right): return f'[ev-mul {left} {right}]'
def product(left, right): return f'[ev-var [integer-product {left} {right}]]'
def ret(a, b, result): return f'[returns {M} "mult" [{a} {b}] {result}]'


n, a, p, x = map(v, ("n", "a", "p", "x"))
body = ret(a, n, mul(a, n))
forall_a = f'[forall-integer "a" {body}]'
positive = f'[forall-nonnegative-integer "n" {forall_a}]'
ix = add(p, i(-1))
fact = ret(x, ix, mul(x, ix))
ih = (f'[forall-elim-many {forall_a.replace(n, ix)} [{x}] '
      f'[use-induction-hypothesis {ix}]]')
normal_fact = ret(x, ix, product(x, ix))
base = '[forall-integer-intro "x" [normalize-return [evaluate-known]]]'
step = (f'[forall-integer-intro "x" [with-scoped-aux {fact} {ih} '
        f'[normalize-return [evaluate-with {normal_fact} [normalize-return [hypothesis]]]]]]')
positive_proof = f'[induct-nonnegative-integer "p" {base} {step}]'


def positive_at(a, b):
    return (f'[forall-elim-many {forall_a.replace(n, b)} [{a}] '
            f'[forall-nonnegative-integer-elim {positive} {b} [hypothesis]]]')


b0, b, z = map(v, ("b0", "b", "z"))
negative_body = ret(a, b0, mul(a, f'[ev-neg {b0}]'))
negative_forall_a = f'[forall-integer "a" {negative_body}]'
negative = f'[forall-nonpositive-integer "b0" {negative_forall_a}]'
positive_call = ret(z, neg(b), mul(z, neg(b)))
positive_normal = ret(z, neg(b), product(z, neg(b)))
negative_step = (f'[with-scoped-aux {positive_call} {positive_at(z, neg(b))} '
                 f'[normalize-return [evaluate-with {positive_normal} '
                 f'[normalize-return [hypothesis]]]]]')
negative_proof = (f'[with-aux {positive} {positive_proof} '
                  f'[induct-nonpositive-integer "b" '
                  f'[forall-integer-intro "z" [normalize-return [evaluate-known]]] '
                  f'[forall-integer-intro "z" {negative_step}]]]')


def exact(a, b, is_negative):
    k = neg(b) if is_negative else b
    goal = ret(a, b, mul(a, f'[ev-neg {b}]' if is_negative else b))
    normal = ret(a, b, product(a, k))
    if not is_negative:
        return goal, positive_at(a, b), normal
    universal = negative_forall_a.replace(b0, b)
    proof = (f'[forall-elim-many {universal} [{a}] '
             f'[forall-nonpositive-integer-elim {negative} {b} [hypothesis]]]')
    return goal, proof, normal


def branch(a, b, aneg, bneg):
    r1, p1, nf1 = exact(a, b, bneg)
    r2, p2, nf2 = exact(b, a, aneg)
    if aneg or bneg:
        x1 = product(a, neg(b) if bneg else b)
        x2 = product(b, neg(a) if aneg else a)
        unequal = '[cases-integer-bound "m" "1" [evaluate] [evaluate]]' if not aneg else '[evaluate]'
        final = f'[cases-erlang-inequality {x1} {x2} [evaluate] {unequal}]'
    else:
        final = '[evaluate]'
    return (f'[with-scoped-aux {r1} {p1} [with-scoped-aux {r2} {p2} '
            f'[with-fact {nf1} [normalize-return [hypothesis]] '
            f'[with-fact {nf2} [normalize-return [hypothesis]] {final}]]]]')


m, n = v("m"), v("n")
branches = [f'[cases-integer-bound "n" "0" {branch(m, n, sign, True)} '
            f'{branch(m, n, sign, False)}]' for sign in (True, False)]
body = (f'[with-aux {positive} {positive_proof} [with-aux {negative} {negative_proof} '
        f'[cases-integer-bound "m" "0" {branches[0]} {branches[1]}]]]')
certificate = f'[cases-integer "m" [cases-integer "n" [returns [intro {body}]] [vacuous]] [vacuous]]'
print(certificate.replace("[", "(").replace("]", ")"))
