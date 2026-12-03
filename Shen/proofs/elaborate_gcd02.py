"""Print the certificate for the unchanged gcd02 law."""
module = '"Elixir.SVBench.GcdTest"'


def var(name): return f'[ev-var "{name}"]'
def num(n): return f'[ev-int "{n}"]'
def add(a, b): return f'[ev-add {a} {b}]'
def mul(a, b): return f'[ev-mul {a} {b}]'
def product(a, b): return f'[ev-var [integer-product {a} {b}]]'
def positive(a): return f'[returns "Erlang.erlang" ">" [{a} {num(0)}] [ev-atom "true"]]'
def divides(a, b): return f'[returns {module} "divides" [{a} {b}] [ev-atom "true"]]'
def gcd(a, b, c): return f'[returns {module} "checked_gcd" [{a} {b}] {c}]'
def neg(a): return f'[ev-var [integer-negation {a}]]'
def sub(a, b): return add(a, neg(b))
def eq(a, b): return f'[returns "Erlang.erlang" "=:=" [{a} {b}] [ev-atom "true"]]'
def ex(name, body): return f'[exists-nonnegative-integer "{name}" {body}]'


k, d, p, x = map(var, ("k", "d", "p", "x"))
body = f'[implies {positive(d)} {divides(d, mul(d, k))}]'
universal = f'[forall-integer "d" {body}]'
motive = f'[forall-nonnegative-integer "k" {universal}]'
ix = add(p, num(-1))
previous = universal.replace(k, ix)
previous_goal = divides(x, mul(x, ix))
ih = (f'[apply {positive(x)} [forall-elim-many {previous} [{x}] '
      f'[use-induction-hypothesis {ix}]] [evaluate-known]]')
normal_fact = divides(x, product(x, ix))
step = (f'[forall-integer-intro "x" [cases-integer-bound "x" "1" [vacuous] '
        f'[intro [with-scoped-aux {previous_goal} {ih} '
        f'[normalize-return [evaluate-with {normal_fact} [normalize-return [hypothesis]]]]]]]]')
base = ('[forall-integer-intro "x" [cases-integer-bound "x" "1" [vacuous] '
        '[intro [normalize-return [evaluate-known]]]]]')
proof = f'[induct-nonnegative-integer "p" {base} {step}]'
a, b, r, q, t, y = map(var, ("a", "b", "r", "q", "t", "y"))
D = add(r, num(1))
def quotient_body(a, b, d, q, t):
    return f'[and {eq(a, mul(d, q))} {eq(b, mul(d, t))}]'
def pairs(a, b, d):
    return ex("q", ex("t", quotient_body(a, b, d, q, t)))
def invariant(a, b):
    return ex("r", f'[and {gcd(a,b,D)} {pairs(a,b,D)}]')
invar = invariant(a, b)
condition = f'[implies {positive(a)} [implies {positive(b)} {invar}]]'
gcd_motive = f'[forall-integer "a" [forall-integer "b" {condition}]]'


def eg(name, value, inner):
    return f'[exists-nonnegative-integer-intro {value} {inner}]'


equal_proof = eg("r", add(x, num(-1)),
                 f'[and-intro [normalize-return [evaluate-known]] '
                 f'{eg("q", num(1), eg("t", num(1), "[and-intro [normalize-return [evaluate-known]] [normalize-return [evaluate-known]]]"))}]')


def recursive_case(u, v, known_first):
    r1, r2, r3 = map(var, ("s", "u", "v"))
    d = add(r1, num(1))
    inner = invariant(u, v)
    pair_ex = ex("t", quotient_body(u, v, d, r2, t))
    qs = ex("q", ex("t", quotient_body(u, v, d, q, t)))
    g = gcd(u, v, d)
    gproof = f'[and-left {qs} [hypothesis]]'
    qproof = f'[and-right {g} [hypothesis]]'
    uproof = f'[and-left {eq(v, mul(d,r3))} [hypothesis]]'
    vproof = f'[and-right {eq(u, mul(d,r2))} [hypothesis]]'
    if known_first:
        qvalue, tvalue = r2, add(r2, r3)
        left, right = uproof, f'[factor-sum {x} {uproof} {vproof}]'
    else:
        qvalue, tvalue = add(r3, r2), r3
        left, right = f'[factor-sum {y} {vproof} {uproof}]', vproof
    result = eg("r", r1, f'[and-intro [evaluate-with {g} {gproof}] '
                f'{eg("q", qvalue, eg("t", tvalue, f"[and-intro {left} {right}]"))}]')
    return (f'[exists-nonnegative-integer-elim {inner} "s" '
            f'[use-positive-pair-induction {u} {v}] '
            f'[exists-nonnegative-integer-elim {qs} "u" {qproof} '
            f'[exists-nonnegative-integer-elim {pair_ex} "v" [hypothesis] {result}]]]')


less = recursive_case(x, sub(y, x), True)
greater = recursive_case(sub(x, y), y, False)
gcd_proof = f'[induct-positive-pair "x" "y" [cases-integer-order "x" "y" {less} {equal_proof} {greater}]]'
m, n, s, u, w = map(var, ("m", "n", "s", "u", "w"))
divisor = add(s, num(1))
instance = invariant(m, n)
instance_proof = (f'[apply {positive(n)} [apply {positive(m)} '
                  f'[forall-elim-many {gcd_motive} [{m} {n}] [hypothesis]] '
                  f'[evaluate-known]] [evaluate-known]]')
actual_gcd = gcd(m,n,divisor)
quotients = pairs(m,n,divisor)
after_q = ex("t", quotient_body(m,n,divisor,u,t))
qeq = f'[and-left {eq(n,mul(divisor,w))} [hypothesis]]'
div_univ = universal.replace(k,u)
multiple_proof = (f'[apply {positive(divisor)} '
                  f'[forall-elim-many {div_univ} [{divisor}] '
                  f'[forall-nonnegative-integer-elim {motive} {u} [hypothesis]]] '
                  f'[evaluate-known]]')
div_proof = f'[rewrite-integer "m" {mul(divisor,u)} {qeq} {multiple_proof}]'
inner = (f'[with-fact {actual_gcd} [and-left {quotients} [hypothesis]] '
         f'[evaluate-with {divides(divisor,m)} {div_proof}]]')
positive_final = (f'[exists-nonnegative-integer-elim {instance} "s" {instance_proof} '
                  f'[exists-nonnegative-integer-elim {quotients} "u" '
                  f'[and-right {actual_gcd} [hypothesis]] '
                  f'[exists-nonnegative-integer-elim {after_q} "w" [hypothesis] {inner}]]]')
allproof = (f'[with-aux {motive} {proof} [with-aux {gcd_motive} {gcd_proof} '
            f'[cases-integer-bound "m" "1" [vacuous] '
            f'[cases-integer-bound "n" "1" [vacuous] [intro {positive_final}]]]]]')
cert = f'[cases-integer "m" [cases-integer "n" [returns {allproof}] [vacuous]] [vacuous]]'
print(cert.replace("[", "(").replace("]", ")"))
