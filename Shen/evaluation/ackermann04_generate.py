"""Generate the experimental slack certificate from the checked affine proof."""
import re
from pathlib import Path

tokens = iter(re.findall(r'\(|\)|"(?:\\.|[^"\\])*"|[^\s()]+',
                         Path("Shen/proofs/svbench_ackermann03.sexp").read_text()))


def parse():
    result = []
    for token in tokens:
        if token == ")":
            return result
        result.append(parse() if token == "(" else token)
    return result


def form(tag, *args):
    return [tag, *args]


def quote(s):
    return '"' + s + '"'


def var(s): return form("ev-var", quote(s))
def num(n): return form("ev-int", quote(str(n)))
def add(a, b): return form("ev-add", a, b)
def mul(a, b): return form("ev-mul", a, b)
def pred(x): return add(x, num(-1))
def affine(n): return add(mul(num(2), n), num(3))
def ack(m, n, value):
    return form("returns", quote("Elixir.SVBench.AckermannTest"), quote("ackermann"), [m, n], value)
def forall(name, body): return form("forall-nonnegative-integer", quote(name), body)
def exists(name, body): return form("exists-nonnegative-integer", quote(name), body)
def instantiate(proposition, values, proof):
    return form("forall-elim-many", proposition, values, proof)
def hyp(): return form("hypothesis")
def intro(name, proof): return form("forall-nonnegative-integer-intro", quote(name), proof)
def aux(goal, proof, body): return form("with-scoped-aux", goal, proof, body)
def fact(goal, proof, body): return form("with-fact", goal, proof, body)
def choose(value, proof): return form("exists-nonnegative-integer-intro", value, proof)
def eliminate(goal, name, proof, body):
    return form("exists-nonnegative-integer-elim", goal, quote(name), proof, body)
def ih(value, strong=False):
    return form("use-strong-induction-hypothesis" if strong else "use-induction-hypothesis", value)
def norm(proof): return form("normalize-return", proof)
def evaluate(): return form("evaluate-known")


a, b, d, e, p, q = map(var, ["a", "b", "d", "e", "p", "q"])
two = num(2)
one = num(1)
zero = num(0)


def result(m, n, slack):
    return ack(add(m, two), n, add(affine(n), slack))


def proposition(m, n):
    return exists("d", result(m, n, d))


invariant = forall("a", forall("b", proposition(a, b)))
affine_lemma = forall("a", ack(two, a, affine(a)))

# Base a = 0: the already checked affine lemma with zero slack.
base_value = var("x")
base_fact = ack(two, base_value, affine(base_value))
outer_base = intro("x", choose(zero, aux(
    base_fact, instantiate(affine_lemma, [base_value], hyp()), norm(hyp()))))

# At n = 0, the outer hypothesis at 1 supplies slack d.
outer_ih = forall("b", proposition(pred(p), b))
at_one = proposition(pred(p), one)
u, v = var("u"), var("v")
one_return = result(pred(p), one, u)
zero_raw = ack(add(p, two), zero, add(u, num(5)))
zero_case = eliminate(
    at_one, "u", instantiate(outer_ih, [one], ih(pred(p))),
    choose(add(u, two), fact(one_return, hyp(), aux(zero_raw, evaluate(), norm(hyp())))))

# For n > 0, use the inner hypothesis at n - 1 and then the outer
# hypothesis at the returned value.  Their slacks are d and e.
inner_prop = proposition(p, pred(q))
inner_ret = result(p, pred(q), u)
inner_value = add(affine(pred(q)), u)
outer_prop = proposition(pred(p), inner_value)
outer_ret = result(pred(p), inner_value, v)
raw_step = ack(add(p, two), q, add(affine(inner_value), v))
outer_m_normalized = ack(add(p, one), inner_value, add(affine(inner_value), v))
slack = add(u, add(mul(two, q), add(u, add(v, two))))
step_case = eliminate(
    inner_prop, "u", ih(pred(q), True),
    eliminate(
        outer_prop, "v", instantiate(outer_ih, [inner_value], ih(pred(p))),
        # evaluate-known sees the collected fact, not this raw term.
        choose(slack, fact(inner_ret, hyp(), fact(outer_ret, hyp(),
            fact(outer_m_normalized, norm(hyp()),
                aux(raw_step, norm(evaluate()), norm(norm(hyp())))))))))

outer_step = form("induct-nonnegative-integer-strong", quote("q"), zero_case, step_case)
invariant_proof = form("induct-nonnegative-integer", quote("p"), outer_base, outer_step)

# Consume the invariant at a = m - 2 and turn its returned slack into the
# original comparison. The raw representation keeps the common affine term.
m, n, s = map(var, ["m", "n", "s"])
instance = proposition(add(m, num(-2)), n)
inst_ret = result(add(m, num(-2)), n, s)
normalized_base = add(n, add(n, num(3)))
normalized_ret = ack(m, n, add(normalized_base, s))
finish = form("intro", eliminate(
    instance, "s", instantiate(invariant, [add(m, num(-2)), n], hyp()),
    aux(normalized_ret, norm(hyp()), form("evaluate-with", normalized_ret, hyp()))))

tree = parse()[0]
outer = tree[2][4][1]
outer[3][3] = aux(invariant, invariant_proof, finish)
proof = form("cases-integer", quote("m"),
    form("cases-integer-bound", quote("m"), quote("0"), form("vacuous"),
        form("cases-integer", quote("n"),
            form("cases-integer-bound", quote("n"), quote("0"), form("vacuous"),
                form("cases-integer-bound", quote("m"), quote("2"),
                    form("returns", form("intro", evaluate())),
                    form("returns", outer))),
            form("vacuous"))),
    form("vacuous"))


def render(value):
    return "(" + " ".join(map(render, value)) + ")" if isinstance(value, list) else value


def pretty(value, indent=0):
    flat = render(value)
    if not isinstance(value, list) or len(flat) + indent <= 100:
        return flat
    if not value:
        return "()"
    prefix = pretty(value[0], indent + 1)
    return "(" + prefix + "".join(
        "\n" + " " * (indent + 2) + pretty(child, indent + 2)
        for child in value[1:]
    ) + ")"


Path("Shen/proofs/svbench_ackermann04.sexp").write_text(pretty(proof) + "\n")
