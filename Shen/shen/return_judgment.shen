\\ An independent intuitionistic judgment for return facts. It does not alter
\\ evaluation or let a certificate supply facts to the theorem checker.
\\ A return proposition means that the named call returns exactly Value;
\\ implication introduces its antecedent only in the nested proof.

(define sj.list?
  [] -> true
  [_ | More] -> (sj.list? More)
  _ -> false)

(define sj.proposition?
  [returns Module Name Args _] ->
    (and (string? Module) (and (string? Name) (sj.list? Args)))
  [implies Antecedent Consequent] ->
    (and (sj.proposition? Antecedent) (sj.proposition? Consequent))
  _ -> false)

\\ Facts are collected only after their proofs check in the current context.
\\ The accumulator is internal to the judgment, never certificate input.
(define sj.derive
  Files Allowed Context Goal Proof ->
    (sj.derive-scoped Files Allowed Context [] Goal Proof))

(define sj.derive-scoped
  Files Allowed Context Facts [implies Antecedent Consequent] [intro Proof] ->
    (sj.derive-scoped Files Allowed [Antecedent | Context] Facts Consequent Proof)
  _ _ Context _ Goal [hypothesis] -> (element? Goal Context)
  Files Allowed Context Facts Goal [apply Antecedent Function Argument] ->
    (and (sj.proposition? Antecedent)
      (and (sj.derive-scoped Files Allowed Context Facts [implies Antecedent Goal] Function)
           (sj.derive-scoped Files Allowed Context Facts Antecedent Argument)))
  Files Allowed Context Facts Goal
    [andalso-part Side [returns Module Name Args [ev-atom "true"]] Proof] ->
    (and (sj.derive-scoped Files Allowed Context Facts
            [returns Module Name Args [ev-atom "true"]] Proof)
      (= Goal (sr.andalso-operand Files Module Name Args Side)))
  Files Allowed Context Facts Goal [with-fact Fact Proof Body] ->
    (and (sj.return? Fact)
      (and (sj.derive-scoped Files Allowed Context Facts Fact Proof)
           (sj.derive-scoped Files Allowed Context [Fact | Facts] Goal Body)))
  Files Allowed Context Facts Goal [evaluate-with Fact Proof] ->
    (sj.derive-scoped Files Allowed Context Facts Goal
      [with-fact Fact Proof [evaluate]])
  Files Allowed _ Facts [returns Module Name Args Value] [evaluate] ->
    (and (element? [returns Module Name Args Value] Allowed)
      (= (sr.eval-call-with-facts Files Module Name Args [] 1000 Facts) [ok Value]))
  _ _ _ _ _ _ -> false)

(define sj.return?
  [returns Module Name Args _] ->
    (and (string? Module) (and (string? Name) (sj.list? Args)))
  _ -> false)

\\ The empty context is essential: callers cannot inject an unproved fact.
(define sj.check
  Files Allowed Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed [] Goal Proof)))

\\ Only the kernel constructs this context, from structural induction.
(define sj.check-context
  Files Allowed Context Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed Context Goal Proof)))
