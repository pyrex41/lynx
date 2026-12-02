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

(define sj.derive
  Files Allowed Context [implies Antecedent Consequent] [intro Proof] ->
    (sj.derive Files Allowed [Antecedent | Context] Consequent Proof)
  _ _ Context Goal [hypothesis] -> (element? Goal Context)
  Files Allowed Context Goal [apply Antecedent Function Argument] ->
    (and (sj.proposition? Antecedent)
      (and (sj.derive Files Allowed Context [implies Antecedent Goal] Function)
           (sj.derive Files Allowed Context Antecedent Argument)))
  Files Allowed Context Goal
    [andalso-part Side [returns Module Name Args [ev-atom "true"]] Proof] ->
    (and (sj.derive Files Allowed Context [returns Module Name Args [ev-atom "true"]] Proof)
      (= Goal (sr.andalso-operand Files Module Name Args Side)))
  \\ The fact is derived in the current lexical context before it can assist
  \\ evaluation. The certificate may describe a proposition, not assume it.
  Files Allowed Context [returns Module Name Args Value]
    [evaluate-with [returns FactModule FactName FactArgs FactValue] Proof] ->
    (let Fact [returns FactModule FactName FactArgs FactValue]
      (and (element? [returns Module Name Args Value] Allowed)
        (and (sj.proposition? Fact)
          (and (sj.derive Files Allowed Context Fact Proof)
            (= (sr.eval-call-with-facts Files Module Name Args [] 1000 [Fact])
               [ok Value])))))
  Files Allowed _ [returns Module Name Args Value] [evaluate] ->
    (and (element? [returns Module Name Args Value] Allowed)
      (= (sr.eval-call Files Module Name Args [] 1000) [ok Value]))
  _ _ _ _ _ -> false)

\\ The empty context is essential: callers cannot inject an unproved fact.
(define sj.check
  Files Allowed Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed [] Goal Proof)))

\\ Only the kernel constructs this context, from structural induction.
(define sj.check-context
  Files Allowed Context Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed Context Goal Proof)))
