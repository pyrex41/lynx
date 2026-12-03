module

public import Lynx.Shen.Reference

/-! A reusable semantic interface for the scoped, call-valued fragment of the
Shen return judgment. Atomic claims name a resolved call and its exact returned
term. `Call` records the actual key passed to fact lookup; after a
`normalize-return` rule, that is the normalized key. Runtime lookup itself does
not normalize either the query or stored facts. Evaluator and matcher
correspondence remain explicit assumptions. -/

namespace Lynx.Shen.ScopedReturnFacts

open Lynx

/-- A resolved call identity includes every argument, so facts for different
calls cannot be confused by name or arity alone. -/
public structure Call where
  moduleName : String
  functionName : String
  arguments : List Term

/-- A source definition key matching `sr.def-key`: module, function name and
arity. -/
public structure SourceDefinition where
  moduleName : String
  functionName : String
  arity : Nat

public abbrev Claim := Call × Term

public abbrev ReturnJudgment (evaluates : Claim → Prop) :=
  ReturnProof evaluates

/-- Turn a list of exact call results into the corresponding logical context. -/
@[expose] public def factsContext (facts : List Claim) : List (ReturnGoal Claim) :=
  facts.map ReturnGoal.returns

/-- The executable evaluator established an exact successful return. -/
@[expose] public def Evaluates (evaluate : Call → Evaluation Term) : Claim → Prop :=
  fun claim => evaluate claim.1 = .returned claim.2

/-- Integer return facts may replace a successful result by a literal only when
the established adjacent cuts force that exact literal. -/
public theorem evaluates_bounded_integer {evaluate : Call → Evaluation Term}
    {call : Call} {actual expected : Int}
    (returned : Evaluates evaluate (call, .integer actual))
    (lower : expected ≤ actual) (upper : actual < expected + 1) :
    Evaluates evaluate (call, .integer expected) := by
  have same : actual = expected := by omega
  simpa only [same] using returned

/-- The runtime supplies an exact equality test over resolved calls. Its
soundness is a separate premise because `Term` intentionally has no generic
`DecidableEq` instance. -/
public abbrev CallMatcher := Call → Call → Bool

mutual
  /-- Symbolic values and finite vectors of values for resolved call keys.
  Tuple elements and function captures use this same syntax, so a shared
  valuation applies at every nesting depth. -/
  public inductive StructuralValue where
    | symbol : Nat → StructuralValue
    | integer : Int → StructuralValue
    | atom : String → StructuralValue
    | nil : StructuralValue
    | cons : StructuralValue → StructuralValue → StructuralValue
    | tuple : StructuralValues → StructuralValue
    | function : Bool → String → String → Nat → StructuralValues → StructuralValue

  public inductive StructuralValues where
    | nil : StructuralValues
    | cons : StructuralValue → StructuralValues → StructuralValues
end

/-- A call before its symbolic values have been resolved. -/
public structure StructuralCall where
  moduleName : String
  functionName : String
  arguments : List StructuralValue

mutual
  /-- A deterministic shared valuation resolves each symbol to one runtime term. -/
  @[expose] public def StructuralValue.denote (valuation : Nat → Term) : StructuralValue → Term
    | .symbol id => valuation id
    | .integer value => .integer value
    | .atom name => .atom name
    | .nil => .nil
    | .cons head tail => .cons (head.denote valuation) (tail.denote valuation)
    | .tuple values => .tuple (values.toArray valuation)
    | .function external module name arity captures =>
        .function external module name arity (captures.toArray valuation)

  @[expose] public def StructuralValues.toArray (valuation : Nat → Term) : StructuralValues → Array Term
    | .nil => #[]
    | .cons head tail => #[head.denote valuation] ++ tail.toArray valuation
end

@[expose] public def StructuralCall.denote (valuation : Nat → Term)
    (call : StructuralCall) : Call :=
  ⟨call.moduleName, call.functionName, call.arguments.map (StructuralValue.denote valuation)⟩

mutual
  /-- Exact structural equality on integers, atoms, nil, conses, tuples,
  functions (including every capture), finite floats, bitstrings, pids, and
  references, plus maps as their ordered raw entry lists. Float fields are
  exact, so signed zero remains distinct. This map matcher reflects
  `sr.return-fact` key matching; guard-level `sr.equal` uses visible entries
  and remains a separate relation. -/
  @[expose] public def structuralTermMatches : Term → Term → Bool
    | .integer left, .integer right => decide (left = right)
    | .float left, .float right =>
        decide (left.negative = right.negative) && decide (left.exponent = right.exponent) &&
          decide (left.fraction = right.fraction)
    | .atom left, .atom right => decide (left = right)
    | .reference left, .reference right => decide (left = right)
    | .pid left, .pid right => decide (left = right)
    | .nil, .nil => true
    | .cons leftHead leftTail, .cons rightHead rightTail =>
        structuralTermMatches leftHead rightHead && structuralTermMatches leftTail rightTail
    | .tuple left, .tuple right => structuralArgumentsMatch left.toList right.toList
    | .function le lm ln la lc, .function re rm rn ra rc =>
        decide (le = re) && decide (lm = rm) && decide (ln = rn) && decide (la = ra) &&
          structuralArgumentsMatch lc.toList rc.toList
    | .map left, .map right => structuralEntriesMatch left right
    | .bitstring leftBytes leftBits _, .bitstring rightBytes rightBits _ =>
        decide (leftBytes = rightBytes) && decide (leftBits = rightBits)
    | _, _ => false
  termination_by structural left => left

  @[expose] public def structuralArgumentsMatch : List Term → List Term → Bool
    | [], [] => true
    | left :: lefts, right :: rights =>
        structuralTermMatches left right && structuralArgumentsMatch lefts rights
    | _, _ => false
  termination_by structural left => left

  @[expose] public def structuralEntriesMatch : List (Term × Term) → List (Term × Term) → Bool
    | [], [] => true
    | (leftKey, leftValue) :: leftRest, (rightKey, rightValue) :: rightRest =>
        structuralTermMatches leftKey rightKey && structuralTermMatches leftValue rightValue &&
          structuralEntriesMatch leftRest rightRest
    | _, _ => false
  termination_by structural left => left
end

/-- A concrete `CallMatcher` that implements structural equality on complete
resolved calls. -/
@[expose] public def structuralCallMatcher : CallMatcher := fun query candidate =>
  decide (query.moduleName = candidate.moduleName) &&
    decide (query.functionName = candidate.functionName) &&
    structuralArgumentsMatch query.arguments candidate.arguments

mutual
public theorem structuralTermMatches_sound : ∀ {first second : Term},
    structuralTermMatches first second = true → first = second
  | .function external module name arity captures, second, same => by
      cases second <;> simp only [structuralTermMatches, Bool.and_eq_true,
        Bool.false_eq_true] at same
      rename_i external' module' name' arity' captures'
      obtain ⟨⟨⟨⟨externalEq, moduleEq⟩, nameEq⟩, arityEq⟩, capturesMatch⟩ := same
      have externalEq := of_decide_eq_true externalEq
      have moduleEq := of_decide_eq_true moduleEq
      have nameEq := of_decide_eq_true nameEq
      have arityEq := of_decide_eq_true arityEq
      subst external'; subst module'; subst name'; subst arity'
      have capturesEq := structuralArgumentsMatch_sound capturesMatch
      rw [Array.toList_inj.mp capturesEq]
  | .tuple values, second, same => by
      cases second <;> simp only [structuralTermMatches, Bool.false_eq_true] at same
      rename_i otherValues
      have valuesEq := structuralArgumentsMatch_sound same
      rw [Array.toList_inj.mp valuesEq]
  | .cons head tail, second, same => by
      cases second <;> simp only [structuralTermMatches, Bool.and_eq_true,
        Bool.false_eq_true] at same
      rw [structuralTermMatches_sound same.1, structuralTermMatches_sound same.2]
  | .float value, second, same => by
      cases second with
      | float other =>
          simp only [structuralTermMatches, Bool.and_eq_true,
            decide_eq_true_eq] at same
          cases value with
          | mk negative exponent fraction =>
              cases other with
              | mk otherNegative otherExponent otherFraction =>
                  rcases same with ⟨⟨rfl, rfl⟩, rfl⟩
                  rfl
      | _ => simp [structuralTermMatches] at same
  | .integer _, second, same | .atom _, second, same
  | .reference _, second, same | .pid _, second, same => by
      cases second <;> simp_all [structuralTermMatches, decide_eq_true_eq]
  | .nil, second, same => by cases second <;> simp_all [structuralTermMatches]
  | .map entries, second, same => by
      cases second <;> simp only [structuralTermMatches, Bool.false_eq_true] at same
      rename_i otherEntries
      exact congrArg Term.map (structuralEntriesMatch_sound same)
  | .bitstring bytes lastBits valid, second, same => by
      cases second with
      | bitstring bytes' lastBits' valid' =>
          simp only [structuralTermMatches, Bool.and_eq_true,
            decide_eq_true_eq] at same
          rcases same with ⟨bytesEq, lastBitsEq⟩
          subst bytes'
          subst lastBits'
          have proofEq : valid = valid' := Subsingleton.elim _ _
          cases proofEq
          rfl
      | _ => simp [structuralTermMatches] at same

public theorem structuralArgumentsMatch_sound : ∀ {first second : List Term},
    structuralArgumentsMatch first second = true → first = second
  | [], [], _ => rfl
  | first :: rest, second :: rest', same => by
      simp only [structuralArgumentsMatch, Bool.and_eq_true] at same
      rw [structuralTermMatches_sound same.1, structuralArgumentsMatch_sound same.2]
  | [], _ :: _, same | _ :: _, [], same => by
      simp [structuralArgumentsMatch] at same

public theorem structuralEntriesMatch_sound : ∀ {first second : List (Term × Term)},
    structuralEntriesMatch first second = true → first = second
  | [], [], _ => rfl
  | (key, value) :: rest, (key', value') :: rest', same => by
      simp only [structuralEntriesMatch, Bool.and_eq_true] at same
      rcases same with ⟨⟨keyMatch, valueMatch⟩, restMatch⟩
      rw [structuralTermMatches_sound keyMatch, structuralTermMatches_sound valueMatch,
        structuralEntriesMatch_sound restMatch]
  | [], _ :: _, same | _ :: _, [], same => by
      simp [structuralEntriesMatch] at same
end

/-- Every successful structural matcher result identifies the full resolved
call key. -/
public theorem structuralCallMatcher_sound (query candidate : Call)
    (matched : structuralCallMatcher query candidate = true) : candidate = query := by
  simp only [structuralCallMatcher, Bool.and_eq_true] at matched
  rcases matched with ⟨⟨moduleEq, nameEq⟩, argsEq⟩
  have argumentsEq := structuralArgumentsMatch_sound argsEq
  cases query
  cases candidate
  simp_all

/-- Successful matching of two symbolic keys implies equality after both are
resolved with the same deterministic valuation. -/
public theorem structuralCallMatcher_denote_eq (valuation : Nat → Term)
    (query candidate : StructuralCall)
    (matched : structuralCallMatcher (query.denote valuation) (candidate.denote valuation) = true) :
    candidate.denote valuation = query.denote valuation :=
  structuralCallMatcher_sound _ _ matched

/-- Runtime fact lookup uses the resolved module, function, and complete
argument list through `CallMatcher`; it returns the first matching result. The
list order is semantically significant. -/
@[expose] public def lookupCallFact (matchResult : CallMatcher) (key : Call) :
    List Claim → Option Term
  | [] => none
  | (candidate, value) :: rest =>
      if matchResult key candidate then some value else lookupCallFact matchResult key rest

/-- Generic lookup over an abstract ordered list of claim scopes. The actual
`sr.scoped-fact` clause returns after the first structurally matching scoped
node, so `SourceContextEntry.claimScopes` projects at most that one node before
calling this helper. -/
@[expose] public def lookupScopedCallFact (matchResult : CallMatcher) (key : Call) :
    List (List Claim) → Option Term
  | [] => none
  | facts :: rest =>
      match lookupCallFact matchResult key facts with
      | some value => some value
      | none => lookupScopedCallFact matchResult key rest

/-- Restricted syntax for the entries matched by `sr.return-fact` in
`Shen/shen/runtime.shen`. Only `returns` with all four fields is accepted;
other tags and malformed `returns` entries follow the source's skip clause. -/
public inductive SourceFactEntry where
  | returns : Call → Term → SourceFactEntry
  | otherTag : SourceFactEntry
  | malformedReturns : SourceFactEntry

/-- Restricted syntax for entries matched by `sr.scoped-fact`. Non-matching
context nodes are skipped. A singleton scoped tag with a non-list payload is
explicitly unsupported because `sr.return-fact` cannot safely consume it. -/
public inductive SourceContextEntry where
  | scopedReturnFacts : List SourceFactEntry → SourceContextEntry
  | otherContextNode : SourceContextEntry
  | malformedScopedReturnFacts : SourceContextEntry

  | unsupportedScopedPayload : SourceContextEntry

public inductive SourceScopedFactResult where
  | answer : Option Term → SourceScopedFactResult
  | unsupportedPayload : SourceScopedFactResult

public inductive SourceCallEvaluation where
  | evaluated : Evaluation Term → SourceCallEvaluation
  | unsupportedScopePayload : SourceCallEvaluation

public abbrev SourceOriginalEvaluator :=
  Call → List SourceContextEntry → Nat → SourceCallEvaluation

/-- Project structurally valid return entries into the existing call/value
claim representation; malformed source entries contribute no claim. -/
@[expose] public def SourceFactEntry.claims : List SourceFactEntry → List Claim
  | [] => []
  | .returns call value :: rest => (call, value) :: claims rest
  | _ :: rest => claims rest

/-- Interpret the exact entry order and matching clauses of `sr.return-fact`
over the restricted source syntax. -/
@[expose] public def sourceReturnFact (query : Call) : List SourceFactEntry → Option Term
  | [] => none
  | .returns candidate value :: rest =>
      if structuralCallMatcher query candidate then some value else sourceReturnFact query rest
  | _ :: rest => sourceReturnFact query rest

/-- Interpret `sr.scoped-fact`: skip nodes that fail the pattern, but stop at
the first well-formed scoped node even when its fact lookup returns missing. -/
@[expose] public def sourceScopedFact (query : Call) : List SourceContextEntry → SourceScopedFactResult
  | [] => .answer none
  | .scopedReturnFacts facts :: _ => .answer (sourceReturnFact query facts)
  | .unsupportedScopedPayload :: _ => .unsupportedPayload
  | _ :: rest => sourceScopedFact query rest

/-- Project at most the first well-formed source scope to the evaluator model.
This reflects the source clause's immediate return on the first matching
`scoped-return-facts` node, including a missing fact result. -/
@[expose] public def SourceContextEntry.claimScopes : List SourceContextEntry → List (List Claim)
  | [] => []
  | .scopedReturnFacts facts :: _ => [SourceFactEntry.claims facts]
  | .unsupportedScopedPayload :: _ => []
  | _ :: rest => claimScopes rest

@[expose] public def SourceContextEntry.supported : List SourceContextEntry → Bool
  | [] => true
  | .scopedReturnFacts _ :: _ => true
  | .unsupportedScopedPayload :: _ => false
  | _ :: rest => supported rest

/-- The restricted `sr.return-fact` interpreter agrees with exact matcher-based
claim lookup, including first-match ordering and malformed-entry skipping. -/
public theorem sourceReturnFact_eq_lookupCallFact (query : Call)
    (entries : List SourceFactEntry) :
    sourceReturnFact query entries =
      lookupCallFact structuralCallMatcher query (SourceFactEntry.claims entries) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases entry with
      | returns candidate value =>
          simp [sourceReturnFact, SourceFactEntry.claims, lookupCallFact, ih]
      | otherTag => simpa [sourceReturnFact, SourceFactEntry.claims] using ih
      | malformedReturns => simpa [sourceReturnFact, SourceFactEntry.claims] using ih

/-- On contexts with a list payload at the first matching tag, the restricted
source interpreter agrees with matcher lookup over its first-scope projection.
Ill-typed scoped payloads have a separate unsupported result. -/
public theorem sourceScopedFact_eq_lookupScopedCallFact (query : Call)
    (context : List SourceContextEntry)
    (supported : SourceContextEntry.supported context = true) :
    sourceScopedFact query context = .answer
      (lookupScopedCallFact structuralCallMatcher query (SourceContextEntry.claimScopes context)) := by
  induction context with
  | nil => rfl
  | cons entry rest ih =>
      cases entry with
      | scopedReturnFacts facts =>
          simp only [sourceScopedFact, SourceContextEntry.claimScopes,
            sourceReturnFact_eq_lookupCallFact, lookupScopedCallFact]
          cases lookupCallFact structuralCallMatcher query (SourceFactEntry.claims facts) <;> rfl
      | unsupportedScopedPayload => simp [SourceContextEntry.supported] at supported
      | otherContextNode => simpa [sourceScopedFact, SourceContextEntry.claimScopes,
          SourceContextEntry.supported] using ih (by simpa [SourceContextEntry.supported] using supported)
      | malformedScopedReturnFacts =>
          simpa [sourceScopedFact, SourceContextEntry.claimScopes,
            SourceContextEntry.supported] using ih (by simpa [SourceContextEntry.supported] using supported)

/-- Exact source excerpt for return-fact lookup, scoped lookup, facts injection,
the outer fuel guard, and call-fact authentication in `Shen/shen/runtime.shen`.
The host-side source test extracts these definitions from that file and checks
this excerpt; the theorem below kernel-checks its line-list identity. -/
@[expose] public def runtimeScopedLookupSourceLines : List String := [
  "(define sr.return-fact",
  "  Module Name Args [[returns Module Name Args Value] | _] -> [found Value]",
  "  Module Name Args [_ | More] -> (sr.return-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.scoped-fact",
  "  Module Name Args [[scoped-return-facts Facts] | _] ->",
  "    (sr.return-fact Module Name Args Facts)",
  "  Module Name Args [_ | More] -> (sr.scoped-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.eval-call-with-facts",
  "  Files Module Name Args Context Fuel Facts ->",
  "    (sr.eval-call-original Files Module Name Args",
  "      [[scoped-return-facts Facts] | Context] Fuel))",
  "",
  "(define sr.eval-call",
  "  Files Module Name Args Context Fuel ->",
  "    (if (<= Fuel 0) [blocked \"fuel-exhausted\"]",
  "      (sr.eval-call-fact (sr.scoped-fact Module Name Args Context)",
  "        Files Module Name Args Context Fuel)))",
  "",
  "(define sr.eval-call-fact",
  "  [found Value] _ \"Erlang.erlang\" \"++\" [_ _] _ _ -> [ok Value]",
  "  \\ A checked cases-erlang-order proof supplies the result of this total BIF.",
  "  [found Value] _ \"Erlang.erlang\" \"=<\" [_ _] _ _ -> [ok Value]",
  "  \\ Both outcomes are checked by cases-erlang-inequality.",
  "  [found Value] _ \"Erlang.erlang\" \"/=\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"=:=\" [_ _] _ _ -> [ok Value]",
  "  \\ These exact integer-operation returns were already proved in the",
  "  \\ lexically scoped return judgment; no certificate can supply them as",
  "  \\ assumptions. Preserve their actual results rather than re-evaluating",
  "  \\ symbolic operands.",
  "  [found Value] _ \"Erlang.erlang\" \"bsr\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"band\" [_ _] _ _ -> [ok Value]",
  "  [found Value] Files Module Name Args Context Fuel ->",
  "    (if (and (not (sr.runtime-builtin? Module Name (length Args)))",
  "             (sr.has-def? Files Module Name (length Args)))",
  "      [ok Value]",
  "      (sr.eval-call-original Files Module Name Args Context Fuel))",
  "  _ Files Module Name Args Context Fuel ->",
  "    (sr.eval-call-original Files Module Name Args Context Fuel))"
]

/-- Independent expected excerpt used to make the source identity explicit in
the kernel. Its bytes are also compared with the current production source by
`test/lynx/shen_source_test.exs`. -/
@[expose] public def expectedRuntimeScopedLookupSourceLines : List String := [
  "(define sr.return-fact",
  "  Module Name Args [[returns Module Name Args Value] | _] -> [found Value]",
  "  Module Name Args [_ | More] -> (sr.return-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.scoped-fact",
  "  Module Name Args [[scoped-return-facts Facts] | _] ->",
  "    (sr.return-fact Module Name Args Facts)",
  "  Module Name Args [_ | More] -> (sr.scoped-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.eval-call-with-facts",
  "  Files Module Name Args Context Fuel Facts ->",
  "    (sr.eval-call-original Files Module Name Args",
  "      [[scoped-return-facts Facts] | Context] Fuel))",
  "",
  "(define sr.eval-call",
  "  Files Module Name Args Context Fuel ->",
  "    (if (<= Fuel 0) [blocked \"fuel-exhausted\"]",
  "      (sr.eval-call-fact (sr.scoped-fact Module Name Args Context)",
  "        Files Module Name Args Context Fuel)))",
  "",
  "(define sr.eval-call-fact",
  "  [found Value] _ \"Erlang.erlang\" \"++\" [_ _] _ _ -> [ok Value]",
  "  \\ A checked cases-erlang-order proof supplies the result of this total BIF.",
  "  [found Value] _ \"Erlang.erlang\" \"=<\" [_ _] _ _ -> [ok Value]",
  "  \\ Both outcomes are checked by cases-erlang-inequality.",
  "  [found Value] _ \"Erlang.erlang\" \"/=\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"=:=\" [_ _] _ _ -> [ok Value]",
  "  \\ These exact integer-operation returns were already proved in the",
  "  \\ lexically scoped return judgment; no certificate can supply them as",
  "  \\ assumptions. Preserve their actual results rather than re-evaluating",
  "  \\ symbolic operands.",
  "  [found Value] _ \"Erlang.erlang\" \"bsr\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"band\" [_ _] _ _ -> [ok Value]",
  "  [found Value] Files Module Name Args Context Fuel ->",
  "    (if (and (not (sr.runtime-builtin? Module Name (length Args)))",
  "             (sr.has-def? Files Module Name (length Args)))",
  "      [ok Value]",
  "      (sr.eval-call-original Files Module Name Args Context Fuel))",
  "  _ Files Module Name Args Context Fuel ->",
  "    (sr.eval-call-original Files Module Name Args Context Fuel))"
]

@[expose] public def runtimeScopedLookupSource : String :=
  String.intercalate "\n" runtimeScopedLookupSourceLines

@[expose] public def expectedRuntimeScopedLookupSource : String :=
  String.intercalate "\n" expectedRuntimeScopedLookupSourceLines

public theorem runtimeScopedLookupSource_identity :
    runtimeScopedLookupSourceLines = expectedRuntimeScopedLookupSourceLines := rfl

/-- A one-token source mutation is distinguishable from the checked excerpt. -/
@[expose] public def mutatedRuntimeScopedLookupSourceLines : List String := [
  "(define sr.return-fact",
  "  Module Name Args [[returns Module Name Args Value] | _] -> [found Value]",
  "  Module Name Args [_ | More] -> (sr.return-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.scoped-fact",
  "  Module Name Args [[scoped-return-values Facts] | _] ->",
  "    (sr.return-fact Module Name Args Facts)",
  "  Module Name Args [_ | More] -> (sr.scoped-fact Module Name Args More)",
  "  _ _ _ [] -> missing)",
  "",
  "(define sr.eval-call-with-facts",
  "  Files Module Name Args Context Fuel Facts ->",
  "    (sr.eval-call-original Files Module Name Args",
  "      [[scoped-return-facts Facts] | Context] Fuel))",
  "",
  "(define sr.eval-call",
  "  Files Module Name Args Context Fuel ->",
  "    (if (<= Fuel 0) [blocked \"fuel-exhausted\"]",
  "      (sr.eval-call-fact (sr.scoped-fact Module Name Args Context)",
  "        Files Module Name Args Context Fuel)))",
  "",
  "(define sr.eval-call-fact",
  "  [found Value] _ \"Erlang.erlang\" \"++\" [_ _] _ _ -> [ok Value]",
  "  \\ A checked cases-erlang-order proof supplies the result of this total BIF.",
  "  [found Value] _ \"Erlang.erlang\" \"=<\" [_ _] _ _ -> [ok Value]",
  "  \\ Both outcomes are checked by cases-erlang-inequality.",
  "  [found Value] _ \"Erlang.erlang\" \"/=\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"=:=\" [_ _] _ _ -> [ok Value]",
  "  \\ These exact integer-operation returns were already proved in the",
  "  \\ lexically scoped return judgment; no certificate can supply them as",
  "  \\ assumptions. Preserve their actual results rather than re-evaluating",
  "  \\ symbolic operands.",
  "  [found Value] _ \"Erlang.erlang\" \"bsr\" [_ _] _ _ -> [ok Value]",
  "  [found Value] _ \"Erlang.erlang\" \"band\" [_ _] _ _ -> [ok Value]",
  "  [found Value] Files Module Name Args Context Fuel ->",
  "    (if (and (not (sr.runtime-builtin? Module Name (length Args)))",
  "             (sr.has-def? Files Module Name (length Args)))",
  "      [ok Value]",
  "      (sr.eval-call-original Files Module Name Args Context Fuel))",
  "  _ Files Module Name Args Context Fuel ->",
  "    (sr.eval-call-original Files Module Name Args Context Fuel))"
]

public theorem runtimeScopedLookupSource_rejects_mutation :
    runtimeScopedLookupSourceLines ≠ mutatedRuntimeScopedLookupSourceLines := by
  decide

/-- `eval-call-fact` may replace a source-defined call with its authenticated
fact. The Boolean says that runtime classification has already established a
non-builtin source definition. Erlang list append, term order, and equality tests are
the builtin special cases. -/
@[expose] public def factOverrideAllowed (key : Call) (isSourceDefinition : Bool) : Bool :=
  if isSourceDefinition then true else
    match key.moduleName, key.functionName, key.arguments with
    | "Erlang.erlang", "++", [_, _] => true
    | "Erlang.erlang", "=<", [_, _] => true
    | "Erlang.erlang", "/=", [_, _] => true
    | "Erlang.erlang", "=:=", [_, _] => true
    | "Erlang.erlang", "bsr", [_, _] => true
    | "Erlang.erlang", "band", [_, _] => true
    | _, _, _ => false

/-- The exact authentication test in `sr.eval-call-fact`: a found fact is
accepted for the listed builtins, or for a non-builtin call with an
actual source definition at the requested arity. -/
@[expose] public def sourceFactOverrideAllowed (key : Call)
    (isRuntimeBuiltin hasSourceDefinition : Bool) : Bool :=
  factOverrideAllowed key (!isRuntimeBuiltin && hasSourceDefinition)

public theorem sourceFactOverrideAllowed_eq_factOverrideAllowed (key : Call)
    (isRuntimeBuiltin hasSourceDefinition : Bool) :
    sourceFactOverrideAllowed key isRuntimeBuiltin hasSourceDefinition =
    factOverrideAllowed key (!isRuntimeBuiltin && hasSourceDefinition) := by
  rfl

/-- Match the actual source-definition key used by `sr.has-def?`; argument
values do not participate, only module, function name and arity. -/
@[expose] public def sourceHasDefinition (key : Call)
    (definitions : List SourceDefinition) : Bool :=
  definitions.any fun definition =>
    decide (definition.moduleName = key.moduleName) &&
      decide (definition.functionName = key.functionName) &&
      decide (definition.arity = key.arguments.length)

/-- Apply a found runtime fact only after the exact source guard. Missing or
unauthorized facts follow the original evaluator path. -/
@[expose] public def sourceEvalCallFact (evaluate : Call → Evaluation Term)
    (key : Call) (result : Option Term)
    (isRuntimeBuiltin hasSourceDefinition : Bool) : Evaluation Term :=
  match result with
  | some value =>
      if sourceFactOverrideAllowed key isRuntimeBuiltin hasSourceDefinition then
        .returned value
      else evaluate key
  | none => evaluate key

@[expose] public def sourceEvalCallFactFromDefinitions (evaluate : Call → Evaluation Term)
    (key : Call) (result : Option Term) (isRuntimeBuiltin : Bool)
    (definitions : List SourceDefinition) : Evaluation Term :=
  sourceEvalCallFact evaluate key result isRuntimeBuiltin
    (sourceHasDefinition key definitions)

/-- The original evaluator has its own fuel guard and receives the lexical
fact context. This is the path used by `sr.eval-call-fact` on fallback and by
`sr.eval-call-with-facts` for the outer call. -/
@[expose] public def sourceEvalCallOriginal (evaluate : SourceOriginalEvaluator)
    (key : Call) (context : List SourceContextEntry) (fuel : Nat) : SourceCallEvaluation :=
  if fuel == 0 then .evaluated (.blocked "fuel-exhausted") else evaluate key context fuel

@[expose] public def sourceEvalCallFactInContext (evaluate : SourceOriginalEvaluator)
    (key : Call) (result : Option Term)
    (isRuntimeBuiltin : Bool) (definitions : List SourceDefinition)
    (context : List SourceContextEntry) (fuel : Nat) : SourceCallEvaluation :=
  match result with
  | some value =>
      if sourceFactOverrideAllowed key isRuntimeBuiltin (sourceHasDefinition key definitions) then
        .evaluated (.returned value)
      else sourceEvalCallOriginal evaluate key context fuel
  | none => sourceEvalCallOriginal evaluate key context fuel

/-- Restricted source-level call flow. Fuel exhaustion precedes scope lookup;
ill-typed matching scope payloads remain explicitly unsupported. -/
@[expose] public def sourceEvalCall (evaluate : SourceOriginalEvaluator)
    (key : Call) (isRuntimeBuiltin : Bool) (definitions : List SourceDefinition)
    (context : List SourceContextEntry) (fuel : Nat) : SourceCallEvaluation :=
  if fuel == 0 then .evaluated (.blocked "fuel-exhausted")
  else
    match sourceScopedFact key context with
    | .unsupportedPayload => .unsupportedScopePayload
    | .answer result =>
        sourceEvalCallFactInContext evaluate key result isRuntimeBuiltin
          definitions context fuel

/-- `sr.eval-call-with-facts` prepends the supplied fact list as the first
scoped context node before entering the ordinary fuel-checked call path. -/
@[expose] public def sourceEvalCallWithFacts (evaluate : SourceOriginalEvaluator)
    (key : Call) (context : List SourceContextEntry) (fuel : Nat)
    (facts : List SourceFactEntry) : SourceCallEvaluation :=
  sourceEvalCallOriginal evaluate key (.scopedReturnFacts facts :: context) fuel

public theorem sourceEvalCall_zero_fuel (evaluate : SourceOriginalEvaluator)
    (key : Call) (isRuntimeBuiltin : Bool) (definitions : List SourceDefinition)
    (context : List SourceContextEntry) :
    sourceEvalCall evaluate key isRuntimeBuiltin definitions context 0 =
      .evaluated (.blocked "fuel-exhausted") := by
  rfl

@[expose] public def applicableScopedFact (matchResult : CallMatcher) (key : Call)
    (isSourceDefinition : Bool)
    (scopes : List (List Claim)) : Option Term :=
  if factOverrideAllowed key isSourceDefinition then lookupScopedCallFact matchResult key scopes else none

/-- The fact-aware evaluator either uses the first applicable exact fact or
falls back to ordinary evaluation of that same resolved call. -/
@[expose] public def evalCallFact (matchResult : CallMatcher) (evaluate : Call → Evaluation Term)
    (key : Call) (isSourceDefinition : Bool) (scopes : List (List Claim)) : Evaluation Term :=
  match applicableScopedFact matchResult key isSourceDefinition scopes with
  | some value => .returned value
  | none => evaluate key

/-- Any fact returned by list lookup originated in that list at the exact
resolved call key. -/
public theorem lookupCallFact_origin {matchResult : CallMatcher} {key : Call}
    {facts : List Claim} {value : Term}
    (found : lookupCallFact matchResult key facts = some value) :
    ∃ candidate, (candidate, value) ∈ facts ∧ matchResult key candidate = true := by
  induction facts with
  | nil => simp [lookupCallFact] at found
  | cons fact rest ih =>
      rcases fact with ⟨candidate, result⟩
      by_cases same : matchResult key candidate = true
      · simp [lookupCallFact, same] at found
        cases found
        exact ⟨candidate, List.mem_cons_self, same⟩
      · simp [lookupCallFact, same] at found
        obtain ⟨source, member, matched⟩ := ih found
        exact ⟨source, List.mem_cons_of_mem _ member, matched⟩

/-- Lookup returns the first matching fact in list order. Every preceding fact
has a different call identity according to the supplied exact matcher. -/
public theorem lookupCallFact_first {matchResult : CallMatcher} {key : Call}
    {facts : List Claim} {value : Term}
    (found : lookupCallFact matchResult key facts = some value) :
    ∃ before after candidate,
      facts = before ++ (candidate, value) :: after ∧
      matchResult key candidate = true ∧
      ∀ earlier ∈ before, matchResult key earlier.1 = false := by
  induction facts with
  | nil => simp [lookupCallFact] at found
  | cons fact rest ih =>
      rcases fact with ⟨candidate, result⟩
      by_cases same : matchResult key candidate = true
      · simp [lookupCallFact, same] at found
        cases found
        refine ⟨[], rest, candidate, ?_, same, ?_⟩
        · simp
        · intro earlier member
          simp at member
      · simp [lookupCallFact, same] at found
        obtain ⟨before, after, selected, listEq, selectedMatches, previousDiffer⟩ := ih found
        refine ⟨(candidate, result) :: before, after, selected, ?_, selectedMatches, ?_⟩
        · simp [listEq]
        · intro earlier member
          simp only [List.mem_cons] at member
          rcases member with sameHead | inBefore
          · cases sameHead
            cases matcherResult : matchResult key candidate with
            | false => rfl
            | true => exact False.elim (same matcherResult)
          · exact previousDiffer earlier inBefore

/-- A scoped lookup's result comes from an exact matching fact in one of the
searched scopes. Earlier matching facts shadow later ones. -/
public theorem lookupScopedCallFact_origin {matchResult : CallMatcher} {key : Call}
    {scopes : List (List Claim)} {value : Term}
    (found : lookupScopedCallFact matchResult key scopes = some value) :
    ∃ facts candidate, facts ∈ scopes ∧ (candidate, value) ∈ facts ∧
      matchResult key candidate = true := by
  induction scopes with
  | nil => simp [lookupScopedCallFact] at found
  | cons facts rest ih =>
      simp only [lookupScopedCallFact] at found
      cases localFact : lookupCallFact matchResult key facts with
      | none =>
          simp [localFact] at found
          obtain ⟨source, candidate, inRest, member, matched⟩ := ih found
          exact ⟨source, candidate, List.mem_cons_of_mem _ inRest, member, matched⟩
      | some localValue =>
          simp [localFact] at found
          cases found
          obtain ⟨candidate, member, matched⟩ := lookupCallFact_origin localFact
          exact ⟨facts, candidate, List.mem_cons_self, member, matched⟩

/-- Scoped lookup selects the first scope that contains a matching fact; all
earlier fact scopes miss the call. -/
public theorem lookupScopedCallFact_first {matchResult : CallMatcher} {key : Call}
    {scopes : List (List Claim)} {value : Term}
    (found : lookupScopedCallFact matchResult key scopes = some value) :
    ∃ before facts after,
      scopes = before ++ facts :: after ∧
      lookupCallFact matchResult key facts = some value ∧
      ∀ earlier ∈ before, lookupCallFact matchResult key earlier = none := by
  induction scopes with
  | nil => simp [lookupScopedCallFact] at found
  | cons facts rest ih =>
      cases localFact : lookupCallFact matchResult key facts with
      | none =>
          simp [lookupScopedCallFact, localFact] at found
          obtain ⟨before, selectedFacts, after, listEq, selected, previousMisses⟩ := ih found
          refine ⟨facts :: before, selectedFacts, after, ?_, selected,
            ?_⟩
          · simp [listEq]
          · intro earlier member
            simp only [List.mem_cons] at member
            rcases member with sameHead | inBefore
            · cases sameHead
              exact localFact
            · exact previousMisses earlier inBefore
      | some localValue =>
          simp [lookupScopedCallFact, localFact] at found
          cases found
          exact ⟨[], facts, rest, by simp, localFact, by
            intro earlier member
            simp at member⟩

/-- If every stored fact is an authenticated successful evaluation and ordinary
evaluation is sound for the application semantics, fact substitution preserves
that same semantics. -/
public theorem evalCallFact_sound {evaluate : Call → Evaluation Term}
    {interprets : Call → Term → Prop} {key : Call} {isSourceDefinition : Bool}
    {scopes : List (List Claim)} {value : Term} {matchResult : CallMatcher}
    (matchesSound : ∀ query candidate, matchResult query candidate = true → candidate = query)
    (factsAuthenticated : ∀ facts ∈ scopes, ∀ claim ∈ facts,
      evaluate claim.1 = .returned claim.2)
    (evaluationSound : ∀ call result, evaluate call = .returned result → interprets call result)
    (returned : evalCallFact matchResult evaluate key isSourceDefinition scopes = .returned value) :
    interprets key value := by
  cases factResult : applicableScopedFact matchResult key isSourceDefinition scopes with
  | none =>
      simp [evalCallFact, factResult] at returned
      exact evaluationSound key value returned
  | some factValue =>
      have valueEq : factValue = value := by
        simpa [evalCallFact, factResult] using returned
      subst value
      have scopedResult : lookupScopedCallFact matchResult key scopes = some factValue := by
        unfold applicableScopedFact at factResult
        by_cases allowed : factOverrideAllowed key isSourceDefinition = true
        · simp [allowed] at factResult
          exact factResult
        · simp [allowed] at factResult
      obtain ⟨facts, candidate, factsIn, claimIn, matched⟩ :=
        lookupScopedCallFact_origin scopedResult
      have exactCall := matchesSound key candidate matched
      subst candidate
      exact evaluationSound key factValue
        (factsAuthenticated facts factsIn (key, factValue) claimIn)

/-- A fact becomes a hypothesis only when its complete call identity and
returned term occur in the current lexical fact list. -/
public theorem fact_hypothesis {evaluate : Call → Evaluation Term}
    {facts : List Claim} {claim : Claim} (member : claim ∈ facts) :
    ReturnJudgment (Evaluates evaluate) (factsContext facts) (.returns claim) := by
  apply ReturnProof.hypothesis
  exact List.mem_map.mpr ⟨claim, member, rfl⟩

/-- The validity of each listed exact call result supplies the semantic
assumptions for exactly the generated fact context. -/
public theorem facts_context_sound {returns : Claim → Prop}
    {facts : List Claim}
    (valid : ∀ claim ∈ facts, returns claim) :
    ∀ premise ∈ factsContext facts, premise.Holds returns := by
  intro premise member
  rcases List.mem_map.mp member with ⟨claim, claimIn, rfl⟩
  exact valid claim claimIn

/-- Implication application combines proofs only when both judgments share the
same lexical context. -/
public theorem apply_exact_call {evaluate : Claim → Prop}
    {context : List (ReturnGoal Claim)} {premise conclusion : Claim}
    (function : ReturnJudgment evaluate context
      (.implies (.returns premise) (.returns conclusion)))
    (argument : ReturnJudgment evaluate context (.returns premise)) :
    ReturnJudgment evaluate context (.returns conclusion) :=
  .apply function argument

/-- Existential elimination keeps the witness fact inside the branch context.
The conclusion is checked in the unchanged outer context, so the branch witness
cannot escape. -/
public theorem eliminate_scoped_witness {evaluate : Claim → Prop}
    {context : List (ReturnGoal Claim)} {witnessBody : Term → ReturnGoal Claim}
    {goal : ReturnGoal Claim}
    (witness : ReturnJudgment evaluate context (.someTerm witnessBody))
    (branch : ∀ value, ReturnJudgment evaluate
      (witnessBody value :: context) goal) :
    ReturnJudgment evaluate context goal :=
  .someTermElim witness branch

/-- Soundness of this call-valued proof fragment under an explicit evaluator
soundness assumption and assumptions for the current lexical context. -/
public theorem ReturnJudgment.sound {evaluate : Claim → Prop}
    {returns : Claim → Prop} {context : List (ReturnGoal Claim)}
    {goal : ReturnGoal Claim}
    (proof : ReturnJudgment evaluate context goal)
    (evaluationSound : ∀ claim, evaluate claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    goal.Holds returns :=
  ReturnProof.sound proof evaluationSound assumptions

/-- The scoped existential rule is semantically valid: the witness is used to
prove the body locally, while no witness assumption is available to `goal`. -/
public theorem eliminate_scoped_witness_sound {evaluate : Claim → Prop}
    {returns : Claim → Prop} {context : List (ReturnGoal Claim)}
    {witnessBody : Term → ReturnGoal Claim} {goal : ReturnGoal Claim}
    (witness : ReturnJudgment evaluate context (.someTerm witnessBody))
    (branch : ∀ value, ReturnJudgment evaluate
      (witnessBody value :: context) goal)
    (evaluationSound : ∀ claim, evaluate claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    goal.Holds returns := by
  exact (eliminate_scoped_witness witness branch).sound evaluationSound assumptions

/-- Typed leaves of a return claim. An ordinary Erlang value needs no
normalization, while an integer expression carries its integer denotation. -/
public inductive ReturnValue where
  | term (value : Term)
  | integer (expression : IntegerExpression)
  | cons (head tail : ReturnValue)

@[expose] public def ReturnValue.denote (integers : String → Int) : ReturnValue → Term
  | .term value => value
  | .integer expression => .integer (expression.denote integers)
  | .cons head tail => .cons (head.denote integers) (tail.denote integers)

@[expose] public def ReturnValue.normalize : ReturnValue → ReturnValue
  | .term value => .term value
  | .integer expression => .integer expression.normalize
  | .cons head tail => .cons head.normalize tail.normalize

public theorem ReturnValue.normalize_sound (integers : String → Int) (value : ReturnValue) :
    value.normalize.denote integers = value.denote integers := by
  induction value <;> simp [normalize, denote, IntegerExpression.normalize_sound, *]

/-- Normalizing a fully instantiated return claim preserves the resolved call
and every exact argument and result term. -/
public theorem normalize_return_claim (integers : String → Int) (moduleName functionName : String)
    (arguments : List ReturnValue) (result : ReturnValue) :
    ((⟨moduleName, functionName, arguments.map fun value => value.normalize.denote integers⟩,
      result.normalize.denote integers) : Claim) =
    (⟨moduleName, functionName, arguments.map fun value => value.denote integers⟩,
      result.denote integers) := by
  simp only [ReturnValue.normalize_sound]

end Lynx.Shen.ScopedReturnFacts
