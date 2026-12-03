# Restricted rule-table experiment

`compile_rules.py` contains one table for assumption, implication introduction,
conjunction introduction, and context traversal. Run it without arguments to print Shen source,
or pass a JSON table of the same form. It validates the entire table before
writing source. The generated `seqgen.check` takes an explicit context, goal and
proof. For example:

```shen
(seqgen.check [] [implies 1 1] [intro hyp])
```

It emits ordinary recursive definitions, without runtime `eval`, dynamic
datatype registration, or a parser. Formulae and contexts are checked before
the proof is traversed. Rule patterns bind distinct formula variables;
premises can use the same context, its tail (with a nonempty guard), or extend
it with a bound formula, and must consume each bound subproof exactly once.
Only head-equality and nonempty guards are supported.
The model verifies inference and positional elaboration for these rules.
Changing the rule table changes the accepted relation; the model does not
verify Python code generation or Shen execution.

Run the static tests with:

```sh
python3 -m unittest discover -s Shen/evaluation/sequent -p test_compile_rules.py
```

Run the cases on pinned Shen/JIT 0.13 and verify the eval-free Yggdrasil
manifest from the repository root:

```sh
root=$PWD
jit="$root/Shen/.tools/shen-jit"
ygg="$root/Shen/.tools/yggdrasil"
probe=$(mktemp -d)
mkdir "$probe/slice"
python3 Shen/evaluation/sequent/compile_rules.py > "$probe/probe.shen"
cat Shen/evaluation/sequent/compile_rules_cases.shen >> "$probe/probe.shen"
cat Shen/evaluation/sequent/grammar.shen \
    Shen/evaluation/sequent/grammar_checker_cases.shen >> "$probe/probe.shen"
"$jit/build/shen-jit" eval -e "(load \"$probe/probe.shen\")"
(
  cd "$ygg"
  "$jit/build/shen-jit" eval -q -l yggdrasil.shen \
    -e "(yggdrasil.shake [\"$probe/probe.shen\"] \"$probe/slice\")"
  grep -x 'needs-eval=false' "$probe/slice/yggdrasil.manifest.txt"
  grep -x 'cannot-reach=eval' "$probe/slice/yggdrasil.manifest.txt"
  SHEN_JIT="$jit" bash builders/jit/build.sh "$probe/slice" "$probe/checker"
  "$probe/checker"
)
```

The cases cover explicit contexts, introduction, failed assumptions and
malformed formulas or proofs. They also exercise the combined path from
certificate text through Shen-YACC to the generated checker.
`compile_rules_differential.py` emits a
finite cross-product of closed ground goals and overlapping certificates.
Load the host `judgments.shen` and generated rules first, then the emitted
program; it compares each result and aborts at the first mismatch. Host
eliminators are outside this experiment's fragment.

Against `judgments.shen` at `8fe0627`, Shen/JIT 0.13 / kernel 43.7 agreed
on all 234 generated closed pairs (5 accepted). This bounded sample does
not establish full parity, and does not compare open contexts against the
host's closed-only `seq.check` interface. It also does not establish
correspondence with the Lean model.

To compare the two outputs of the same rule table, from the repository root:

```sh
probe=$(mktemp -d)
python3 Shen/evaluation/sequent/compile_rules.py > "$probe/runtime.shen"
python3 Shen/evaluation/sequent/compile_rules.py --datatype > "$probe/host.shen"
python3 Shen/evaluation/sequent/compile_rules_differential.py --generated-host > "$probe/diff.shen"
Shen/.tools/shen-jit/build/shen-jit eval \
  -l "$probe/runtime.shen" -l "$probe/host.shen" -l "$probe/diff.shen"
```

On the pinned host the generated `datatype` and runtime checker agree on
all 234 closed pairs and all nine explicit-context cases.
