# Restricted rule-table experiment

`compile_rules.py` contains one table for assumption, implication introduction,
and conjunction introduction. Run it without arguments to print Shen source,
or pass a JSON table of the same form. It validates the entire table before
writing source. The generated `seq.check` takes an explicit context, goal and
proof. For example:

```shen
(seq.check [] [imp [atom p] [atom p]] [imp-intro [assume]])
```

It emits ordinary recursive definitions, without runtime `eval`, dynamic
datatype registration, or a parser. Formulae and contexts are checked before
the proof is traversed. Rule patterns bind distinct formula variables;
premises can use the same context or extend it with a bound formula, and must
consume each bound subproof exactly once. Only membership guards are supported.
This is a deliberately restricted proof-of-concept, not a proof of the
compiler's correctness or a trusted validator of arbitrary rule tables:
changing the table changes the relation accepted.

Run the static tests with:

```sh
python3 -m unittest discover -s Shen/evaluation/sequent -p test_compile_rules.py
```

The same cases passed on pinned Shen/JIT 0.13 and in a Yggdrasil native
image (1,866,896 bytes). The native manifest reported `needs-eval=false`
and `cannot-reach=eval`. Reproduce from the repository root:

```sh
root=$PWD
jit="$root/Shen/.tools/shen-jit"
ygg="$root/Shen/.tools/yggdrasil"
probe=$(mktemp -d)
mkdir "$probe/slice"
python3 Shen/evaluation/sequent/compile_rules.py > "$probe/probe.shen"
cat Shen/evaluation/sequent/compile_rules_cases.shen >> "$probe/probe.shen"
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

The cases cover explicit contexts, introduction, failed assumptions,
malformed formulas and malformed proof shapes. This checks the generated
fragment on both targets; it does not yet compare it with the host
`datatype` judgments or establish correspondence with the Lean model.
