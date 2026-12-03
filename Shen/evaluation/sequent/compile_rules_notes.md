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

For the host cases, emit the source to a temporary file, then load it and
`compile_rules_cases.shen` with the Shen/JIT 0.13 / kernel 43.7 pinned in
`Shen/toolchains.json`. The cases cover explicit contexts, introduction,
failed assumptions, malformed formulae and malformed proof shapes. They are
not a comparison with the separate trusted host datatype experiment and do
not establish native-slice behavior.
