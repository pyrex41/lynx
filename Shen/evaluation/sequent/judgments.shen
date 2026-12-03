\\ Experimental propositional fragment only. This is NOT a safe public
\\ certificate checker: shen.typecheck also consults other included datatypes
\\ and built-in rules. A caller must not pass untrusted expressions to it.
\\ Formulae and contexts are indices, not executable definitions.
(datatype seq.judgments
  if (element? Goal Context)
  ______________________________
  hyp : (seq.proves Context Goal);

  Proof : (seq.proves [A | Context] B);
  __________________________________________
  (intro Proof) : (seq.proves Context (implies A B));

  P : (seq.proves Context A);
  Q : (seq.proves Context B);
  _____________________________________________
  (both P Q) : (seq.proves Context (and A B));

  P : (seq.proves Context (and A B));
  ____________________________________
  (left B P) : (seq.proves Context A);

  P : (seq.proves Context (and A B));
  ____________________________________
  (right A P) : (seq.proves Context B);)
