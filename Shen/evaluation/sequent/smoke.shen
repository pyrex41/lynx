\\ Run in a fresh Shen/JIT 0.13 image from the repository root:
\\ Shen/.tools/shen-jit/build/shen-jit eval -l Shen/evaluation/sequent/smoke.shen
(load "Shen/evaluation/sequent/judgments.shen")
(include [seq.judgments])

(define seq.test
  Expression Type Expected ->
    (let Actual (shen.typecheck Expression Type)
      (if (= (not (= Actual false)) Expected)
          true
          (error "sequent smoke: ~S as ~S: expected ~S, got ~S"
                 Expression Type Expected Actual))))

(seq.test [intro hyp] [seq.proves [] [implies p p]] true)
(seq.test hyp [seq.proves [] p] false)
(seq.test hyp [seq.proves [p] p] true)
(seq.test [intro [both hyp hyp]]
          [seq.proves [] [implies p [and p p]]] true)
(seq.test [intro [left q hyp]]
          [seq.proves [] [implies [and p q] p]] true)
(seq.test [intro [right p hyp]]
          [seq.proves [] [implies [and p q] q]] true)
(seq.test [intro hyp] [seq.proves [] [implies p q]] false)
(output "sequent propositional smoke passed~%")
