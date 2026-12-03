(cases-list "list" "head" "tail" (apply-returns-checked (("Erlang.rand" "shuffle_init_bitstream" 2) ("Erlang.rand" "shuffle_init_bitstream" 4) ("Erlang.erlang" "bsr" 2) ("Erlang.erlang" "band" 2)) (("Erlang.rand" "seed_s" 2) ("Erlang.rand" "shuffle_s" 2)) (intro (exists-elim (exists "h0" (exists "r0" (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "h0") (ev-var "r0")))) (returns "Erlang.rand" "shuffle_s" ((ev-nil) (ev-tuple ((ev-var "h0") (ev-var "r0")))) (ev-var "shuffle-result")))))) "handler" (required-bind-pair "seed-pair" 1 (returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" ((ev-nil) (ev-var "alg") (ev-var "seed")) (ev-atom "true")) (hypothesis)) (exists-elim (exists "r0" (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r0")))) (returns "Erlang.rand" "shuffle_s" ((ev-nil) (ev-tuple ((ev-var "handler") (ev-var "r0")))) (ev-var "shuffle-result"))))) "r" (hypothesis) (exists-elim (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (returns "Erlang.rand" "shuffle_s" ((ev-nil) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-result")))) "shuffle-output" (hypothesis) (exists-elim (exists "initial" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "initial"))) "out" (required-call (returns "Erlang.rand" "shuffle_s" ((ev-nil) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-output")) (and-right (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (hypothesis))) (exists-elim (exists "bound-next" (exists "bound-shift" (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "bound-next") (ev-var "bound-shift") (ev-var "bound-mask")) (ev-var "out"))))) "next" (required-tail-branches (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "out")) (hypothesis)) (exists-elim (exists "bound-shift" (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "bound-shift") (ev-var "bound-mask")) (ev-var "out")))) "shift" (hypothesis) (exists-elim (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "bound-mask")) (ev-var "out"))) "mask0" (hypothesis) (exists-elim (exists "mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "mask"))))))) "masked" (apply (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out")) (intro (exists-elim
            (exists "m1" (exists "m2" (and
              (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "m1"))
              (returns "Erlang.erlang" "band" ((ev-var "m1") (ev-int "288230376151711743")) (ev-var "m2")))))
            "shifted"
            (required-bind
              (returns "Erlang.rand" "shuffle_init_bitstream"
                ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
              (hypothesis))
            (exists-elim
              (exists "m2" (and
                (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted"))
                (returns "Erlang.erlang" "band" ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "m2"))))
              "masked" (hypothesis)
              (exists-intro (ev-var "masked")
                (with-fact
                  (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted"))
                  (and-left (returns "Erlang.erlang" "band"
                    ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "masked")) (hypothesis))
                  (with-fact
                    (returns "Erlang.erlang" "band"
                      ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "masked"))
                    (and-right (returns "Erlang.erlang" "bsr"
                      ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted")) (hypothesis))
                    (evaluate))))))) (hypothesis)) (with-fact (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (and-left (returns "Erlang.rand" "shuffle_s" ((ev-nil) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-output")) (hypothesis)) (with-fact (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))) (apply (and (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "out")) (and (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out")) (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))))) (intro
            (exists-init4-equal
              (exists "w" (and
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "w"))
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "handler")) (ev-var "w"))))
              "fresh-value"
              (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))
              ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
              (returns "Erlang.rand" "shuffle_init_bitstream"
                ((ev-var "r") (ev-var "handler")) (ev-var "fresh-value"))
              (exists-intro (ev-var "out")
                (and-intro
                  (and-left
                    (returns "Erlang.rand" "shuffle_init_bitstream"
                      ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
                      (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                        (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked"))))))
                    (and-right
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "handler")) (ev-var "out"))
                      (hypothesis)))
                  (and-left
                    (and
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
                        (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                          (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))))
                    (hypothesis))))
              (and-right
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
                (and-right
                  (returns "Erlang.rand" "shuffle_init_bitstream"
                    ((ev-var "r") (ev-var "handler")) (ev-var "out"))
                  (hypothesis)))
              (and-left
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "handler")) (ev-var "fresh-value"))
                (hypothesis))
              (and-right
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "fresh-value"))
                (hypothesis)))) (and-intro (hypothesis) (and-intro (hypothesis) (hypothesis)))) (evaluate))))))))))))) (cases-list "tail" "second" "rest" (apply-returns-checked (("Erlang.rand" "shuffle_init_bitstream" 2) ("Erlang.rand" "shuffle_init_bitstream" 4) ("Erlang.erlang" "bsr" 2) ("Erlang.erlang" "band" 2)) (("Erlang.rand" "seed_s" 2) ("Erlang.rand" "shuffle_s" 2)) (intro (exists-elim (exists "h0" (exists "r0" (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "h0") (ev-var "r0")))) (returns "Erlang.rand" "shuffle_s" ((ev-cons (ev-var "head") (ev-nil)) (ev-tuple ((ev-var "h0") (ev-var "r0")))) (ev-var "shuffle-result")))))) "handler" (required-bind-pair "seed-pair" 1 (returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" ((ev-cons (ev-var "head") (ev-nil)) (ev-var "alg") (ev-var "seed")) (ev-atom "true")) (hypothesis)) (exists-elim (exists "r0" (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r0")))) (returns "Erlang.rand" "shuffle_s" ((ev-cons (ev-var "head") (ev-nil)) (ev-tuple ((ev-var "handler") (ev-var "r0")))) (ev-var "shuffle-result"))))) "r" (hypothesis) (exists-elim (exists "shuffle-result" (and (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (returns "Erlang.rand" "shuffle_s" ((ev-cons (ev-var "head") (ev-nil)) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-result")))) "shuffle-output" (hypothesis) (exists-elim (exists "initial" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "initial"))) "out" (required-call (returns "Erlang.rand" "shuffle_s" ((ev-cons (ev-var "head") (ev-nil)) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-output")) (and-right (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (hypothesis))) (exists-elim (exists "bound-next" (exists "bound-shift" (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "bound-next") (ev-var "bound-shift") (ev-var "bound-mask")) (ev-var "out"))))) "next" (required-tail-branches (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "out")) (hypothesis)) (exists-elim (exists "bound-shift" (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "bound-shift") (ev-var "bound-mask")) (ev-var "out")))) "shift" (hypothesis) (exists-elim (exists "bound-mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "bound-mask")) (ev-var "out"))) "mask0" (hypothesis) (exists-elim (exists "mask" (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "mask"))))))) "masked" (apply (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out")) (intro (exists-elim
            (exists "m1" (exists "m2" (and
              (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "m1"))
              (returns "Erlang.erlang" "band" ((ev-var "m1") (ev-int "288230376151711743")) (ev-var "m2")))))
            "shifted"
            (required-bind
              (returns "Erlang.rand" "shuffle_init_bitstream"
                ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
              (hypothesis))
            (exists-elim
              (exists "m2" (and
                (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted"))
                (returns "Erlang.erlang" "band" ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "m2"))))
              "masked" (hypothesis)
              (exists-intro (ev-var "masked")
                (with-fact
                  (returns "Erlang.erlang" "bsr" ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted"))
                  (and-left (returns "Erlang.erlang" "band"
                    ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "masked")) (hypothesis))
                  (with-fact
                    (returns "Erlang.erlang" "band"
                      ((ev-var "shifted") (ev-int "288230376151711743")) (ev-var "masked"))
                    (and-right (returns "Erlang.erlang" "bsr"
                      ((ev-var "mask0") (ev-var "shift")) (ev-var "shifted")) (hypothesis))
                    (evaluate))))))) (hypothesis)) (with-fact (returns "Erlang.rand" "seed_s" ((ev-var "alg") (ev-var "seed")) (ev-tuple ((ev-var "handler") (ev-var "r")))) (and-left (returns "Erlang.rand" "shuffle_s" ((ev-cons (ev-var "head") (ev-nil)) (ev-tuple ((ev-var "handler") (ev-var "r")))) (ev-var "shuffle-output")) (hypothesis)) (with-fact (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))) (apply (and (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "handler")) (ev-var "out")) (and (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out")) (returns "Erlang.rand" "shuffle_init_bitstream" ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-cons (ev-int "1") (ev-cons (ev-var "r") (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))))) (intro
            (exists-init4-equal
              (exists "w" (and
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "w"))
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "handler")) (ev-var "w"))))
              "fresh-value"
              (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))
              ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
              (returns "Erlang.rand" "shuffle_init_bitstream"
                ((ev-var "r") (ev-var "handler")) (ev-var "fresh-value"))
              (exists-intro (ev-var "out")
                (and-intro
                  (and-left
                    (returns "Erlang.rand" "shuffle_init_bitstream"
                      ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
                      (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                        (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked"))))))
                    (and-right
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "handler")) (ev-var "out"))
                      (hypothesis)))
                  (and-left
                    (and
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
                      (returns "Erlang.rand" "shuffle_init_bitstream"
                        ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0"))
                        (ev-cons (ev-int "1") (ev-cons (ev-var "r")
                          (ev-tuple ((ev-var "next") (ev-var "shift") (ev-var "masked")))))))
                    (hypothesis))))
              (and-right
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "out"))
                (and-right
                  (returns "Erlang.rand" "shuffle_init_bitstream"
                    ((ev-var "r") (ev-var "handler")) (ev-var "out"))
                  (hypothesis)))
              (and-left
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "handler")) (ev-var "fresh-value"))
                (hypothesis))
              (and-right
                (returns "Erlang.rand" "shuffle_init_bitstream"
                  ((ev-var "r") (ev-var "next") (ev-var "shift") (ev-var "mask0")) (ev-var "fresh-value"))
                (hypothesis)))) (and-intro (hypothesis) (and-intro (hypothesis) (hypothesis)))) (evaluate))))))))))))) (apply-returns-checked (("Elixir.RandProofsTest" "at_most_one" 1)) () (intro (apply (returns "Elixir.RandProofsTest" "at_most_one" ((ev-cons (ev-var "head") (ev-cons (ev-var "second") (ev-var "rest")))) (ev-atom "true")) (vacuous) (andalso-part "right" (returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" ((ev-cons (ev-var "head") (ev-cons (ev-var "second") (ev-var "rest"))) (ev-var "alg") (ev-var "seed")) (ev-atom "true")) (hypothesis))))) (apply-returns-checked (("Elixir.RandProofsTest" "at_most_one" 1)) () (intro (apply (returns "Elixir.RandProofsTest" "at_most_one" ((ev-cons (ev-var "head") (ev-var "tail"))) (ev-atom "true")) (vacuous) (andalso-part "right" (returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" ((ev-cons (ev-var "head") (ev-var "tail")) (ev-var "alg") (ev-var "seed")) (ev-atom "true")) (hypothesis)))))) (apply-returns-checked (("Elixir.RandProofsTest" "at_most_one" 1)) () (intro (apply (returns "Elixir.RandProofsTest" "at_most_one" ((ev-var "list")) (ev-atom "true")) (vacuous) (andalso-part "right" (returns "Elixir.RandProofsTest" "shuffle_short_consumes_nothing:requires" ((ev-var "list") (ev-var "alg") (ev-var "seed")) (ev-atom "true")) (hypothesis))))))
