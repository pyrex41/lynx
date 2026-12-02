(("Erlang.higher_order.laws" "map_returns_list" 2
   (apply-map-list
     (induct-list
       "head"
       "tail"
       (intro (exists-intro (ev-nil) (and-intro (evaluate) (evaluate))))
       (intro
         (with-fact
           (returns
             "Erlang.higher_order"
             "proper_list"
             ((ev-cons (ev-var "head") (ev-var "tail")))
             (ev-atom "true"))
           (andalso-part
             "left"
             (returns
               "Erlang.higher_order"
               "map_returns_list_requires"
               ((ev-cons (ev-var "head") (ev-var "tail")) (ev-var "callback"))
               (ev-atom "true"))
             (hypothesis))
           (with-fact
             (returns
               "Erlang.lists"
               "member"
               ((ev-var "callback")
               (ev-cons
                 (ev-function
                   jfalse
                   "higher_order"
                   "-map_returns_list_requires/2-fun-1-"
                   "1"
                   ())
                 (ev-cons
                   (ev-function
                     jfalse
                     "higher_order"
                     "-map_returns_list_requires/2-fun-0-"
                     "1"
                     ())
                   (ev-nil))))
               (ev-atom "true"))
             (andalso-part
               "right"
               (returns
                 "Erlang.higher_order"
                 "map_returns_list_requires"
                 ((ev-cons (ev-var "head") (ev-var "tail")) (ev-var "callback"))
                 (ev-atom "true"))
               (hypothesis))
             (member-cases
               "callback"
               ((with-fact
                 (returns
                   "Erlang.higher_order"
                   "proper_list"
                   ((ev-var "tail"))
                   (ev-atom "true"))
                 (list-predicate-tail)
                 (exists-elim
                   (exists
                     "__shen_mapped"
                     (and
                       (returns
                         "Erlang.higher_order"
                         "map"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-1-"
                           "1"
                           ()))
                         (ev-var "__shen_mapped"))
                       (returns
                         "Erlang.higher_order"
                         "map_returns_list_ensures"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-1-"
                           "1"
                           ()))
                         (ev-atom "true"))))
                   "tail_output"
                   (apply
                     (returns
                       "Erlang.higher_order"
                       "map_returns_list_requires"
                       ((ev-var "tail")
                       (ev-function
                         jfalse
                         "higher_order"
                         "-map_returns_list_requires/2-fun-1-"
                         "1"
                         ()))
                       (ev-atom "true"))
                     (hypothesis)
                     (evaluate))
                   (with-fact
                     (returns
                       "Erlang.higher_order"
                       "map"
                       ((ev-var "tail")
                       (ev-function
                         jfalse
                         "higher_order"
                         "-map_returns_list_requires/2-fun-1-"
                         "1"
                         ()))
                       (ev-var "tail_output"))
                     (and-left
                       (returns
                         "Erlang.higher_order"
                         "map_returns_list_ensures"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-1-"
                           "1"
                           ()))
                         (ev-atom "true"))
                       (hypothesis))
                     (exists-intro
                       (ev-cons (ev-var "head") (ev-var "tail_output"))
                       (and-intro
                         (evaluate)
                         (with-fact
                           (returns
                             "Erlang.higher_order"
                             "map"
                             ((ev-cons (ev-var "head") (ev-var "tail"))
                             (ev-function
                               jfalse
                               "higher_order"
                               "-map_returns_list_requires/2-fun-1-"
                               "1"
                               ()))
                             (ev-cons (ev-var "head") (ev-var "tail_output")))
                           (evaluate)
                           (evaluate)))))))
               (with-fact
                 (returns
                   "Erlang.higher_order"
                   "proper_list"
                   ((ev-var "tail"))
                   (ev-atom "true"))
                 (list-predicate-tail)
                 (exists-elim
                   (exists
                     "__shen_mapped"
                     (and
                       (returns
                         "Erlang.higher_order"
                         "map"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-0-"
                           "1"
                           ()))
                         (ev-var "__shen_mapped"))
                       (returns
                         "Erlang.higher_order"
                         "map_returns_list_ensures"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-0-"
                           "1"
                           ()))
                         (ev-atom "true"))))
                   "tail_output"
                   (apply
                     (returns
                       "Erlang.higher_order"
                       "map_returns_list_requires"
                       ((ev-var "tail")
                       (ev-function
                         jfalse
                         "higher_order"
                         "-map_returns_list_requires/2-fun-0-"
                         "1"
                         ()))
                       (ev-atom "true"))
                     (hypothesis)
                     (evaluate))
                   (with-fact
                     (returns
                       "Erlang.higher_order"
                       "map"
                       ((ev-var "tail")
                       (ev-function
                         jfalse
                         "higher_order"
                         "-map_returns_list_requires/2-fun-0-"
                         "1"
                         ()))
                       (ev-var "tail_output"))
                     (and-left
                       (returns
                         "Erlang.higher_order"
                         "map_returns_list_ensures"
                         ((ev-var "tail")
                         (ev-function
                           jfalse
                           "higher_order"
                           "-map_returns_list_requires/2-fun-0-"
                           "1"
                           ()))
                         (ev-atom "true"))
                       (hypothesis))
                     (exists-intro
                       (ev-cons (ev-tuple ((ev-var "head"))) (ev-var "tail_output"))
                       (and-intro
                         (evaluate)
                         (with-fact
                           (returns
                             "Erlang.higher_order"
                             "map"
                             ((ev-cons (ev-var "head") (ev-var "tail"))
                             (ev-function
                               jfalse
                               "higher_order"
                               "-map_returns_list_requires/2-fun-0-"
                               "1"
                               ()))
                             (ev-cons (ev-tuple ((ev-var "head"))) (ev-var "tail_output")))
                           (evaluate)
                           (evaluate))))))))))))
       (vacuous)))))
