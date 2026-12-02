(cases-integer "codepoint"
  (cases-integer-bound "codepoint" "0"
    (vacuous)
    (cases-integer-bound "codepoint" "55296"
      (cases-bitstring "tail" (normalize) (vacuous) (vacuous))
      (cases-integer-bound "codepoint" "57344"
        (vacuous)
        (cases-integer-bound "codepoint" "1114112"
          (cases-bitstring "tail" (normalize) (vacuous) (vacuous))
          (vacuous)))))
  (vacuous))
