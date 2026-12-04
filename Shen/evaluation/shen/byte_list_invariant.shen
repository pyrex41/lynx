\\ Isolated structural induction rule for an unbounded proper list of bytes.
\\ The proposition [all-byte-returns Module Function] means:
\\ for every finite list of integers in 0..255, the unary translated function
\\ returns true for every element.  It does not say the function accepts a
\\ binary, that codec operations distribute over concatenation, or that the
\\ result is an OTP binary roundtrip.
\\
\\ Nil is immediate. In the cons case the head is a byte, so the sealed
\\ all-byte premise proves its return, and the induction hypothesis covers the
\\ tail.  The checker derives that premise in an empty context: callers cannot
\\ provide a return fact or assume a bound in place of the byte proof.

(define bi.check
  Files [all-byte-returns Module Function]
    [byte-list-induct
      [scope Module Function [validated-calls]
        [[integer-bound "n" "256" below] [integer-bound "n" "0" at-least]
         ["n" integer]]
        [] []
        [returns Module Function [[ev-var "n"]] [ev-atom "true"]]]
      Proof] ->
    (and (string? Module)
      (and (string? Function)
        (sj.check-context Files [validated-calls]
          [[integer-bound "n" "256" below] [integer-bound "n" "0" at-least]
           ["n" integer]]
          []
          [returns Module Function [[ev-var "n"]] [ev-atom "true"]]
          Proof)))
  _ _ _ -> false)
