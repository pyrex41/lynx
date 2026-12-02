\\ Test-only batch adapter; it does not accept proofs or certificates.
(define pra.batch
  [] _ _ -> []
  [Cert | More] Code Fuel ->
    [(= (cr.check Code Cert Fuel) [witness]) | (pra.batch More Code Fuel)])
