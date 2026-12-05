\\ Exact INTEGER primitives for the Shen evaluator. Source correspondences:
\\ Lynx/Modules/Erlang/erlang.lean: +/2, -/2, */2, rem/2, div/2, abs/1;
\\ Guards.lean: comparison operators. Payloads stay canonical decimal strings.
(define sn.digit
  S -> (- (string->n (pos S 0)) 48))
(define sn.digit-string
  N -> (n->string (+ N 48)))
(define sn.zeroes
  "" -> "0"
  (@s"0" More) -> (sn.zeroes More)
  S -> S)
(define sn.mag-compare
  A B -> (cond ((> (length (sn.chars A)) (length (sn.chars B))) gt)
               ((< (length (sn.chars A)) (length (sn.chars B))) lt)
               ((= A B) eq)
               ((> (sn.digit (pos A 0)) (sn.digit (pos B 0))) gt)
               ((< (sn.digit (pos A 0)) (sn.digit (pos B 0))) lt)
               (true (sn.mag-compare (tlstr A) (tlstr B)))))
(define sn.parts
  (@s"-" More) -> ["-" More]
  S -> ["+" S])
(define sn.canonical
  S -> (let P (sn.parts S)
        (let Sign (hd P)
        (let Mag (hd (tl P))
        (let M (sn.zeroes Mag) (if (= M "0") "0" (cn (if (= Sign "-") "-" "") M)))))))
(define sn.sign
  "0" -> "+"
  (@s"-" _) -> "-"
  _ -> "+")
(define sn.mag
  (@s"-" More) -> More
  S -> S)
(define sn.rev
  [] Acc -> Acc
  [X | More] Acc -> (sn.rev More [X | Acc]))
(define sn.chars
  "" -> []
  S -> [(pos S 0) | (sn.chars (tlstr S))])
(define sn.str-chars
  [] -> ""
  [C | More] -> (cn C (sn.str-chars More)))
(define sn.add-mag-rev
  [] [] Carry -> (if (= Carry 0) [] [(sn.digit-string Carry)])
  [A | As] [] Carry -> (let Total (+ (sn.digit A) Carry)
    (if (>= Total 10) [(sn.digit-string (- Total 10)) | (sn.add-mag-rev As [] 1)]
      [(sn.digit-string Total) | (sn.add-mag-rev As [] 0)]))
  [] [B | Bs] Carry -> (let Total (+ (sn.digit B) Carry)
    (if (>= Total 10) [(sn.digit-string (- Total 10)) | (sn.add-mag-rev [] Bs 1)]
      [(sn.digit-string Total) | (sn.add-mag-rev [] Bs 0)]))
  [A | As] [B | Bs] Carry -> (let Total (+ (+ (sn.digit A) (sn.digit B)) Carry)
    (if (>= Total 10) [(sn.digit-string (- Total 10)) | (sn.add-mag-rev As Bs 1)]
      [(sn.digit-string Total) | (sn.add-mag-rev As Bs 0)])))
(define sn.emit-sum
  A B Carry -> (+ (+ (sn.digit A) (sn.digit B)) Carry))
(define sn.add-mag
  A B -> (sn.zeroes (sn.str-chars (sn.rev (sn.add-mag-rev (sn.rev (sn.chars A) []) (sn.rev (sn.chars B) []) 0) []))))
(define sn.sub-mag-rev
  [] [] Borrow -> []
  [A | As] [] Borrow -> (sn.sub-mag-rev As [] (sn.emit-sub A "0" Borrow))
  [A | As] [B | Bs] Borrow -> (sn.sub-mag-rev As Bs (sn.emit-sub A B Borrow)))
(define sn.emit-sub
  A B Borrow -> (let D (- (- (sn.digit A) (sn.digit B)) Borrow)
    (if (< D 0) (+ D 10) D)))
(define sn.sub-borrow
  A B Borrow -> (if (< (- (- (sn.digit A) (sn.digit B)) Borrow) 0) 1 0))
(define sn.sub-mag-rev2
  [] [] Borrow -> []
  [A | As] [] Borrow -> [(sn.digit-string (sn.emit-sub A "0" Borrow)) | (sn.sub-mag-rev2 As [] (sn.sub-borrow A "0" Borrow))]
  [A | As] [B | Bs] Borrow -> [(sn.digit-string (sn.emit-sub A B Borrow)) | (sn.sub-mag-rev2 As Bs (sn.sub-borrow A B Borrow))])
(define sn.sub-mag
  A B -> (sn.zeroes (sn.str-chars (sn.rev (sn.sub-mag-rev2 (sn.rev (sn.chars A) []) (sn.rev (sn.chars B) []) 0) []))))
(define sn.add-signed
  A B -> (let A (sn.canonical A) B (sn.canonical B)
    (let SA (sn.sign A) SB (sn.sign B) MA (sn.mag A) MB (sn.mag B)
    (if (= SA SB) (let M (sn.add-mag MA MB) (if (= SA "-") (cn "-" M) M))
      (let C (sn.mag-compare MA MB)
        (cond ((= C eq) "0") ((= C gt) (let M (sn.sub-mag MA MB) (if (= SA "-") (cn "-" M) M)))
          (true (let M (sn.sub-mag MB MA) (if (= SB "-") (cn "-" M) M)))))))))
(define sn.compare-int
  A B -> (let A (sn.canonical A) B (sn.canonical B) SA (sn.sign A) SB (sn.sign B)
    (cond ((and (= SA "-") (not (= SB "-"))) lt)
          ((and (not (= SA "-")) (= SB "-")) gt)
          ((= SA "-") (let C (sn.mag-compare (sn.mag A) (sn.mag B)) (cond ((= C lt) gt) ((= C gt) lt) (true eq))))
          (true (sn.mag-compare (sn.mag A) (sn.mag B))))))
(define sn.add-normal
  [ev-int "0"] Right -> Right
  Left [ev-int "0"] -> Left
  [ev-var [integer-negation Value]] Value -> [ev-int "0"]
  Value [ev-var [integer-negation Value]] -> [ev-int "0"]
  [ev-add Base [ev-var [integer-negation Value]]] Value -> Base
  Value [ev-add Base [ev-var [integer-negation Value]]] -> Base
  [ev-add Base Value] [ev-var [integer-negation Value]] -> Base
  [ev-var [integer-negation Value]] [ev-add Base Value] -> Base
  Value [ev-add Other [ev-add [ev-var [integer-negation Value]] Tail]] ->
    (sn.add-normal Other Tail)
  [ev-add A B] Right -> (sn.add-normal A (sn.add-normal B Right))
  [ev-int A] [ev-add Value [ev-int B]] ->
    (sn.add-normal Value [ev-int (sn.add-signed A B)])
  [ev-int A] [ev-int B] -> [ev-int (sn.add-signed A B)]
  [ev-add Value [ev-int A]] [ev-int B] ->
    (sn.add-normal Value [ev-int (sn.add-signed A B)])
  [ev-int Offset] Value -> [ev-add Value [ev-int Offset]]
  Left Right -> [ev-add Left Right])
(define sn.builtin?
  "+" 1 -> true "+" 2 -> true "-" 1 -> true "-" 2 -> true
  "*" 2 -> true "/" 2 -> true "div" 2 -> true "rem" 2 -> true "abs" 1 -> true
  "min" 2 -> true "max" 2 -> true
  "float" 1 -> true
  "floor" 1 -> true "ceil" 1 -> true "round" 1 -> true "trunc" 1 -> true
  "<" 2 -> true "=<" 2 -> true ">" 2 -> true ">=" 2 -> true
  "bnot" 1 -> true
  "band" 2 -> true "bor" 2 -> true "bxor" 2 -> true
  "bsl" 2 -> true "bsr" 2 -> true
  _ _ -> false)
(define sn.bad -> [error "error" [ev-atom "badarith"]])
(define sn.integer-parity
  Name [[integer-parity Name Bit] | _] -> Bit
  Name [_ | More] -> (sn.integer-parity Name More)
  _ [] -> unknown)

\\ A nonnegative run of low one-bits preserves exactly the integers below
\\ its successor. Both range cuts and integer-ness must come from the context.
(define sn.mask-preserves?
  Name Mask Context ->
    (let Limit (sn.add-signed Mask "1")
      (and (not (= (sn.compare-int Mask "0") lt))
        (and (= (sn.bitwise Mask Limit "and") "0")
          (and (= (sr.integer-status [ev-var Name] Context) yes)
            (and (= (sn.integer-expression-cut [ev-var Name] "0" Context) at-least)
                 (= (sn.integer-expression-cut [ev-var Name] Limit Context) below)))))))

\\ An integer cut partitions values into x < Cut and Cut <= x.
\\ A fact at a stronger cut also resolves an oriented comparison.
(define sn.integer-cut
  Name Cut [[integer-bound Name Bound below] | More] ->
    (if (= (sn.compare-int Bound Cut) gt) (sn.integer-cut Name Cut More) below)
  Name Cut [[integer-bound Name Bound at-least] | More] ->
    (if (= (sn.compare-int Bound Cut) lt) (sn.integer-cut Name Cut More) at-least)
  Name Cut [_ | More] -> (sn.integer-cut Name Cut More)
  _ _ [] -> unknown)

(define sn.known-integer-cut
  [bitstring-measure Name Var] Cut Context ->
    (if (and (element? Name ["bit_size" "byte_size"])
          (and (= (sr.bitstring-status [ev-var Var] Context false) yes)
               (not (= (sn.compare-int Cut "0") gt))))
      at-least
      (sn.integer-cut [bitstring-measure Name Var] Cut Context))
  [integer-tdiv Dividend Divisor] Cut Context ->
    (if (sn.division-operands? Dividend Divisor Context)
      (let A0 (sn.integer-expression-cut Dividend "0" Context)
           A1 (sn.integer-expression-cut Dividend "1" Context)
           B0 (sn.integer-expression-cut Divisor "0" Context)
           B1 (sn.integer-expression-cut Divisor "1" Context)
         (cond
           ((and (= Divisor [ev-int "2"])
              (and (= Cut "1") (= (sn.integer-expression-cut Dividend "2" Context) at-least)))
            at-least)
          ((and (not (= (sn.compare-int Cut "0") gt))
                (or (and (= A0 at-least) (= B1 at-least))
                    (and (= A1 below) (= B0 below)))) at-least)
          ((and (not (= (sn.compare-int Cut "1") lt))
                (or (and (= A0 at-least) (= B0 below))
                    (and (= A1 below) (= B1 at-least)))) below)
          ((and (sn.positive-literal? Divisor) (= A0 at-least))
            (sn.scaled-dividend-cut Dividend Divisor Cut Context))
          (true unknown)))
      unknown)
  [integer-trem Dividend Divisor] Cut Context ->
    (if (sn.division-operands? Dividend Divisor Context)
      (let Explicit (sn.integer-cut [integer-trem Dividend Divisor] Cut Context)
      (if (not (= Explicit unknown)) Explicit
      (cond
      ((and (sn.positive-literal? Divisor)
            (not (= (sn.compare-int Cut (hd (tl Divisor))) lt))) below)
      \\ Truncating rem with a positive divisor is at least 1 - D for every integer.
      ((and (sn.positive-literal? Divisor)
            (not (= (sn.compare-int Cut (sn.add-signed "1" (sn.negate (hd (tl Divisor))))) gt)))
       at-least)
      ((and (not (= (sn.compare-int Cut "0") gt))
            (= (sn.integer-expression-cut Dividend "0" Context) at-least)) at-least)
      ((and (not (= (sn.compare-int Cut "1") lt))
            (= (sn.integer-expression-cut Dividend "1" Context) below)) below)
      (true unknown))))
      unknown)
  [integer-band15 _] Cut _ ->
    (cond
      ((not (= (sn.compare-int Cut "0") gt)) at-least)
      ((not (= (sn.compare-int Cut "16") lt)) below)
      (true unknown))
  [integer-negation Value] Cut Context ->
    (sn.reverse-integer-cut (sn.integer-expression-cut Value (sn.add-signed "1" (sn.negate Cut)) Context))
  [integer-product Value Value] Cut Context ->
    (if (= (sn.compare-int Cut "0") gt)
      (if (and (= Cut "1")
               (or (= (sn.integer-expression-cut Value "0" Context) below)
                   (= (sn.integer-expression-cut Value "1" Context) at-least)))
        at-least
        unknown)
      at-least)
  [integer-product Left Right] Cut Context -> below
    where (sn.nonnegative-upper-cut? [ev-var [integer-product Left Right]] Cut Context)
  [integer-product Left Right] Cut Context ->
    (cond
      ((or (sn.product-below-cut? Left Right Cut Context)
           (sn.product-below-cut? Right Left Cut Context)) below)
      ((= (sn.compare-int Cut "1") gt) unknown)
      ((and (= (sn.integer-expression-cut Left "0" Context) below)
            (= (sn.integer-expression-cut Right "0" Context) below)) at-least)
      ((and (= (sn.integer-expression-cut Left (if (= Cut "1") "1" "0") Context) at-least)
            (= (sn.integer-expression-cut Right (if (= Cut "1") "1" "0") Context) at-least)) at-least)
      (true unknown))
  Name Cut Context ->
    (sn.cut-with-sign (sn.integer-cut Name Cut Context) (sr.refinement Name Context) Cut))

(define sn.positive-literal?
  [ev-int Text] -> (= (sn.compare-int Text "0") gt)
  _ -> false)

(define sn.scaled-dividend-cut
  Dividend [ev-int Divisor] Cut Context ->
    (sn.scaled-cut-result Dividend (sn.multiply Cut Divisor) Context))

(define sn.scaled-cut-result
  Dividend [ok [ev-int Bound]] Context -> (sn.integer-expression-cut Dividend Bound Context)
  _ _ _ -> unknown)

\\ A negative factor times a nonnegative factor is at most zero.
\\ At cut zero the second factor must be strictly positive.
(define sn.product-below-cut?
  Negative Other Cut Context ->
    (and (not (= (sn.compare-int Cut "0") lt))
         (= (sn.integer-expression-cut Negative "0" Context) below)
         (= (sn.integer-expression-cut Other (if (= Cut "0") "1" "0") Context) at-least)))

\\ A literal offset shifts the comparison cut without relying on a
\\ numerical approximation or assuming an unknown operand is an integer.
(define sn.integer-expression-cut
  [ev-add Base [ev-add [ev-var [integer-negation [ev-var [integer-tdiv [ev-add Base [ev-int Offset]]
                                                        [ev-int "2"]]]]] [ev-int Offset]]] Cut Context ->
    (sn.half-remainder-cut [ev-add Base [ev-int Offset]] Cut Context)
    where (= (sn.half-remainder-cut [ev-add Base [ev-int Offset]] Cut Context) at-least)
  [ev-add A [ev-var [integer-negation [ev-var [integer-tdiv A [ev-int "2"]]]]]] Cut Context ->
    (sn.half-remainder-cut A Cut Context)
    where (= (sn.half-remainder-cut A Cut Context) at-least)
  Value Cut Context ->
    (sn.scoped-difference-cut Value Cut Context)
    where (not (= (sn.scoped-difference-cut Value Cut Context) unknown))
  [ev-int Text] Cut _ -> (if (= (sn.compare-int Text Cut) lt) below at-least)
  [ev-var Name] Cut Context -> (sn.known-integer-cut Name Cut Context)
  [ev-add Value [ev-int Offset]] Cut Context ->
    (sn.integer-expression-cut Value (sn.add-signed Cut (sn.negate Offset)) Context)
  [ev-add [ev-int Offset] Value] Cut Context ->
    (sn.integer-expression-cut Value (sn.add-signed Cut (sn.negate Offset)) Context)
  [ev-add [ev-var [integer-trem Dividend Divisor]] Divisor] Cut Context ->
    (sn.adjusted-remainder-cut Dividend Divisor Cut Context)
  [ev-add Left Right] "0" Context -> below
    where (or (and (= (sn.integer-expression-cut Left "1" Context) below)
                   (= (sn.integer-expression-cut Right "0" Context) below))
              (and (= (sn.integer-expression-cut Left "0" Context) below)
                   (= (sn.integer-expression-cut Right "1" Context) below)))
  [ev-add Left Right] "1" Context -> below
    where (= (sn.integer-expression-cut [ev-add Left Right] "0" Context) below)
  [ev-add Left Right] Cut Context -> below
    where (sn.nonnegative-upper-cut? [ev-add Left Right] Cut Context)
  [ev-add Left Right] Cut Context ->
    (sn.lower-bound-cut (sn.integer-lower-bound [ev-add Left Right] Context) Cut)
  _ _ _ -> unknown)

(define sn.half-remainder-cut
  Dividend Cut Context ->
    (if (and (not (= (sn.compare-int Cut "1") gt))
          (and (= (sr.integer-status Dividend Context) yes)
               (= (sn.integer-expression-cut Dividend "2" Context) at-least)))
      at-least unknown))

\\ A checked L < R branch gives R - L >= 1. The complementary
\\ branch gives L - R >= 0. Match the exact integer difference only.
(define sn.scoped-difference-cut
  Value Cut [[integer-expression-relation L R Sign] | More] ->
    (sn.difference-bound Value Cut L R Sign More)
  Value Cut [_ | More] -> (sn.scoped-difference-cut Value Cut More)
  _ _ [] -> unknown)

(define sn.difference-bound
  Value Cut L R Sign More ->
    (let Limit (if (= Sign below) "1" "0")
         Difference (if (= Sign below) (sn.linear-difference R L) (sn.linear-difference L R))
      (sn.match-difference-cut (sn.linear-difference Value [ev-int "0"])
        Difference Limit Value Cut More)))

(define sn.match-difference-cut
  [terms A Offset] [terms B Constant] Limit Value Cut More ->
    (let Bound (sn.add-signed Limit (sn.add-signed Offset (sn.negate Constant)))
         Upper (sn.add-signed (sn.negate Limit) (sn.add-signed Offset Constant))
      (cond
        ((and (not (= (sn.compare-int Cut Bound) gt))
              (sn.same-summands? A B)) at-least)
        ((and (= (sn.compare-int Cut Upper) gt)
              (sn.same-summands? A (map (/. Term (sn.negated-integer Term)) B))) below)
        (true (sn.scoped-difference-cut Value Cut More)))))

(define sn.linear-difference
  L R -> (sn.linear-terms [[positive L] [negative R]] [] "0"))

(define sn.linear-terms
  [] Terms Constant -> [terms Terms Constant]
  [[Sign [ev-add L R]] | More] Terms Constant ->
    (sn.linear-terms [[Sign L] [Sign R] | More] Terms Constant)
  [[positive [ev-var [integer-negation Value]]] | More] Terms Constant ->
    (sn.linear-terms [[negative Value] | More] Terms Constant)
  [[negative [ev-var [integer-negation Value]]] | More] Terms Constant ->
    (sn.linear-terms [[positive Value] | More] Terms Constant)
  [[Sign [ev-int N]] | More] Terms Constant ->
    (sn.linear-terms More Terms
      (sn.add-signed Constant (if (= Sign positive) N (sn.negate N))))
  [[Sign Value] | More] Terms Constant ->
    (let Term (if (= Sign positive) Value (sn.negated-integer Value))
         Rest (sn.remove-summand (sn.negated-integer Term) Terms)
      (sn.linear-terms More (if (= Rest missing) [Term | Terms] Rest) Constant)))

(define sn.remove-summand
  _ [] -> missing
  Value [Other | More] ->
    (if (sn.same-summand? Value Other)
      More
      (let Rest (sn.remove-summand Value More)
        (if (= Rest missing) missing [Other | Rest]))))

(define sn.same-summand?
  Value Value -> true
  [ev-var [integer-tdiv A Divisor]] [ev-var [integer-tdiv B Divisor]] ->
    (sn.same-linear-value? A B)
  [ev-var [integer-negation A]] [ev-var [integer-negation B]] -> (sn.same-summand? A B)
  _ _ -> false)

(define sn.same-summands?
  [] Other -> (= Other [])
  [Term | More] Other ->
    (let Rest (sn.remove-summand Term Other)
      (and (not (= Rest missing)) (sn.same-summands? More Rest))))

\\ Inclusive upper bounds propagate through sums and nonnegative literal scales.
(define sn.nonnegative-upper-cut?
  Value Cut Context ->
    (let Upper (sn.nonnegative-upper Value Context)
      (sn.upper-cut? Upper Cut)))

(define sn.upper-cut?
  [upper Bound] Cut -> (= (sn.compare-int Bound Cut) lt)
  _ _ -> false)

(define sn.nonnegative-upper
  [ev-int N] _ -> [upper N]
  [ev-add A B] Context ->
    (sn.upper-add (sn.nonnegative-upper A Context) (sn.nonnegative-upper B Context))
  [ev-var [integer-product A [ev-int N]]] Context ->
    (sn.upper-scale (sn.nonnegative-upper A Context) N)
    where (and (not (= (sn.compare-int N "0") lt))
               (= (sr.integer-status A Context) yes))
  [ev-var [integer-product [ev-int N] A]] Context ->
    (sn.upper-scale (sn.nonnegative-upper A Context) N)
    where (and (not (= (sn.compare-int N "0") lt))
               (= (sr.integer-status A Context) yes))
  [ev-var Name] Context -> (sn.context-upper Name Context)
    where (= (sr.integer-status [ev-var Name] Context) yes)
  _ _ -> unknown)

(define sn.context-upper
  Name [[integer-bound Name Bound below] | _] -> [upper (sn.add-signed Bound "-1")]
  Name [_ | More] -> (sn.context-upper Name More)
  _ [] -> unknown)

(define sn.upper-add
  [upper A] [upper B] -> [upper (sn.add-signed A B)]
  _ _ -> unknown)

(define sn.upper-scale
  [upper A] N -> [upper (sn.view-integer (sn.multiply A N))]
  _ _ -> unknown)

\\ Compute each summand's lower bound once. An unknown term does not
\\ contribute a bound, even when its sibling's bound is known.
(define sn.integer-lower-bound
  [ev-int Text] _ -> [lower Text]
  [ev-add Left Right] Context ->
    (sn.add-lower-bounds (sn.integer-lower-bound Left Context)
                        (sn.integer-lower-bound Right Context))
  [ev-var [integer-product Left Right]] Context ->
    (cond
      ((= (sn.known-integer-cut [integer-product Left Right] "1" Context) at-least) [lower "1"])
      ((= (sn.known-integer-cut [integer-product Left Right] "0" Context) at-least) [lower "0"])
      (true unknown))
  [ev-var Name] Context ->
    (let Default (if (= (sn.known-integer-cut Name "0" Context) at-least)
                    [lower "0"] unknown)
      (sn.strongest-lower-bound Name Context Default))
  _ _ -> unknown)

(define sn.strongest-lower-bound
  _ [] Best -> Best
  Name [[integer-bound Name Lower at-least] | More] Best ->
    (sn.strongest-lower-bound Name More (sn.better-lower-bound Lower Best))
  Name [_ | More] Best -> (sn.strongest-lower-bound Name More Best))

(define sn.better-lower-bound
  Lower [lower Best] -> [lower (if (= (sn.compare-int Lower Best) gt) Lower Best)]
  Lower unknown -> [lower Lower])

(define sn.add-lower-bounds
  [lower Left] [lower Right] -> [lower (sn.add-signed Left Right)]
  _ _ -> unknown)

(define sn.lower-bound-cut
  [lower Bound] Cut -> (if (= (sn.compare-int Bound Cut) lt) unknown at-least)
  unknown _ -> unknown)

\\ Two integer expressions are ordered when a checked cut separates them.
(define sn.refined-integer-order
  [ev-add [ev-var [integer-trem Dividend Divisor]] Divisor] Divisor Context ->
    (sn.adjusted-remainder-divisor-order Dividend Divisor Context)
  Divisor [ev-add [ev-var [integer-trem Dividend Divisor]] Divisor] Context ->
    (sn.reverse-order (sn.adjusted-remainder-divisor-order Dividend Divisor Context))
  [ev-var [integer-trem Dividend Divisor]] Divisor Context ->
    (sn.remainder-divisor-order Dividend Divisor Context)
  Divisor [ev-var [integer-trem Dividend Divisor]] Context ->
    (sn.reverse-order (sn.remainder-divisor-order Dividend Divisor Context))
  Left Right Context ->
    (if (and (= (sr.integer-status Left Context) yes) (= (sr.integer-status Right Context) yes))
      (let ZeroOrder (sn.order-at-cut Left Right "0" Context)
        (if (= ZeroOrder unknown)
          (let OneOrder (sn.order-at-cut Left Right "1" Context)
            (if (= OneOrder unknown) (sn.integer-order-from-cuts Left Right Context Context) OneOrder))
          ZeroOrder))
      unknown))

(define sn.adjusted-remainder-cut
  Dividend Divisor Cut Context ->
    (let R [ev-var [integer-trem Dividend Divisor]]
      (if (sn.division-operands? Dividend Divisor Context)
        (cond
          ((and (not (= (sn.compare-int Cut "1") gt))
                (and (= (sn.integer-expression-cut Divisor "1" Context) at-least)
                     (= (sn.integer-expression-cut R "0" Context) below))) at-least)
          ((and (not (= (sn.compare-int Cut "0") lt))
                (and (= (sn.integer-expression-cut Divisor "0" Context) below)
                     (= (sn.integer-expression-cut R "1" Context) at-least))) below)
          (true unknown))
        unknown)))

(define sn.adjusted-remainder-divisor-order
  Dividend Divisor Context ->
    (let R [ev-var [integer-trem Dividend Divisor]]
      (if (sn.division-operands? Dividend Divisor Context)
        (cond
          ((= (sn.integer-expression-cut R "0" Context) below) lt)
          ((= (sn.integer-expression-cut R "1" Context) at-least) gt)
          (true unknown))
        unknown)))

(define sn.remainder-divisor-order
  Dividend Divisor Context ->
    (if (sn.division-operands? Dividend Divisor Context)
      (cond
        ((= (sn.integer-expression-cut Divisor "1" Context) at-least) lt)
        ((= (sn.integer-expression-cut Divisor "0" Context) below) gt)
        (true unknown))
      unknown))


\\ integer-trem(n, d) =< -d is false exactly when d >= 2.
\\ A negative remainder is at least 1 - d, hence above -d. A nonnegative
\\ remainder is at least 0 while -d is below 0.
(define sn.remainder-not-le-negated-divisor?
  Dividend Divisor Context ->
    (and (sn.division-operands? Dividend Divisor Context)
      (and (= (sn.integer-expression-cut Divisor "2" Context) at-least)
           (sn.remainder-sign-above-negated-divisor? Dividend Divisor Context))))

(define sn.remainder-sign-above-negated-divisor?
  Dividend Divisor Context ->
    (let Sign (sn.integer-expression-cut [ev-var [integer-trem Dividend Divisor]] "0" Context)
      (cond
        ((= Sign below)
         (sn.negative-remainder-above-negated-divisor? Dividend Divisor Context))
        ((= Sign at-least)
         (sn.nonnegative-remainder-above-negated-divisor? Dividend Divisor Context))
        (true
         (and (sn.negative-remainder-above-negated-divisor? Dividend Divisor
                (sn.remainder-sign-context Dividend Divisor below Context))
              (sn.nonnegative-remainder-above-negated-divisor? Dividend Divisor
                (sn.remainder-sign-context Dividend Divisor at-least Context)))))))

(define sn.remainder-sign-context
  Dividend Divisor Direction Context ->
    [[integer-bound [integer-trem Dividend Divisor] "0" Direction] | Context])

(define sn.negative-remainder-above-negated-divisor?
  Dividend Divisor Context ->
    (= (sn.integer-expression-cut
         [ev-add [ev-var [integer-trem Dividend Divisor]] Divisor] "1" Context) at-least))

(define sn.nonnegative-remainder-above-negated-divisor?
  Dividend Divisor Context ->
    (and (= (sn.integer-expression-cut [ev-var [integer-trem Dividend Divisor]] "0" Context) at-least)
         (= (sn.integer-expression-cut [ev-var [integer-negation Divisor]] "0" Context) below)))

(define sn.order-at-cut
  Left Right Cut Context ->
    (let L (sn.integer-expression-cut Left Cut Context)
         R (sn.integer-expression-cut Right Cut Context)
      (if (and (= L below) (= R at-least)) lt
        (if (and (= L at-least) (= R below)) gt unknown))))

(define sn.integer-order-from-cuts
  _ _ _ [] -> unknown
  Left Right Context [[integer-bound _ Cut _] | More] ->
    (let Order (sn.order-at-cut Left Right Cut Context)
      (if (= Order unknown) (sn.integer-order-from-cuts Left Right Context More) Order))
  Left Right Context [_ | More] -> (sn.integer-order-from-cuts Left Right Context More))

(define sn.reverse-integer-cut
  below -> at-least
  at-least -> below
  unknown -> unknown)

(define sn.cut-with-sign
  unknown negative-integer Cut -> (if (= (sn.compare-int Cut "0") lt) unknown below)
  unknown nonnegative-integer Cut -> (if (= (sn.compare-int Cut "0") gt) unknown at-least)
  Status _ _ -> Status)

\\ The only integer in [Lower, Lower + 1) is Lower. The bounds come
\\ from exhaustive checker branches and cannot be supplied as facts.
(define sn.integer-singleton
  Name Context -> (sn.find-singleton-lower Name Context Context))

(define sn.find-singleton-lower
  Name [[integer-bound Name Lower at-least] | More] Context ->
    (if (= (sn.integer-cut Name (sn.add-signed Lower "1") Context) below)
      [integer-value Lower]
      (sn.find-singleton-lower Name More Context))
  Name [_ | More] Context -> (sn.find-singleton-lower Name More Context)
  _ [] _ -> unknown)
(define sn.comparison-cut
  Op Bound -> (if (element? Op ["=<" ">"]) (sn.add-signed Bound "1") Bound))
(define sn.reverse-comparison
  "<" -> ">"
  ">" -> "<"
  "=<" -> ">="
  ">=" -> "=<")
(define sn.cut-comparison
  Op Value Bound Context ->
    (let Status (sn.integer-expression-cut Value (sn.comparison-cut Op Bound) Context)
      (if (= Status unknown)
        (sn.numeric-order-result Op Value [ev-int Bound] unknown)
        [ok [ev-atom (if (= (= Status below) (element? Op ["<" "=<"])) "true" "false")]])))

(define sn.checked-integer-expression?
  [ev-add Left Right] Context ->
    (and (sn.checked-integer-expression? Left Context)
         (sn.checked-integer-expression? Right Context))
  Value Context -> (= (sr.integer-status Value Context) yes))

(define sn.numeric
  Op Args Context -> (sn.bad)
    where (and (element? Op ["+" "-" "*" "/" "div" "rem" "bnot" "band" "bor" "bxor" "bsl" "bsr"])
               (sn.badarith-args? Args Context (sn.integer-only? Op)))
  "+" [ [ev-int A] ] _ -> [ok [ev-int (sn.add-signed "0" A)]]
  "+" [[ev-float Sign Exp Fraction]] _ -> [ok [ev-float Sign Exp Fraction]]
  "+" [Value] Context ->
    (if (or (= (sr.integer-status Value Context) yes) (= (sr.float-status Value Context) yes))
      [ok Value]
      [blocked "unary plus requires a known numeric case"])
  "+" [[ev-int A] [ev-int B]] _ -> [ok [ev-int (sn.add-signed A B)]]
  "+" [Left Right] Context -> (sn.add Left Right Context)
  "-" [Value] Context -> [ok (sn.negated-integer Value)]
    where (= (sr.integer-status Value Context) yes)
  "-" [[ev-float Sign Exp Fraction]] _ ->
    [ok [ev-float (if (= Sign jtrue) jfalse jtrue) Exp Fraction]]
  "-" [[ev-float-neg Original]] _ -> [ok Original]
  "-" [Value] Context -> [ok [ev-float-neg Value]]
    where (= (sr.float-status Value Context) yes)
  "-" [[ev-int A] [ev-int B]] _ -> [ok [ev-int (sn.add-signed A (sn.negate B))]]
  "-" [Left Right] Context -> [ok [ev-int "0"]]
    where (and (sn.exact-integer? Left Context)
      (and (sn.exact-integer? Right Context) (sn.same-linear-value? Left Right)))
  "-" [Value Value] Context -> [ok [ev-int "0"]]
    where (= (sr.integer-status Value Context) yes)
  "-" [Dividend [ev-var [integer-product [ev-var [integer-tdiv Dividend Divisor]] Divisor]]] Context ->
    [ok [ev-var [integer-trem Dividend Divisor]]]
    where (sn.division-operands? Dividend Divisor Context)
  "-" [Dividend [ev-var [integer-product Divisor [ev-var [integer-tdiv Dividend Divisor]]]]] Context ->
    [ok [ev-var [integer-trem Dividend Divisor]]]
    where (sn.division-operands? Dividend Divisor Context)
  "-" [Left Right] Context ->
    (let Fold (sn.product-step Left Right "-1" Context)
      (if (= Fold no-fold) [ok (sn.add-normal Left (sn.negated-integer Right))] Fold))
    where (and (= (sr.integer-status Left Context) yes) (= (sr.integer-status Right Context) yes))
  "*" [[ev-int A] [ev-int B]] _ -> (sn.multiply A B)
  "*" [[ev-var Name] Right] Context ->
    (sn.numeric "*" [[ev-int (hd (tl (sn.integer-singleton Name Context)))] Right] Context)
    where (and (= (sr.integer-status [ev-var Name] Context) yes)
      (not (= (sn.integer-singleton Name Context) unknown)))
  "*" [Left [ev-var Name]] Context ->
    (sn.numeric "*" [Left [ev-int (hd (tl (sn.integer-singleton Name Context)))]] Context)
    where (and (= (sr.integer-status [ev-var Name] Context) yes)
      (not (= (sn.integer-singleton Name Context) unknown)))
  "*" [[ev-int "2"] Value] Context -> [ok (sn.add-normal Value Value)]
    where (= (sr.integer-status Value Context) yes)
  "*" [Value [ev-int "2"]] Context -> [ok (sn.add-normal Value Value)]
    where (= (sr.integer-status Value Context) yes)
  "*" [Value [ev-int Unit]] Context -> (sn.multiply-unit Value Unit)
    where (and (element? Unit ["-1" "0" "1"]) (= (sr.integer-status Value Context) yes))
  "*" [[ev-int Unit] Value] Context -> (sn.multiply-unit Value Unit)
    where (and (element? Unit ["-1" "0" "1"]) (= (sr.integer-status Value Context) yes))
  "*" [[ev-var [integer-tdiv Dividend Divisor]] Divisor] Context -> [ok Dividend]
    where (sn.remainder-zero? Dividend Divisor Context)
  "*" [Divisor [ev-var [integer-tdiv Dividend Divisor]]] Context -> [ok Dividend]
    where (sn.remainder-zero? Dividend Divisor Context)
  "*" [Left Right] Context -> [ok [ev-var [integer-product Left Right]]]
    where (and (= (sr.integer-status Left Context) yes) (= (sr.integer-status Right Context) yes))
  "/" [Left Right] _ -> (sn.float-arithmetic "/" Left Right)
  Op [[ev-float Sign Exp Fraction] Right] _ ->
    (sn.float-arithmetic Op [ev-float Sign Exp Fraction] Right)
    where (element? Op ["-" "*"])
  Op [Left [ev-float Sign Exp Fraction]] _ ->
    (sn.float-arithmetic Op Left [ev-float Sign Exp Fraction])
    where (element? Op ["-" "*"])
  "abs" [[ev-int A]] _ -> [ok [ev-int (sn.mag A)]]
  "abs" [[ev-float _ Exp Fraction]] _ -> [ok [ev-float jfalse Exp Fraction]]
  "abs" [[ev-var Name]] Context -> [ok [ev-var Name]]
    where (and (= (sr.integer-status [ev-var Name] Context) yes)
               (= (sn.known-integer-cut Name "0" Context) at-least))
  "abs" [[ev-var Name]] Context -> [ok (sn.negated-integer [ev-var Name])]
    where (and (= (sr.integer-status [ev-var Name] Context) yes)
               (= (sn.known-integer-cut Name "0" Context) below))
  "abs" [Value] Context -> (sn.rounding-unknown Value Context)
  "float" [[ev-float Sign Exp Fraction]] _ -> [ok [ev-float Sign Exp Fraction]]
  "float" [[ev-int Integer]] _ -> (sn.integer-to-float Integer)
  "float" [Value] Context -> [ok Value]
    where (= (sr.float-status Value Context) yes)
  "float" [Value] Context ->
    (if (sr.nonnumeric-in-context? Value Context) [error "error" [ev-atom "badarg"]]
      [blocked "float conversion requires a concrete number"])
  Op [[ev-float Sign Exp Fraction]] _ -> (sn.round-float Op Sign Exp Fraction)
    where (element? Op ["floor" "ceil" "round" "trunc"])
  Op [Value] Context ->
    (if (= (sr.integer-status Value Context) yes) [ok Value]
      (sn.rounding-unknown Value Context))
    where (element? Op ["floor" "ceil" "round" "trunc"])
  ">=" [[ev-add Base Left] [ev-add Base Right]] Context ->
    (sn.numeric ">=" [Left Right] Context)
    where (and (sn.checked-integer-expression? Base Context)
      (and (sn.checked-integer-expression? Left Context)
           (sn.checked-integer-expression? Right Context)))
  ">=" [[ev-add Base Offset] Base] Context -> [ok [ev-atom "true"]]
    where (and (= (sr.integer-status Base Context) yes)
      (and (= (sr.integer-status Offset Context) yes)
           (= (sn.integer-expression-cut Offset "0" Context) at-least)))
  Op [Value [ev-int Bound]] Context ->
    (sn.cut-comparison Op Value Bound Context)
    where (and (element? Op ["<" "=<" ">" ">="])
               (not (= (sn.integer-expression-cut Value (sn.comparison-cut Op Bound) Context) unknown)))
  Op [[ev-int Bound] Value] Context ->
    (sn.cut-comparison (sn.reverse-comparison Op) Value Bound Context)
    where (and (element? Op ["<" "=<" ">" ">="])
               (not (= (sn.integer-expression-cut Value (sn.comparison-cut (sn.reverse-comparison Op) Bound) Context)
                       unknown)))
  Op [[ev-var Name] [ev-int "0"]] Context ->
    (sn.zero-bound Op [ev-var Name] (sr.refinement Name Context) false Context)
    where (element? Op ["<" ">="])
  Op [[ev-int "0"] [ev-var Name]] Context ->
    (sn.zero-bound Op [ev-var Name] (sr.refinement Name Context) true Context)
    where (element? Op [">" "=<"])
  Op [[ev-float jtrue "2046" "4503599627370495"] Right] Context ->
    (sn.finite-float-endpoint Op lt)
    where (and (= (sr.float-status Right Context) yes) (element? Op ["=<" ">"]))
  Op [Left [ev-float jfalse "2046" "4503599627370495"]] Context ->
    (sn.finite-float-endpoint Op lt)
    where (and (= (sr.float-status Left Context) yes) (element? Op ["=<" ">"]))
  Op [[ev-float jfalse "2046" "4503599627370495"] Right] Context ->
    (sn.finite-float-endpoint Op gt)
    where (and (= (sr.float-status Right Context) yes) (element? Op [">=" "<"]))
  Op [Factor [ev-var [integer-product Factor Count]]] Context ->
    [ok [ev-atom (if (= Op "=<") "true" "false")]]
    where (and (element? Op ["=<" ">"]) (sn.factor-product-lower? Factor Count Context))
  Op [Factor [ev-var [integer-product Count Factor]]] Context ->
    [ok [ev-atom (if (= Op "=<") "true" "false")]]
    where (and (element? Op ["=<" ">"]) (sn.factor-product-lower? Factor Count Context))
  Op [[ev-var [integer-product Factor Count]] Factor] Context ->
    [ok [ev-atom (if (= Op ">=") "true" "false")]]
    where (and (element? Op [">=" "<"]) (sn.factor-product-lower? Factor Count Context))
  Op [[ev-var [integer-product Count Factor]] Factor] Context ->
    [ok [ev-atom (if (= Op ">=") "true" "false")]]
    where (and (element? Op [">=" "<"]) (sn.factor-product-lower? Factor Count Context))
  Op [Left [ev-float jtrue "2046" "4503599627370495"]] Context ->
    (sn.finite-float-endpoint Op gt)
    where (and (= (sr.float-status Left Context) yes) (element? Op [">=" "<"]))
  Op [Left Right] Context ->
    (sn.linear-comparison Op Left Right Context)
    where (and (element? Op ["<" ">=" ">" "=<"])
      (and (sn.exact-integer? Left Context)
        (and (sn.exact-integer? Right Context)
          (not (= (sn.linear-comparison Op Left Right Context) unknown)))))
  Op [Left Right] Context ->
    (sn.relation-comparison Op (sn.integer-expression-relation Left Right Context))
    where (and (= (sr.integer-status Left Context) yes)
      (and (= (sr.integer-status Right Context) yes)
        (not (= (sn.relation-comparison Op (sn.integer-expression-relation Left Right Context)) unknown))))
  Op [Left Right] Context ->
    (sn.reverse-relation-comparison Op (sn.integer-expression-relation Right Left Context))
    where (and (= (sr.integer-status Left Context) yes)
      (and (= (sr.integer-status Right Context) yes)
        (not (= (sn.reverse-relation-comparison Op (sn.integer-expression-relation Right Left Context)) unknown))))
  Op [[ev-var Left] [ev-var Right]] Context ->
    (sn.relation-comparison Op (sn.integer-relation Left Right Context))
    where (and (= (sr.integer-status [ev-var Left] Context) yes)
      (and (= (sr.integer-status [ev-var Right] Context) yes)
        (not (= (sn.relation-comparison Op (sn.integer-relation Left Right Context)) unknown))))
  Op [[ev-add [ev-var Left] [ev-int Offset]] [ev-add [ev-var Right] [ev-int Offset]]] Context ->
    (sn.relation-comparison Op (sn.integer-relation Left Right Context))
    where (and (sr.decimal? Offset)
      (and (= (sr.integer-status [ev-var Left] Context) yes)
        (and (= (sr.integer-status [ev-var Right] Context) yes)
          (not (= (sn.relation-comparison Op (sn.integer-relation Left Right Context)) unknown)))))
  "<" [[ev-add Base Delta] Base] Context -> [ok [ev-atom "false"]]
    where (and (= (sr.integer-status Base Context) yes)
      (and (= (sr.integer-status Delta Context) yes)
        (= (sn.integer-expression-cut Delta "0" Context) at-least)))
  Op [[ev-add Base Left] [ev-add Base Right]] Context ->
    (sn.numeric-order-result Op [ev-add Base Left] [ev-add Base Right] lt)
    where (and (element? Op ["<" "=<" ">" ">="])
      (and (= (sr.integer-status Base Context) yes)
        (and (= (sr.integer-status Left Context) yes)
          (and (= (sr.integer-status Right Context) yes)
            (and (= (sn.integer-expression-cut Left "0" Context) below)
                 (= (sn.integer-expression-cut Right "0" Context) at-least))))))
  Op [[ev-add Base Left] [ev-add Base Right]] Context ->
    (sn.numeric-order-result Op [ev-add Base Left] [ev-add Base Right] gt)
    where (and (element? Op ["<" "=<" ">" ">="])
      (and (= (sr.integer-status Base Context) yes)
        (and (= (sr.integer-status Left Context) yes)
          (and (= (sr.integer-status Right Context) yes)
            (and (= (sn.integer-expression-cut Left "0" Context) at-least)
                 (= (sn.integer-expression-cut Right "0" Context) below))))))
  Op [[ev-add Base Left] [ev-add Base Right]] Context ->
    (sn.numeric-order-result Op [ev-add Base Left] [ev-add Base Right] gt)
    where (and (element? Op ["<" "=<" ">" ">="])
      (and (= (sr.integer-status Base Context) yes)
        (and (= (sr.integer-status Left Context) yes)
          (and (= (sr.integer-status Right Context) yes)
            (and (= (sn.integer-expression-cut Left "1" Context) at-least)
                 (= (sn.integer-expression-cut Right "1" Context) below))))))
  "=<" [[ev-var [integer-trem Dividend Divisor]] [ev-var [integer-negation Divisor]]] Context ->
    [ok [ev-atom "false"]]
    where (sn.remainder-not-le-negated-divisor? Dividend Divisor Context)
  Op [Left Right] Context ->
    (sn.numeric-order-result Op Left Right (st.order-in-context Left Right false Context))
    where (element? Op ["min" "max" "<" "=<" ">" ">="])
  "bnot" [[ev-int A]] _ -> [ok [ev-int (sn.add-signed (sn.negate A) "-1")]]
  "band" [[ev-var Name] [ev-int "1"]] Context ->
    [ok [ev-int (sn.integer-parity Name Context)]]
    where (not (= (sn.integer-parity Name Context) unknown))
  "band" [[ev-int "1"] [ev-var Name]] Context ->
    [ok [ev-int (sn.integer-parity Name Context)]]
    where (not (= (sn.integer-parity Name Context) unknown))
  "band" [[ev-var Name] [ev-int Mask]] Context -> [ok [ev-var Name]]
    where (sn.mask-preserves? Name Mask Context)
  "band" [[ev-int Mask] [ev-var Name]] Context -> [ok [ev-var Name]]
    where (sn.mask-preserves? Name Mask Context)
  "band" [[ev-int A] [ev-int B]] _ -> [ok [ev-int (sn.bitwise A B "and")]]
  "bor" [[ev-int A] [ev-int B]] _ -> [ok [ev-int (sn.bitwise A B "or")]]
  "bxor" [[ev-int A] [ev-int B]] _ -> [ok [ev-int (sn.bitwise A B "xor")]]
  "bsl" [[ev-int A] [ev-int B]] _ -> (sn.shift "bsl" A B)
  "bsr" [[ev-int A] [ev-int B]] _ -> (sn.shift "bsr" A B)
  "bsr" [Value Shift] Context -> [ok [ev-var [integer-bsr Value Shift]]]
    where (and (= (sr.integer-status Value Context) yes)
      (and (= (sr.integer-status Shift Context) yes)
           (= (sn.integer-expression-cut Shift "0" Context) at-least)))
  "band" [Value [ev-int "15"]] Context -> [ok [ev-var [integer-band15 Value]]]
    where (= (sr.integer-status Value Context) yes)
  "band" [[ev-int "15"] Value] Context -> [ok [ev-var [integer-band15 Value]]]
    where (= (sr.integer-status Value Context) yes)
  Op [_ [ev-int "0"]] _ -> (sn.bad)
    where (element? Op ["div" "rem"])
  "div" [Dividend [ev-int "1"]] Context -> [ok Dividend]
    where (= (sr.integer-status Dividend Context) yes)
  "div" [Dividend [ev-int "-1"]] Context -> [ok (sn.negated-integer Dividend)]
    where (= (sr.integer-status Dividend Context) yes)
  "rem" [Dividend [ev-int Unit]] Context -> [ok [ev-int "0"]]
    where (and (element? Unit ["1" "-1"]) (= (sr.integer-status Dividend Context) yes))
  "rem" [[ev-add Value [ev-int Offset]] [ev-int Divisor]] Context ->
    (sn.numeric "rem" [Value [ev-int Divisor]] Context)
    where (and (not (= Divisor "0"))
               (= (sr.integer-status Value Context) yes)
               (sn.rem-sign-compatible Value Offset Context)
               (= (sn.divide Offset Divisor true) [ok [ev-int "0"]]))
  "rem" [[ev-add [ev-int Offset] Value] [ev-int Divisor]] Context ->
    (sn.numeric "rem" [Value [ev-int Divisor]] Context)
    where (and (not (= Divisor "0"))
               (= (sr.integer-status Value Context) yes)
               (sn.rem-sign-compatible Value Offset Context)
               (= (sn.divide Offset Divisor true) [ok [ev-int "0"]]))
  "rem" [A [ev-int D]] Context -> [ok A]
    where (and (sn.positive-literal? [ev-int D])
               (and (= (sr.integer-status A Context) yes)
                    (and (= (sn.integer-expression-cut A "0" Context) at-least)
                         (= (sn.integer-expression-cut A D Context) below))))
  Op [A [ev-int D]] Context ->
    (sn.radix-result Op (sn.radix-split A D) D Context)
    where (and (element? Op ["div" "rem"])
               (and (sn.positive-literal? [ev-int D])
                    (sn.radix-valid? (sn.radix-split A D) D Context)))
  "div" [[ev-int A] [ev-int B]] _ -> (sn.divide A B false)
  "rem" [[ev-int A] [ev-int B]] _ -> (sn.divide A B true)
  "div" [[ev-add Divisor Divisor] Divisor] Context ->
    [ok [ev-int "2"]]
    where (and (= (sr.integer-status Divisor Context) yes)
             (or (= (sn.integer-expression-cut Divisor "1" Context) at-least)
                 (= (sn.integer-expression-cut Divisor "0" Context) below)))
  \\ Exact cancellation is valid for Erlang's truncating div even for negative
  \\ dividends.  The divisor must be provably nonzero: the zero case raises.
  "div" [[ev-var [integer-product Value Divisor]] Divisor] Context ->
    [ok Value]
    where (and (= (sr.integer-status Value Context) yes)
           (and (= (sr.integer-status Divisor Context) yes)
             (or (= (sn.integer-expression-cut Divisor "1" Context) at-least)
                 (= (sn.integer-expression-cut Divisor "0" Context) below))))
  "div" [[ev-var [integer-product Divisor Value]] Divisor] Context ->
    [ok Value]
    where (and (= (sr.integer-status Value Context) yes)
           (and (= (sr.integer-status Divisor Context) yes)
             (or (= (sn.integer-expression-cut Divisor "1" Context) at-least)
                 (= (sn.integer-expression-cut Divisor "0" Context) below))))
  "rem" [Dividend [ev-int "2"]] Context ->
    (sn.parity-remainder (sn.expression-parity Dividend Context))
    where (and (= (sr.integer-status Dividend Context) yes)
               (and (= (sn.integer-expression-cut Dividend "0" Context) at-least)
                    (not (= (sn.expression-parity Dividend Context) unknown))))
  "div" [[ev-var [integer-negation Dividend]] Divisor] Context ->
    [ok (sn.negated-integer [ev-var [integer-tdiv Dividend Divisor]])]
    where (sn.division-operands? Dividend Divisor Context)
  "rem" [[ev-var [integer-negation Dividend]] Divisor] Context ->
    [ok [ev-int "0"]]
    where (sn.remainder-zero? Dividend Divisor Context)
  "rem" [[ev-var [integer-negation Dividend]] Divisor] Context ->
    [ok (sn.negated-integer [ev-var [integer-trem Dividend Divisor]])]
    where (sn.division-operands? Dividend Divisor Context)
  "div" [Dividend Divisor] Context ->
    [ok [ev-int "0"]]
    where (and (sn.division-operands? Dividend Divisor Context)
      (let Quotient [ev-var [integer-tdiv Dividend Divisor]]
        (and (= (sn.integer-expression-cut Quotient "0" Context) at-least)
             (= (sn.integer-expression-cut Quotient "1" Context) below))))
  "div" [Dividend Divisor] Context ->
    [ok [ev-var [integer-tdiv Dividend Divisor]]]
    where (sn.division-operands? Dividend Divisor Context)
  "rem" [Dividend Divisor] Context ->
    [ok [ev-int "0"]]
    where (sn.remainder-zero? Dividend Divisor Context)
  "rem" [Dividend Divisor] Context ->
    [ok [ev-var [integer-trem Dividend Divisor]]]
    where (sn.division-operands? Dividend Divisor Context)
  _ _ _ -> [blocked "integer operation requires concrete integers"])

(define sn.rem-sign-compatible
  Value Offset Context ->
    (let ValueSign (sn.integer-expression-cut Value "0" Context)
      (let ShiftedSign
        (sn.integer-expression-cut [ev-add Value [ev-int Offset]] "0" Context)
        (and (element? ValueSign [at-least below]) (= ValueSign ShiftedSign)))))

(define sn.division-operands?
  Dividend Divisor Context ->
    (and (= (sr.integer-status Dividend Context) yes)
      (and (= (sr.integer-status Divisor Context) yes)
        (or (= (sn.integer-expression-cut Divisor "1" Context) at-least)
             (= (sn.integer-expression-cut Divisor "0" Context) below)))))

\\ This is a comparison view, not a replacement for the runtime quotient.
\\ Erlang truncates toward zero, so both dividends must be nonnegative.
(define sn.euclidean-quotient-view
  [ev-add Base [ev-int Offset]] [ev-int Divisor] Context ->
    (if (and (= (sn.compare-int Divisor "0") gt)
             (= (sr.integer-status Base Context) yes))
      (let R (sn.view-remainder Offset Divisor)
           Canonical (sn.add-normal Base [ev-int R])
           Original (sn.add-normal Base [ev-int Offset])
        (if (and (= (sn.integer-expression-cut Original "0" Context) at-least)
                 (= (sn.integer-expression-cut Canonical "0" Context) at-least))
          [shift Canonical Divisor (sn.view-integer (sn.divide (sn.add-signed Offset (sn.negate R)) Divisor false))]
          unknown))
      unknown)
  _ _ _ -> unknown)

(define sn.view-remainder
  Offset Divisor ->
    (let R (sn.view-integer (sn.divide Offset Divisor true))
      (if (= (sn.compare-int R "0") lt) (sn.add-signed R Divisor) R)))

(define sn.view-integer
  [ok [ev-int N]] -> N)

\\ Erlang truncating division gives A = (A div D) * D + (A rem D)
\\ for every integer A and every positive literal divisor D.
\\ (Q + K) * D + (R + M) is that same A when K * D + M is zero,
\\ including a negative day count. The clock sum is only reassociated.
(define sn.recover-expression
  [ev-add Left Right] ->
    (sn.recover-added (sn.recover-expression Left) (sn.recover-expression Right))
  Value -> Value)

(define sn.recover-added
  Left Right ->
    (let Recovered (sn.recover-quotient-sum Left Right)
      (if (= Recovered unknown) [ev-add Left Right] Recovered)))

(define sn.recover-quotient-sum
  [ev-var [integer-product Quotient Divisor]] Remainder ->
    (sn.recover-scaled Quotient Divisor Remainder)
    where (not (= (sn.recover-scaled Quotient Divisor Remainder) unknown))
  [ev-var [integer-product Divisor Quotient]] Remainder ->
    (sn.recover-scaled Quotient Divisor Remainder)
    where (and (sn.positive-literal? Divisor)
               (not (= (sn.recover-scaled Quotient Divisor Remainder) unknown)))
  _ _ -> unknown)

(define sn.recover-scaled
  Quotient Divisor Remainder -> (sn.recover-scaled-parts Quotient Divisor Remainder)
    where (sn.positive-literal? Divisor)
  _ _ _ -> unknown)

(define sn.recover-scaled-parts
  [ev-var [integer-tdiv Dividend Divisor]] Divisor
  [ev-var [integer-trem Dividend Divisor]] -> Dividend
  [ev-add [ev-var [integer-tdiv Dividend Divisor]] [ev-int K]] Divisor
  [ev-add [ev-var [integer-trem Dividend Divisor]] [ev-int M]] -> Dividend
    where (sn.literal-offset-cancels? K Divisor M)
  _ _ _ -> unknown)

(define sn.literal-offset-cancels?
  K [ev-int D] M -> (sn.offset-total-cancels? (sn.multiply K D) M)
  _ _ _ -> false)

(define sn.offset-total-cancels?
  [ok [ev-int Product]] M -> (= (sn.add-signed Product M) "0")
  _ _ -> false)

\\ Collapse a complete division sum before viewing so a reassociated clock
\\ is compared as the dividend it denotes.
\\ A view is used only to establish equality, never as an executable term.
\\ Preserve the order of nonliteral summands; distribute literal factors and
\\ collect offsets, with all operands already checked as integers.
(define sn.equality-view
  Expression Context -> (sn.view-sum (sn.recover-expression Expression) "1" Context))

(define sn.view-sum
  [ev-int N] Factor _ -> [view [] (sn.view-integer (sn.multiply N Factor))]
  [ev-add A B] Factor Context ->
    (sn.view-join (sn.view-sum A Factor Context) (sn.view-sum B Factor Context))
  [ev-var [integer-negation A]] Factor Context ->
    (sn.view-sum A (sn.negate Factor) Context)
  [ev-var [integer-product [ev-int N] A]] Factor Context ->
    (sn.view-sum A (sn.view-integer (sn.multiply Factor N)) Context)
  [ev-var [integer-product A [ev-int N]]] Factor Context ->
    (sn.view-sum A (sn.view-integer (sn.multiply Factor N)) Context)
  [ev-var [integer-tdiv A B]] Factor Context ->
    (sn.view-division tdiv A B Factor Context)
  [ev-var [integer-trem A B]] Factor Context ->
    (sn.view-division trem A B Factor Context)
  [ev-var [integer-product A B]] Factor Context ->
    [view [[term [product (sn.equality-view A Context) (sn.equality-view B Context)] Factor]] "0"]
  Value Factor _ -> [view [[term Value Factor]] "0"])

(define sn.view-join
  [view A X] [view B Y] -> [view (append A B) (sn.add-signed X Y)])

(define sn.view-division
  Kind Dividend Divisor Factor Context ->
    (sn.view-division-shift Kind Dividend Divisor Factor Context
      (sn.euclidean-quotient-view Dividend Divisor Context)))

(define sn.view-division-shift
  Kind _ Divisor Factor Context [shift Canonical _ Quotient] ->
    [view [[term [Kind (sn.equality-view Canonical Context) (sn.equality-view Divisor Context)] Factor]]
      (if (= Kind tdiv) (sn.view-integer (sn.multiply Factor Quotient)) "0")]
  Kind Dividend Divisor Factor Context unknown ->
    [view [[term [Kind (sn.equality-view Dividend Context) (sn.equality-view Divisor Context)] Factor]] "0"])

(define sn.radix-split
  [ev-add [ev-var [integer-product Q [ev-int D]]] R] D -> [radix Q R]
  [ev-add [ev-var [integer-product [ev-int D] Q]] R] D -> [radix Q R]
  _ _ -> unknown)

(define sn.radix-valid?
  [radix Q R] D Context ->
    (and (= (sr.integer-status Q Context) yes)
         (and (= (sr.integer-status R Context) yes)
              (and (= (sn.integer-expression-cut Q "0" Context) at-least)
                   (and (= (sn.integer-expression-cut R "0" Context) at-least)
                        (= (sn.integer-expression-cut R D Context) below)))))
  _ _ _ -> false)

(define sn.radix-result
  "div" [radix Q _] _ _ -> [ok Q]
  "rem" [radix _ R] _ _ -> [ok R])

(define sn.remainder-zero?
  Dividend Divisor Context ->
    (and (sn.division-operands? Dividend Divisor Context)
      (and (= (sn.integer-expression-cut [ev-var [integer-trem Dividend Divisor]] "0" Context) at-least)
           (= (sn.integer-expression-cut [ev-var [integer-trem Dividend Divisor]] "1" Context) below))))

(define sn.expression-parity
  [ev-var Name] Context -> (sn.integer-parity Name Context)
  [ev-int Text] _ -> (sn.last-digit-parity (reverse (explode Text)))
  [ev-add Left Right] Context ->
    (sn.sum-parity (sn.expression-parity Left Context) (sn.expression-parity Right Context))
  _ _ -> unknown)

(define sn.last-digit-parity
  [Digit | _] -> (if (element? Digit ["1" "3" "5" "7" "9"]) "1" "0")
  [] -> unknown)

(define sn.sum-parity
  "0" Right -> Right
  Left "0" -> Left
  "1" "1" -> "0"
  _ _ -> unknown)

(define sn.parity-remainder
  unknown -> [blocked "integer remainder requires known parity"]
  Bit -> [ok [ev-int Bit]])

(define sn.zero-bound
  Op _ negative-integer _ _ -> [ok [ev-atom (if (element? Op ["<" ">"]) "true" "false")]]
  Op _ nonnegative-integer _ _ -> [ok [ev-atom (if (element? Op [">=" "=<"]) "true" "false")]]
  Op Value _ false Context ->
    (sn.numeric-order-result Op Value [ev-int "0"] (st.order-in-context Value [ev-int "0"] false Context))
  Op Value _ true Context ->
    (sn.numeric-order-result Op [ev-int "0"] Value (st.order-in-context [ev-int "0"] Value false Context)))
(define sn.add
  Left Right Context ->
    (if (and (= (sr.integer-status Left Context) yes)
             (= (sr.integer-status Right Context) yes))
       (sn.add-integers Left Right Context)
      (if (or (sr.nonnumeric? Left) (sr.nonnumeric? Right))
        (sn.bad)
       [blocked "addition requires a known integer case"])))

(define sn.add-integers
  [ev-var [integer-product [ev-add [ev-var [integer-tdiv A B]] [ev-int "-1"]] B]]
  [ev-add [ev-var [integer-trem A B]] B] Context -> [ok A]
    where (sn.division-operands? A B Context)
  [ev-add [ev-var [integer-trem A B]] B]
  [ev-var [integer-product [ev-add [ev-var [integer-tdiv A B]] [ev-int "-1"]] B]] Context -> [ok A]
    where (sn.division-operands? A B Context)
  [ev-var [integer-trem Dividend Divisor]]
  [ev-var [integer-product [ev-var [integer-tdiv Dividend Divisor]] Divisor]] Context ->
    [ok Dividend] where (sn.division-operands? Dividend Divisor Context)
  [ev-var [integer-trem Dividend Divisor]]
  [ev-var [integer-product Divisor [ev-var [integer-tdiv Dividend Divisor]]]] Context ->
    [ok Dividend] where (sn.division-operands? Dividend Divisor Context)
  [ev-var [integer-product [ev-var [integer-tdiv Dividend Divisor]] Divisor]]
  [ev-var [integer-trem Dividend Divisor]] Context -> [ok Dividend]
    where (sn.division-operands? Dividend Divisor Context)
  [ev-var [integer-product Divisor [ev-var [integer-tdiv Dividend Divisor]]]]
  [ev-var [integer-trem Dividend Divisor]] Context -> [ok Dividend]
    where (sn.division-operands? Dividend Divisor Context)
  Left Right Context ->
    (let Fold (sn.add-product-step Left Right Context)
      (if (= Fold no-fold)
        (let Reverse (sn.add-product-step Right Left Context)
          (if (= Reverse no-fold) [ok (sn.add-normal Left Right)] Reverse))
        Fold)))

(define sn.add-product-step
  Product Value Context ->
    (let Fold (sn.product-step Product Value "1" Context)
      (if (= Fold no-fold) (sn.add-negated-factor Product Value Context) Fold)))

(define sn.add-negated-factor
  Product [ev-var [integer-negation Factor]] Context ->
    (sn.product-step Product Factor "-1" Context)
  _ _ _ -> no-fold)

\\ Only an explicit product with a syntactically repeated, known integer
\\ factor is folded. The ordinary multiplication path preserves unit cases.
(define sn.product-step
  [ev-var [integer-product Factor Count]] Factor Offset Context ->
    (sn.product-step-checked Factor Count Offset Context false)
  [ev-var [integer-product Count Factor]] Factor Offset Context ->
    (sn.product-step-checked Factor Count Offset Context true)
  _ _ _ _ -> no-fold)

(define sn.product-step-checked
  Factor Count Offset Context Swapped ->
    (if (and (= (sr.integer-status Factor Context) yes)
             (= (sr.integer-status Count Context) yes))
      (let Next (sn.add-normal Count [ev-int Offset])
        (if Swapped (sn.numeric "*" [Next Factor] Context)
                    (sn.numeric "*" [Factor Next] Context)))
      no-fold))
(define sn.integer-only?
  Op -> (element? Op ["div" "rem" "bnot" "band" "bor" "bxor" "bsl" "bsr"]))

(define sn.badarith-args?
  [] _ _ -> false
  [Value | More] Context IntegerOnly ->
    (or (and IntegerOnly (= (sr.integer-status Value Context) no))
        (or (sr.nonnumeric-in-context? Value Context)
            (sn.badarith-args? More Context IntegerOnly))))
(define sn.rounding-unknown
  Value Context ->
    (if (sr.nonnumeric-in-context? Value Context) [error "error" [ev-atom "badarg"]]
      [blocked "rounding requires a known numeric case"]))
(define sn.negated-integer
  [ev-int Text] -> [ev-int (sn.negate Text)]
  [ev-var [integer-negation Value]] -> Value
  [ev-add Value [ev-int Offset]] ->
    (sn.add-normal (sn.negated-integer Value) [ev-int (sn.negate Offset)])
  [ev-add Left Right] ->
    (sn.add-normal (sn.negated-integer Left) (sn.negated-integer Right))
  Value -> [ev-var [integer-negation Value]])

(define sn.multiply-unit
  _ "0" -> [ok [ev-int "0"]]
  Value "1" -> [ok Value]
  Value "-1" -> [ok (sn.negated-integer Value)])
(define sn.multiply
  A B -> (let A (sn.canonical A) B (sn.canonical B)
    (let M (sn.multiply-mag (sn.mag A) (sn.mag B))
      (if (or (= M "0") (= (sn.sign A) (sn.sign B))) [ok [ev-int M]]
        [ok [ev-int (cn "-" M)]]))))
(define sn.mul-digit-rev
  [] _ Carry -> (if (= Carry 0) [] [(sn.digit-string Carry)])
  [A | As] N Carry -> (let Total (+ (* (sn.digit A) N) Carry)
    [(sn.digit-string (sn.small-rem Total)) | (sn.mul-digit-rev As N (sn.small-quot Total))]))
(define sn.small-quot
  N -> (if (< N 10) 0 (+ 1 (sn.small-quot (- N 10)))))
(define sn.small-rem
  N -> (if (< N 10) N (sn.small-rem (- N 10))))
(define sn.multiply-mag
  A B -> (sn.multiply-mag-loop (sn.rev (sn.chars B) []) A "0"))
(define sn.multiply-mag-loop
  [] _ Total -> Total
  [Digit | More] A Total -> (let Part (sn.zeroes (sn.str-chars (sn.rev (sn.mul-digit-rev (sn.rev (sn.chars A) []) (sn.digit Digit) 0) [])))
    (sn.multiply-mag-loop More (cn A "0") (sn.add-mag Total Part))))
\\ The extreme encodings bound all finite floats inclusively. A strict
\\ comparison toward the outside is false even when both operands coincide.
(define sn.finite-float-endpoint
  "=<" lt -> [ok [ev-atom "true"]]
  ">=" gt -> [ok [ev-atom "true"]]
  _ _ -> [ok [ev-atom "false"]])

\\ Relations are created only by a checked, exhaustive integer case split.
(define sn.factor-product-lower?
  Factor Count Context ->
    (and (sn.exact-integer? Factor Context)
      (and (sn.exact-integer? Count Context)
        (and (= (sn.integer-expression-cut Factor "0" Context) at-least)
             (= (sn.integer-expression-cut Count "1" Context) at-least)))))

(define sn.exact-integer?
  [ev-int Text] _ ->
    (and (string? Text) (and (sr.decimal? Text) (= Text (sr.canonical-int Text))))
  [ev-var [integer-product Left Right]] Context ->
    (and (sn.exact-integer? Left Context) (sn.exact-integer? Right Context))
  [ev-var [integer-negation Value]] Context -> (sn.exact-integer? Value Context)
  [ev-add Left Right] Context ->
    (and (sn.exact-integer? Left Context) (sn.exact-integer? Right Context))
  Value Context -> (= (sr.integer-status Value Context) yes))

(define sn.integer-relation
  Left Right [[integer-relation Left Right Sign] | _] -> Sign
  Left Right [[integer-relation Right Left below] | _] -> above
  Left Right [[integer-relation Right Left equal] | _] -> equal
  Left Right [_ | More] -> (sn.integer-relation Left Right More)
  _ _ [] -> unknown)

(define sn.integer-expression-relation
  Left Right [[integer-expression-relation L R Sign] | More] ->
    (if (and (sn.same-linear-value? Left L) (sn.same-linear-value? Right R))
        Sign
        (sn.integer-expression-relation Left Right More))
  Left Right [_ | More] -> (sn.integer-expression-relation Left Right More)
  _ _ [] -> unknown)

(define sn.same-linear-value?
  Left Right ->
    (sn.same-linear-terms? (sn.linear-difference Left Right)))

(define sn.same-linear-terms?
  [terms [] "0"] -> true
  _ -> false)

(define sn.linear-order
  Left Right Context ->
    (let Cut (sn.linear-order-cut (sn.linear-difference Left Right) Context)
      (if (= Cut unknown)
        (sn.scoped-difference-cut [ev-add Left (sn.negated-integer Right)] "0" Context)
        Cut)))

(define sn.linear-comparison
  Op Left Right Context ->
    (if (element? Op ["<" ">="])
      (sn.relation-comparison Op (sn.linear-order Left Right Context))
      (sn.reverse-relation-comparison Op (sn.linear-order Right Left Context))))

(define sn.linear-order-cut
  [terms [] Offset] _ -> (if (= (sn.compare-int Offset "0") lt) below at-least)
  [terms [[ev-var [integer-negation Value]]] Offset] Context ->
    (sn.flip-integer-cut (sn.integer-expression-cut Value (sn.add-signed Offset "1") Context))
  [terms [Value] Offset] Context ->
    (sn.integer-expression-cut Value (sn.negate Offset) Context)
  _ _ -> unknown)

(define sn.flip-integer-cut
  below -> at-least
  at-least -> below
  _ -> unknown)

\\ Compare A*Step + First - B*Step with First + C*Step.
\\ The factors are runtime integer expressions, never certificate syntax.
(define sn.same-stride-offset?
  [ev-add Product [ev-add First [ev-var [integer-negation Removed]]]]
  [ev-add First Target] ->
    (sn.cancel-stride? Product Removed Target)
  [ev-add [ev-add Product First] [ev-var [integer-negation Removed]]]
  [ev-add First Target] ->
    (sn.cancel-stride? Product Removed Target)
  _ _ -> false)

(define sn.cancel-stride?
  [ev-var [integer-product Step A]] [ev-var [integer-product B Step]]
  [ev-var [integer-product C Step]] ->
    (sn.same-linear-value? A [ev-add B C])
  _ _ _ -> false)

(define sn.reverse-relation-comparison
  ">" below -> [ok [ev-atom "true"]]
  "=<" below -> [ok [ev-atom "false"]]
  ">=" below -> [ok [ev-atom "true"]]
  "<" below -> [ok [ev-atom "false"]]
  ">" at-least -> [ok [ev-atom "false"]]
  "=<" at-least -> [ok [ev-atom "true"]]
  _ _ -> unknown)

(define sn.relation-comparison
  "<" equal -> [ok [ev-atom "false"]]
  "=<" equal -> [ok [ev-atom "true"]]
  ">" equal -> [ok [ev-atom "false"]]
  ">=" equal -> [ok [ev-atom "true"]]
  "<" above -> [ok [ev-atom "false"]]
  "=<" above -> [ok [ev-atom "false"]]
  ">" above -> [ok [ev-atom "true"]]
  ">=" above -> [ok [ev-atom "true"]]
  "<" below -> [ok [ev-atom "true"]]
  ">=" below -> [ok [ev-atom "false"]]
  "=<" below -> [ok [ev-atom "true"]]
  ">" below -> [ok [ev-atom "false"]]
  "<" at-least -> [ok [ev-atom "false"]]
  ">=" at-least -> [ok [ev-atom "true"]]
  _ _ -> unknown)

(define sn.numeric-order-result
  "min" _ _ unknown -> [blocked "min or max requires the complete term order"]
  "max" _ _ unknown -> [blocked "min or max requires the complete term order"]
  _ _ _ unknown -> [blocked "term comparison requires the complete term order"]
  "min" Left Right Order -> [ok (if (= Order gt) Right Left)]
  "max" Left Right Order -> [ok (if (= Order lt) Right Left)]
  Op _ _ Order -> (sn.compare-result Op Order))

(define sn.compare-number
  Same Same -> eq
  [ev-int A] [ev-int B] -> (sn.compare-int A B)
  [ev-int A] [ev-float Sign Exp Fraction] -> (sn.compare-integer-float A Sign Exp Fraction)
  [ev-float Sign Exp Fraction] [ev-int A] -> (sn.reverse-order (sn.compare-integer-float A Sign Exp Fraction))
  [ev-float _ "0" "0"] [ev-float _ "0" "0"] -> eq
  [ev-float AS AE AF] [ev-float BS BE BF] ->
    (let ExponentOrder (sn.mag-compare AE BE)
         Magnitude (if (= ExponentOrder eq) (sn.mag-compare AF BF) ExponentOrder)
         NegativeA (and (= AS jtrue) (not (and (= AE "0") (= AF "0"))))
         NegativeB (and (= BS jtrue) (not (and (= BE "0") (= BF "0"))))
      (sn.signed-order NegativeA NegativeB Magnitude))
  _ _ -> unknown)

(define sn.reverse-order
  lt -> gt
  gt -> lt
  Order -> Order)

(define sn.signed-order
  true false _ -> lt
  false true _ -> gt
  true true Magnitude -> (sn.reverse-order Magnitude)
  false false Magnitude -> Magnitude)

(define sn.compare-result
  "<" lt -> [ok [ev-atom "true"]]
  "=<" lt -> [ok [ev-atom "true"]]
  "=<" eq -> [ok [ev-atom "true"]]
  ">" gt -> [ok [ev-atom "true"]]
  ">=" gt -> [ok [ev-atom "true"]]
  ">=" eq -> [ok [ev-atom "true"]]
  _ _ -> [ok [ev-atom "false"]])
(define sn.negate
  "0" -> "0"
  (@s"-" More) -> More
  A -> (cn "-" A))
(define sn.divide
  A B WantRem -> (let A (sn.canonical A) B (sn.canonical B)
    (if (= B "0") (sn.bad)
    (let Pair (sn.div-mag (sn.mag A) (sn.mag B))
      (let Q (hd Pair) R (hd (tl Pair))
        (if WantRem
          [ok [ev-int (if (= R "0") "0" (if (= (sn.sign A) "-") (cn "-" R) R))]]
          [ok [ev-int (if (= Q "0") "0" (if (= (sn.sign A) (sn.sign B)) Q (cn "-" Q)))]]))))))
(define sn.bits-mag
  "0" -> []
  N -> (let QR (sn.div-mag N "2")
        [(sn.digit (pos (hd (tl QR)) 0)) | (sn.bits-mag (hd QR))]))
(define sn.pad-bits
  [] 0 -> []
  [] Width -> [0 | (sn.pad-bits [] (- Width 1))]
  [B | More] Width -> [B | (sn.pad-bits More (- Width 1))])
(define sn.bits-not
  [] -> []
  [0 | More] -> [1 | (sn.bits-not More)]
  [1 | More] -> [0 | (sn.bits-not More)])
(define sn.bits-plus-one
  [] -> [1]
  [0 | More] -> [1 | More]
  [1 | More] -> [0 | (sn.bits-plus-one More)])
(define sn.signed-bits
  N Width -> (let Bits (sn.pad-bits (sn.bits-mag (sn.mag N)) Width)
    (if (= (sn.sign N) "-") (sn.pad-bits (sn.bits-plus-one (sn.bits-not Bits)) Width) Bits)))
(define sn.bits-op
  [] [] _ -> []
  [A | As] [B | Bs] "and" -> [(if (and (= A 1) (= B 1)) 1 0) | (sn.bits-op As Bs "and")]
  [A | As] [B | Bs] "or" -> [(if (or (= A 1) (= B 1)) 1 0) | (sn.bits-op As Bs "or")]
  [A | As] [B | Bs] "xor" -> [(if (not (= A B)) 1 0) | (sn.bits-op As Bs "xor")])
(define sn.bits-value
  [] -> "0"
  [B | More] -> (sn.add-signed (sn.multiply-mag (sn.bits-value More) "2") (sn.digit-string B)))
(define sn.bitwise
  A B Op -> (let A (sn.canonical A) B (sn.canonical B)
    (let ABits (sn.bits-mag (sn.mag A)) BBits (sn.bits-mag (sn.mag B))
    (let Width (+ 1 (if (> (length ABits) (length BBits)) (length ABits) (length BBits)))
    (let Result (sn.bits-op (sn.signed-bits A Width) (sn.signed-bits B Width) Op)
      (if (= (hd (sn.rev Result [])) 0) (sn.bits-value Result)
        (let Magnitude (sn.bits-value (sn.pad-bits (sn.bits-plus-one (sn.bits-not Result)) Width))
          (if (= Magnitude "0") "0" (cn "-" Magnitude)))))))))
(define sn.small-from-mag
  S -> (sn.small-from-chars (sn.chars S) 0))
(define sn.small-from-chars
  [] Acc -> Acc
  [C | More] Acc -> (sn.small-from-chars More (+ (* Acc 10) (sn.digit C))))
(define sn.small-decimal
  N -> (if (< N 10) (sn.digit-string N)
    (cn (sn.small-decimal (sn.small-quot N)) (sn.digit-string (sn.small-rem N)))))
(define sn.double-mag
  "0" -> "0"
  N -> (sn.multiply-mag N "2"))
(define sn.left-shift-mag
  N 0 -> N
  N Count -> (sn.left-shift-mag (sn.double-mag N) (- Count 1)))
\\ A finite binary64 is a signed significand times a power of two.
\\ Compare integer values using decimal string arithmetic without host floats.
(define sn.integer-to-float
  "0" -> [ok [ev-float jfalse "0" "0"]]
  Integer ->
    (let Magnitude (sn.mag Integer)
         Sign (if (= (sn.sign Integer) "-") jtrue jfalse)
      (if (> (length (sn.chars Magnitude)) 309)
        [error "error" [ev-atom "badarg"]]
        (let Bits (sn.bits-mag Magnitude)
             Width (length Bits)
          (if (> Width 1024) [error "error" [ev-atom "badarg"]]
            (sn.integer-to-float-encode Sign Width (sn.integer-significand Bits Width)))))))

(define sn.integer-significand
  Bits Width ->
    (if (<= Width 53)
      (sn.left-shift-mag (sn.bits-value Bits) (- 53 Width))
      (sn.round-significand Bits (- Width 53) false)))

\\ Round the retained 53 bits to nearest, breaking ties toward an even low bit.
(define sn.round-significand
  [Guard] 1 Sticky -> (if (and (= Guard 1) Sticky) "1" "0")
  [Guard | Retained] 1 Sticky ->
    (let Significand (sn.bits-value Retained)
      (if (and (= Guard 1) (or Sticky (= (hd Retained) 1)))
        (sn.add-mag Significand "1")
        Significand))
  [Bit | Rest] Count Sticky ->
    (sn.round-significand Rest (- Count 1) (or Sticky (= Bit 1))))

(define sn.integer-to-float-encode
  Sign Width "9007199254740992" -> (sn.integer-to-float-encode Sign (+ Width 1) "4503599627370496")
  _ 1025 _ -> [error "error" [ev-atom "badarg"]]
  Sign Width Significand ->
    [ok [ev-float Sign (sn.small-decimal (+ Width 1022))
                  (sn.sub-mag Significand "4503599627370496")]])

(define sn.float-arithmetic
  Op Left Right -> (sn.float-operands Op (sn.float-operand Left) (sn.float-operand Right)))

(define sn.float-operand
  [ev-int Integer] -> (sn.float-converted (sn.integer-to-float Integer))
  [ev-float Sign Exp Fraction] -> (sn.float-dyadic Sign Exp Fraction)
  Value -> (if (sr.nonnumeric? Value) invalid unknown))

(define sn.float-converted
  [ok [ev-float Sign Exp Fraction]] -> (sn.float-dyadic Sign Exp Fraction)
  _ -> invalid)

(define sn.float-dyadic
  Sign "0" Fraction -> [dyadic Sign Fraction -1074]
  Sign Exponent Fraction ->
    [dyadic Sign (sn.add-mag Fraction "4503599627370496")
                 (- (sn.small-from-mag Exponent) 1075)])

(define sn.float-operands
  _ invalid _ -> (sn.bad)
  _ _ invalid -> (sn.bad)
  "+" [dyadic LS LM LP] [dyadic RS RM RP] -> (sn.add-dyadics LS LM LP RS RM RP)
  "-" [dyadic LS LM LP] [dyadic RS RM RP] ->
    (sn.add-dyadics LS LM LP (if (= RS jtrue) jfalse jtrue) RM RP)
  "*" [dyadic LS LM LP] [dyadic RS RM RP] ->
    (sn.pack-dyadic (if (= LS RS) jfalse jtrue) (sn.multiply-mag LM RM) (+ LP RP))
  "/" [dyadic LS LM LP] [dyadic RS RM RP] ->
    (sn.divide-dyadics (if (= LS RS) jfalse jtrue) LM RM (- LP RP))
  _ _ _ -> [blocked "float arithmetic requires concrete numbers"])

(define sn.add-dyadics
  LS "0" _ RS "0" _ -> (sn.pack-dyadic (if (= LS RS) LS jfalse) "0" 0)
  _ "0" _ RS RM RP -> (sn.pack-dyadic RS RM RP)
  LS LM LP _ "0" _ -> (sn.pack-dyadic LS LM LP)
  LS LM LP RS RM RP ->
    (let Power (if (< LP RP) LP RP)
         Left (sn.signed-mag LS (sn.left-shift-mag LM (- LP Power)))
         Right (sn.signed-mag RS (sn.left-shift-mag RM (- RP Power)))
         Sum (sn.add-signed Left Right)
      (sn.pack-dyadic (if (= (sn.sign Sum) "-") jtrue jfalse) (sn.mag Sum) Power)))

(define sn.signed-mag
  jtrue Magnitude -> (sn.negate Magnitude)
  _ Magnitude -> Magnitude)

(define sn.pack-dyadic
  Sign "0" _ -> [ok [ev-float Sign "0" "0"]]
  Sign Magnitude Power ->
    (let Bits (sn.bits-mag Magnitude)
         Width (length Bits)
         Exponent (+ Power (- Width 1))
      (if (< Exponent -1022)
        (sn.pack-subnormal Sign Bits Width (+ Power 1074))
        (if (> Exponent 1023)
          (sn.bad)
          (sn.float-pack-result
            (sn.integer-to-float-encode Sign (+ Exponent 1) (sn.integer-significand Bits Width)))))))

(define sn.float-pack-result
  [ok Value] -> [ok Value]
  _ -> (sn.bad))

(define sn.pack-subnormal
  Sign Bits Width Shift ->
    (let Fraction (if (>= Shift 0) (sn.left-shift-mag (sn.bits-value Bits) Shift)
                     (if (> (- 0 Shift) Width) "0"
                       (sn.round-significand Bits (- 0 Shift) false)))
      (sn.subnormal-result Sign Fraction)))

(define sn.subnormal-result
  Sign "4503599627370496" -> [ok [ev-float Sign "1" "0"]]
  Sign Fraction -> [ok [ev-float Sign "0" Fraction]])

(define sn.divide-dyadics
  _ _ "0" _ -> (sn.bad)
  Sign "0" _ _ -> (sn.subnormal-result Sign "0")
  Sign Numerator Denominator Power ->
    (let Delta (- (length (sn.bits-mag Numerator)) (length (sn.bits-mag Denominator)))
         Order (if (< Delta 0)
                  (sn.mag-compare (sn.left-shift-mag Numerator (- 0 Delta)) Denominator)
                  (sn.mag-compare Numerator (sn.left-shift-mag Denominator Delta)))
         Exponent (+ Power (if (= Order lt) (- Delta 1) Delta))
      (sn.pack-quotient Sign Numerator Denominator Power Exponent)))

(define sn.pack-quotient
  Sign Numerator Denominator Power Exponent ->
    (if (> Exponent 1023) (sn.bad)
      (if (< Exponent -1075) (sn.subnormal-result Sign "0")
        (if (< Exponent -1022)
          (sn.subnormal-result Sign (sn.round-quotient Numerator Denominator (+ Power 1074)))
          (sn.float-pack-result
            (sn.integer-to-float-encode Sign (+ Exponent 1)
              (sn.round-quotient Numerator Denominator (+ (- Power Exponent) 52))))))))

(define sn.decimal-to-float
  Sign "0" _ -> (sn.subnormal-result Sign "0")
  Sign Mantissa Scale ->
    (let DigitCount (length (sn.chars Mantissa))
         Order (sn.add-signed Scale (sn.small-decimal (- DigitCount 1)))
      (cond ((= (sn.compare-int Order "308") gt) [error "error" [ev-atom "badarg"]])
            ((= (sn.compare-int Order "-324") lt) (sn.subnormal-result Sign "0"))
            ((> DigitCount 1024) [blocked "float mantissa exceeds the Shen resource budget"])
            (true (sn.decimal-to-float-ratio Sign Mantissa Scale)))))

(define sn.decimal-to-float-ratio
  Sign Mantissa Scale ->
    (let Zeroes (sn.str-chars (st.repeat (sn.small-from-mag (sn.mag Scale)) "0" []))
         Result (if (= (sn.sign Scale) "-")
                  (sn.divide-dyadics Sign Mantissa (cn "1" Zeroes) 0)
                  (sn.divide-dyadics Sign (cn Mantissa Zeroes) "1" 0))
      (sn.decimal-float-result Result)))

(define sn.decimal-float-result
  [error _ _] -> [error "error" [ev-atom "badarg"]]
  Result -> Result)

(define sn.round-quotient
  Numerator Denominator Shift ->
    (let Dividend (if (< Shift 0) Numerator (sn.left-shift-mag Numerator Shift))
         Divisor (if (< Shift 0) (sn.left-shift-mag Denominator (- 0 Shift)) Denominator)
         QR (sn.div-mag Dividend Divisor)
         Q (hd QR)
         Half (sn.mag-compare (sn.double-mag (hd (tl QR))) Divisor)
      (if (or (= Half gt) (and (= Half eq) (= (hd (tl (sn.div-mag Q "2"))) "1")))
        (sn.add-mag Q "1")
        Q)))

(define sn.math-round
  Op [ev-int Integer] -> (sn.math-round-converted Op (sn.integer-to-float Integer))
  Op [ev-float Sign Exponent Fraction] ->
    (if (= (sn.compare-int Exponent "1075") lt)
      (sn.math-round-result Sign (sn.round-float Op Sign Exponent Fraction))
      [ok [ev-float Sign Exponent Fraction]])
  _ Value ->
    (if (sr.nonnumeric? Value) [error "error" [ev-atom "badarg"]]
      [blocked "math rounding requires a concrete number"]))

(define sn.math-round-converted
  Op [ok Value] -> (sn.math-round Op Value)
  _ _ -> (sn.bad))

(define sn.math-round-result
  Sign [ok [ev-int "0"]] -> (sn.subnormal-result Sign "0")
  _ [ok [ev-int Integer]] -> (sn.float-pack-result (sn.integer-to-float Integer)))

(define sn.round-float
  Op Sign Exponent Fraction ->
    (let Negative (= Sign jtrue)
         Significand (if (= Exponent "0") Fraction (sn.add-mag Fraction "4503599627370496"))
         Power (if (= Exponent "0") -1074 (- (sn.small-from-mag Exponent) 1075))
         Rounded (sn.round-float-mag Op Negative Significand Power)
      [ok [ev-int (if Negative (sn.negate Rounded) Rounded)]]))

(define sn.round-float-mag
  _ _ "0" _ -> "0"
  Op Negative Significand Power ->
    (if (>= Power 0) (sn.left-shift-mag Significand Power)
      (if (< Power -53)
        (sn.round-float-parts Op Negative "0" true false)
        (let Divisor (sn.left-shift-mag "1" (- 0 Power))
             QR (sn.div-mag Significand Divisor)
             Remainder (hd (tl QR))
             HalfOrMore (not (= (sn.mag-compare (sn.double-mag Remainder) Divisor) lt))
          (sn.round-float-parts Op Negative (hd QR) (not (= Remainder "0")) HalfOrMore)))))

(define sn.round-float-parts
  "floor" true Quotient true _ -> (sn.add-mag Quotient "1")
  "ceil" false Quotient true _ -> (sn.add-mag Quotient "1")
  "round" _ Quotient _ true -> (sn.add-mag Quotient "1")
  _ _ Quotient _ _ -> Quotient)

(define sn.equal-integer-float
  Integer Sign Exponent Fraction ->
    (if (= (sn.compare-integer-float Integer Sign Exponent Fraction) eq) yes no))

(define sn.compare-integer-float
  Integer _ "0" "0" -> (sn.compare-int Integer "0")
  Integer Sign Exponent Fraction ->
    (let NegativeInteger (= (sn.sign Integer) "-")
         NegativeFloat (= Sign jtrue)
      (if (= NegativeInteger NegativeFloat)
        (sn.signed-order NegativeInteger NegativeFloat
          (sn.compare-integer-float-mag (sn.mag Integer) Exponent Fraction))
        (sn.signed-order NegativeInteger NegativeFloat eq))))

(define sn.compare-integer-float-mag
  "0" _ _ -> lt
  _ "0" _ -> gt
  Integer Exponent Fraction ->
    (let Power (- (sn.small-from-mag Exponent) 1075)
         Significand (sn.add-mag Fraction "4503599627370496")
      (if (< Power -52) gt
        (if (< Power 0)
          (sn.mag-compare (sn.left-shift-mag Integer (- 0 Power)) Significand)
          (sn.mag-compare Integer (sn.left-shift-mag Significand Power))))))

\\ OTP keyfind casts small integer keys to binary64 before matching float fields.
(define sn.round-small-float-key
  Integer ->
    (let Rounded (sn.round-small-float-mag (sn.mag Integer) "18014398509481984" "2")
      (if (= (sn.sign Integer) "-") (cn "-" Rounded) Rounded)))

(define sn.round-small-float-mag
  Magnitude Ceiling Unit ->
    (if (= (sn.mag-compare Magnitude Ceiling) lt)
      (sn.multiply-mag (sn.round-quotient Magnitude Unit 0) Unit)
      (sn.round-small-float-mag Magnitude (sn.double-mag Ceiling) (sn.double-mag Unit))))

(define sn.left-shift
  N Count -> (let Value (sn.canonical N)
    (if (= (sn.mag Value) "0") [ok [ev-int "0"]]
      (if (= (sn.mag-compare Count "4096") gt)
        [blocked "left shift exceeds the Shen resource budget"]
        (let Magnitude (sn.left-shift-mag (sn.mag Value) (sn.small-from-mag Count))
          [ok [ev-int (if (not (= (sn.sign Value) "-")) Magnitude (cn "-" Magnitude))]])))))
(define sn.half-mag
  N RoundUp -> (let Pair (sn.div-mag N "2")
    (if (and RoundUp (not (= (hd (tl Pair)) "0"))) (sn.add-mag (hd Pair) "1") (hd Pair))))
(define sn.right-shift-loop
  N 0 RoundUp -> N
  N Count RoundUp -> (sn.right-shift-loop (sn.half-mag N RoundUp) (- Count 1) RoundUp))
(define sn.right-shift
  N Count -> (let Value (sn.canonical N)
    (if (= (sn.mag Value) "0") [ok [ev-int "0"]]
    (let Bits (sn.bits-mag (sn.mag Value))
      (if (not (= (sn.mag-compare Count (sn.small-decimal (length Bits))) lt))
        [ok [ev-int (if (= (sn.sign Value) "-") "-1" "0")]]
        (let Magnitude (sn.right-shift-loop (sn.mag Value) (sn.small-from-mag Count) (= (sn.sign Value) "-"))
          [ok [ev-int (if (or (= Magnitude "0") (not (= (sn.sign Value) "-"))) Magnitude (cn "-" Magnitude))]]))))))
(define sn.shift
  "bsl" N Count -> (if (= (sn.sign Count) "-") (sn.right-shift N (sn.mag Count)) (sn.left-shift N (sn.mag Count)))
  "bsr" N Count -> (if (= (sn.sign Count) "-") (sn.left-shift N (sn.mag Count)) (sn.right-shift N (sn.mag Count)))
  _ _ _ -> (sn.bad))
(define sn.div-mag
  A B -> (sn.div-loop (sn.chars A) B "" ""))
(define sn.div-loop
  [] _ Q R -> [ (sn.zeroes Q) (sn.zeroes R) ]
  [D | More] B Q R -> (let Next (sn.zeroes (cn R D))
    (let QR (sn.div-digit Next B 0)
      (sn.div-loop More B (cn Q (sn.digit-string (hd QR))) (hd (tl QR)))) ))
(define sn.div-digit
  R B N -> (let C (sn.mag-compare R B)
    (if (= C lt) [N R]
      (if (= N 9) [9 (sn.sub-mag R B)]
        (sn.div-digit (sn.sub-mag R B) B (+ N 1))))))
(define sn.builtin
  Name Args Context -> (sn.numeric Name Args Context))

\\ Checked =< facts are the only order edges. A true fact is a forward edge.
\\ A false fact is only the opposite true edge. Missing and non-boolean
\\ comparisons are undecided and are not ordered.
(define sn.le-false-fact?
  Left Right [[returns "Erlang.erlang" "=<" [Left Right] [ev-atom "false"]] | _] -> true
  Left Right [_ | More] -> (sn.le-false-fact? Left Right More)
  _ _ [] -> false)

(define sn.le-decision
  Left Right Facts ->
    (let Proved (sn.le-proved? Left Right Facts)
         Denied (sn.le-false-fact? Left Right Facts)
      (if (and Proved Denied) unknown
        (if Proved true
          (if Denied false unknown)))))

(define sn.flip-decision
  true -> false
  false -> true
  _ -> unknown)

(define sn.le-proved?
  Left Right Facts -> (sn.le-proved-from? Left Right Facts []))

(define sn.le-proved-from?
  Left Right Facts Seen ->
    (if (element? Left Seen) false
      (sn.le-follow? Left Right Facts Facts [Left | Seen])))

(define sn.le-follow?
  _ _ [] _ _ -> false
  Left Right [[returns "Erlang.erlang" "=<" [Left Mid] [ev-atom "true"]] | More] Facts Seen ->
    (if (sn.le-arrived? Mid Right Facts Seen) true
      (sn.le-follow? Left Right More Facts Seen))
  Left Right [[returns "Erlang.erlang" "=<" [Mid Left] [ev-atom "false"]] | More] Facts Seen ->
    (if (sn.le-arrived? Mid Right Facts Seen) true
      (sn.le-follow? Left Right More Facts Seen))
  Left Right [_ | More] Facts Seen ->
    (sn.le-follow? Left Right More Facts Seen))

(define sn.le-arrived?
  Right Right _ _ -> true
  Mid Right Facts Seen -> (sn.le-proved-from? Mid Right Facts Seen))
