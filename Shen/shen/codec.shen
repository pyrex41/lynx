\\ Lossless JSON string transport as validated UTF-8 bytes, tagged jb.
\\ Shen/JIT's n->string is byte-oriented below 256, so Unicode scalar lists
\\ are NOT a safe encoding: distinct strings could otherwise collide.
\\ The reader never evaluates supplied data or invokes its macro expander.

(define lj.byte?
  N -> (and (integer? N) (and (>= N 0) (<= N 255))))

(define lj.continuation?
  N -> (and (lj.byte? N) (and (>= N 128) (<= N 191))))

(define lj.utf8?
  [] -> true
  [B | More] ->
    (and (lj.byte? B)
      (cond
        ((< B 128) (lj.utf8? More))
        ((and (>= B 194) (<= B 223)) (lj.utf8-2? More))
        ((and (>= B 224) (<= B 239)) (lj.utf8-3? B More))
        ((and (>= B 240) (<= B 244)) (lj.utf8-4? B More))
        (true false)))
  _ -> false)

(define lj.utf8-2?
  [B | More] -> (and (lj.continuation? B) (lj.utf8? More))
  _ -> false)

(define lj.utf8-3?
  A [B C | More] ->
    (and (and (lj.continuation? B) (lj.continuation? C))
      (and (and (if (= A 224) (>= B 160) true)
                (if (= A 237) (<= B 159) true))
           (lj.utf8? More)))
  _ _ -> false)

(define lj.utf8-4?
  A [B C D | More] ->
    (and (and (lj.continuation? B)
              (and (lj.continuation? C) (lj.continuation? D)))
      (and (and (if (= A 240) (>= B 144) true)
                (if (= A 244) (<= B 143) true))
           (lj.utf8? More)))
  _ _ -> false)

(define lj.bytes-string
  [] -> ""
  [Byte | More] -> (cn (n->string Byte) (lj.bytes-string More)))

(define lj.decode-json
  [jb Bytes] ->
    (if (lj.utf8? Bytes) (lj.bytes-string Bytes)
        (simple-error "invalid UTF-8 byte string in JSON transport"))
  [Head | Tail] -> [(lj.decode-json Head) | (lj.decode-json Tail)]
  [] -> []
  Other -> Other)
