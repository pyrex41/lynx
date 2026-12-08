#lang rosette

;; Bounded falsifier for Lynx laws.
;;
;; A development-only tool: it searches for inputs that make a law false before
;; any time is spent on its Lean proof. It reads the JSON that Lynx sends to
;; Lean, runs each pure `ensures:` law on inputs of bounded shape whose integers
;; and booleans are symbolic, and asks the solver for values that satisfy
;; `requires` and break `ensures`.
;;
;;     racket rosette/falsifier.rkt translation.json [seconds]
;;
;; It prints one line per law:
;;
;;     [FAIL (counterexample)] Mod.law: x = 3, list = [0, 1] -- why
;;     [PASS (bounded)] Mod.law
;;     [PARTIAL] Mod.law: no counterexample; not modelled: ...
;;     [SKIP] Mod.law: reason
;;
;; A FAIL is a run in which every step is modelled, so it is a counterexample
;; of the translated program. A PASS only says that no input within the bounds
;; breaks the law; the proof is still Lean's. Anything the model does not cover
;; ends that path as "not modelled" and never as a failure.
;;
;; How it runs. Terms keep a concrete shape; only integers and booleans are
;; symbolic. The evaluator is written in continuation-passing style and forks
;; by hand where a symbolic condition decides control, keeping the condition of
;; the current path in `path-cond`. Rosette therefore never merges states: it
;; supplies the symbolic integers and booleans and the solver. Comparisons and
;; boolean operators stay formulas (`t-bool`) and fork only when matched on.

(require json
         rosette/solver/smt/z3
         "concurrent.rkt")

;; ---------------------------------------------------------------------------
;; Terms
;; ---------------------------------------------------------------------------

(struct t-int (v) #:transparent)          ; v: an integer, possibly symbolic
(struct t-bool (f) #:transparent)         ; the atoms true and false; f: a formula
(struct t-atom (name) #:transparent)      ; any other atom; name: a string
(struct t-nil () #:transparent)
(struct t-cons (hd tl) #:transparent)
(struct t-tuple (elems) #:transparent)    ; elems: a list
(struct t-map (entries) #:transparent)    ; list of (key . value), keys distinct
(struct t-bits (bytes last) #:transparent) ; bitstring; bytes may be symbolic ints 0..255
(struct t-float (json) #:transparent)     ; a literal float, opaque
(struct t-fun (external module name arity captures) #:transparent)
(struct t-pid (id) #:transparent)         ; process identifier
(struct t-ref (id) #:transparent)         ; unique reference
(struct t-exn (class reason) #:transparent) ; the raw exception of a handler
(struct t-values (vs) #:transparent)      ; several Core values

;; What a computation gives its continuation.
(struct r-ok (v) #:transparent)
(struct r-exn (class reason) #:transparent)

(define (mk-atom name)
  (cond [(string=? name "true") (t-bool #t)]
        [(string=? name "false") (t-bool #f)]
        [else (t-atom name)]))

(define (all-of fs) (foldl (lambda (f acc) (&& acc f)) #t fs))
(define (any-of fs) (foldl (lambda (f acc) (|| acc f)) #f fs))
(define (f-iff a b) (|| (&& a b) (&& (! a) (! b))))
(define (c-false? f) (if (term? f) #f (not f)))

(define (term->list t)
  (let loop ([t t] [acc '()])
    (cond [(t-nil? t) (reverse acc)]
          [(t-cons? t) (loop (t-cons-tl t) (cons (t-cons-hd t) acc))]
          [else #f])))

(define (list->term xs tail)
  (foldr (lambda (x acc) (t-cons x acc)) tail xs))

(define (replace-at xs i v)
  (if (= i 0)
      (cons v (cdr xs))
      (cons (car xs) (replace-at (cdr xs) (- i 1) v))))

(define (remove-at xs i)
  (if (= i 0)
      (cdr xs)
      (cons (car xs) (remove-at (cdr xs) (- i 1)))))

(define (take-up-to xs n)
  (if (or (null? xs) (<= n 0))
      '()
      (cons (car xs) (take-up-to (cdr xs) (- n 1)))))

(define (join strs sep)
  (cond [(null? strs) ""]
        [(null? (cdr strs)) (car strs)]
        [else (string-append (car strs) sep (join (cdr strs) sep))]))

;; ---------------------------------------------------------------------------
;; Paths
;; ---------------------------------------------------------------------------

(define max-path-calls 400)   ; calls along one path
(define max-steps 300000)     ; calls for one law, over all its paths
(define max-interleavings 16) ; concurrent yield points per path
(define solver-timeout-ms 2000) ; per-query Z3 timeout in ms
(define prune-after 8)        ; forks on a path before each side is checked
(define max-combos 250)       ; input shapes tried for one law

(define path-cond #t)
(define path-forks 0)
(define path-calls 0)
(define explored-paths 0)          ; feasible ensures paths explored for current law
(define server-mode? #f)           ; --server persistent worker mode
(define proc-dict '())             ; sequential process dictionary: list of (key . val)
(define proc-next-ref 1)           ; sequential reference counter
(define proc-self (t-pid 0))       ; current process pid
(define conc-state #f)             ; #f unless running a concurrent law
(define steps 0)
(define law-deadline +inf.0)
(define reached #f)                ; where `requires` held
(define unknowns (make-hash))      ; reason -> the paths that ended on it

(struct path-end ())               ; raised to end the current path
(struct lx-abort (kind info))      ; raised to end the current law

(define (lx-solve f)
  (clear-vc!)
  (let ([s (solve (assert f))])
    (clear-vc!)
    s))

(define (feasible? f)
  (if (term? f)
      (not (unsat? (lx-solve f)))
      (if f #t #f)))

(define (note-unknown! reason)
  (hash-set! unknowns reason (|| (hash-ref unknowns reason #f) path-cond)))

(define (lx-unknown! reason)
  (note-unknown! reason)
  (raise (path-end)))

(define (tick!)
  (set! steps (+ steps 1))
  (when (> steps max-steps)
    (raise (lx-abort 'stopped "the step limit")))
  (when (> (current-inexact-milliseconds) law-deadline)
    (raise (lx-abort 'stopped "the time limit"))))

(define (run-side c thunk)
  (let ([saved-cond path-cond]
        [saved-forks path-forks]
        [saved-calls path-calls]
        [saved-dict proc-dict]
        [saved-ref proc-next-ref]
        [saved-self proc-self]
        [saved-conc conc-state])
    (set! path-cond (&& saved-cond c))
    (set! path-forks (+ saved-forks 1))
    (when (and (not (c-false? path-cond))
               (or (< path-forks prune-after) (feasible? path-cond)))
      (with-handlers ([path-end? (lambda (e) (void))])
        (thunk)))
    (set! path-cond saved-cond)
    (set! path-forks saved-forks)
    (set! path-calls saved-calls)
    (set! proc-dict saved-dict)
    (set! proc-next-ref saved-ref)
    (set! proc-self saved-self)
    (set! conc-state saved-conc)))

;; Runs `kt` where `c` holds and `kf` where it does not.
(define (lx-branch c kt kf)
  (cond [(term? c) (run-side c kt) (run-side (! c) kf)]
        [c (kt)]
        [else (kf)]))

;; ---------------------------------------------------------------------------
;; Equality and order
;; ---------------------------------------------------------------------------

(define (float-same? a b)
  (let ([ja (t-float-json a)] [jb (t-float-json b)])
    (and (if (hash-ref ja 'negative #f) (hash-ref jb 'negative #f) (not (hash-ref jb 'negative #f)))
         (= (hash-ref ja 'fraction 0) (hash-ref jb 'fraction 0))
         (= (hash-ref ja 'exponent 0) (hash-ref jb 'exponent 0)))))

(define (int-list=? xs ys)
  (cond [(and (null? xs) (null? ys)) #t]
        [(or (null? xs) (null? ys)) #f]
        [else (&& (= (car xs) (car ys)) (int-list=? (cdr xs) (cdr ys)))]))

(define (bits-same? a b)
  (and (= (t-bits-last a) (t-bits-last b))
       (= (length (t-bits-bytes a)) (length (t-bits-bytes b)))
       (int-list=? (t-bits-bytes a) (t-bits-bytes b))))

(define (all-eq xs ys exact?)
  (all-of (map (lambda (x y) (t-eq x y exact?)) xs ys)))

;; A formula: `a =:= b` when `exact?`, and `a == b` otherwise.
(define (t-eq a b exact?)
  (cond
    [(and (t-int? a) (t-int? b)) (= (t-int-v a) (t-int-v b))]
    [(and (t-float? a) (t-float? b))
     (if (float-same? a b) #t (lx-unknown! "float comparison"))]
    [(or (t-float? a) (t-float? b))
     (cond [exact? #f]
           [(or (t-int? a) (t-int? b)) (lx-unknown! "float comparison")]
           [else #f])]
    [(and (t-bool? a) (t-bool? b)) (f-iff (t-bool-f a) (t-bool-f b))]
    [(and (t-atom? a) (t-atom? b)) (string=? (t-atom-name a) (t-atom-name b))]
    [(and (t-nil? a) (t-nil? b)) #t]
    [(and (t-cons? a) (t-cons? b))
     (&& (t-eq (t-cons-hd a) (t-cons-hd b) exact?)
         (t-eq (t-cons-tl a) (t-cons-tl b) exact?))]
    [(and (t-tuple? a) (t-tuple? b))
     (if (= (length (t-tuple-elems a)) (length (t-tuple-elems b)))
         (all-eq (t-tuple-elems a) (t-tuple-elems b) exact?)
         #f)]
    [(and (t-map? a) (t-map? b))
     (let ([ea (t-map-entries a)] [eb (t-map-entries b)])
       (if (= (length ea) (length eb))
           ;; Keys are distinct on each side, so the sizes and one inclusion do.
           (all-of
            (map (lambda (x)
                   (any-of
                    (map (lambda (y)
                           (&& (t-eq (car x) (car y) #t) (t-eq (cdr x) (cdr y) exact?)))
                         eb)))
                 ea))
           #f))]
    [(and (t-bits? a) (t-bits? b)) (bits-same? a b)]
    [(and (t-pid? a) (t-pid? b)) (= (t-pid-id a) (t-pid-id b))]
    [(and (t-ref? a) (t-ref? b)) (= (t-ref-id a) (t-ref-id b))]
    [(and (t-fun? a) (t-fun? b))
     (if (and (if (t-fun-external a) (t-fun-external b) (not (t-fun-external b)))
              (string=? (t-fun-module a) (t-fun-module b))
              (string=? (t-fun-name a) (t-fun-name b))
              (= (t-fun-arity a) (t-fun-arity b))
              (= (length (t-fun-captures a)) (length (t-fun-captures b))))
         (all-eq (t-fun-captures a) (t-fun-captures b) exact?)
         #f)]
    [(or (t-exn? a) (t-exn? b) (t-values? a) (t-values? b))
     (lx-unknown! "comparison of a raw exception")]
    [else #f]))

;; number < atom < fun < tuple < map < nil < cons < bitstring
(define (type-rank t)
  (cond [(or (t-int? t) (t-float? t)) 0]
        [(or (t-atom? t) (t-bool? t)) 1]
        [(t-fun? t) 4]
        [(t-tuple? t) 6]
        [(t-map? t) 7]
        [(t-nil? t) 8]
        [(t-cons? t) 9]
        [(t-bits? t) 10]
        [else (lx-unknown! "ordering of a raw exception")]))

(define (atom-lt a b)
  (cond [(and (t-bool? a) (t-bool? b)) (&& (! (t-bool-f a)) (t-bool-f b))]
        [(t-bool? a)
         (let ([n (t-atom-name b)] [f (t-bool-f a)])
           (|| (&& f (string<? "true" n)) (&& (! f) (string<? "false" n))))]
        [(t-bool? b)
         (let ([n (t-atom-name a)] [f (t-bool-f b)])
           (|| (&& f (string<? n "true")) (&& (! f) (string<? n "false"))))]
        [else (string<? (t-atom-name a) (t-atom-name b))]))

(define (lex-lt xs ys)
  (if (or (null? xs) (null? ys))
      #f
      (|| (t-lt (car xs) (car ys))
          (&& (t-eq (car xs) (car ys) #f) (lex-lt (cdr xs) (cdr ys))))))

;; A formula: `a < b` in Erlang's order of terms.
(define (t-lt a b)
  (cond
    [(and (t-int? a) (t-int? b)) (< (t-int-v a) (t-int-v b))]
    [(or (t-float? a) (t-float? b)) (lx-unknown! "float ordering")]
    [else
     (let ([ra (type-rank a)] [rb (type-rank b)])
       (cond
         [(< ra rb) #t]
         [(> ra rb) #f]
         [(= ra 1) (atom-lt a b)]
         [(= ra 6)
          (let ([ea (t-tuple-elems a)] [eb (t-tuple-elems b)])
            (cond [(< (length ea) (length eb)) #t]
                  [(> (length ea) (length eb)) #f]
                  [else (lex-lt ea eb)]))]
         [(= ra 8) #f]
         [(= ra 9)
          (|| (t-lt (t-cons-hd a) (t-cons-hd b))
              (&& (t-eq (t-cons-hd a) (t-cons-hd b) #f)
                  (t-lt (t-cons-tl a) (t-cons-tl b))))]
         [else (lx-unknown! "ordering of maps, functions or bitstrings")]))]))

;; ---------------------------------------------------------------------------
;; Maps
;; ---------------------------------------------------------------------------

;; Calls `(k-found index value)` or `(k-missing)`, forking on symbolic keys.
(define (map-find entries key k-found k-missing)
  (let loop ([es entries] [i 0])
    (if (null? es)
        (k-missing)
        (lx-branch (t-eq key (car (car es)) #t)
                   (lambda () (k-found i (cdr (car es))))
                   (lambda () (loop (cdr es) (+ i 1)))))))

(define (map-put entries key value k)
  (map-find entries key
            (lambda (i old) (k (replace-at entries i (cons (car (list-ref entries i)) value))))
            (lambda () (k (append entries (list (cons key value)))))))

(define (map-put-all entries pairs k)
  (if (null? pairs)
      (k entries)
      (map-put entries (car (car pairs)) (cdr (car pairs))
               (lambda (next) (map-put-all next (cdr pairs) k)))))

;; ---------------------------------------------------------------------------
;; Program
;; ---------------------------------------------------------------------------

(define defs (make-hash))         ; "module|name|arity" -> (module . def)
(define fun-entries (make-hash))  ; "module|name|arity" -> (module . entry)
(define theorems '())             ; (module . theorem), in order
(define builtins (make-hash))     ; "module|name|arity" -> procedure

(define (def-key mod name arity)
  (format "~a|~a|~a" mod name arity))

(define (kind-of j)
  (if (hash? j)
      (let ([kind (hash-ref j 'kind "")]) (if (string? kind) kind ""))
      ""))

(define (elixir-module? m)
  (and (>= (string-length m) 7) (string=? (substring m 0 7) "Elixir.")))

(define (qualify m)
  (if (elixir-module? m) m (string-append "Erlang." m)))

(define (register-def! file-mod d)
  (let ([mod (hash-ref d 'module file-mod)])
    (hash-set! defs
               (def-key mod (hash-ref d 'name) (length (hash-ref d 'params)))
               (cons mod d))))

(define (load-ir! path)
  (hash-clear! defs)
  (hash-clear! fun-entries)
  (set! theorems '())
  (let ([data (call-with-input-file path read-json)])
    (for ([file (hash-ref data 'files)])
      (let ([mod (hash-ref file 'module)])
        (for ([decl (hash-ref file 'contents)])
          (let ([kind (kind-of decl)])
            (cond
              [(string=? kind "def") (register-def! mod decl)]
              [(string=? kind "mutual")
               (for ([d (hash-ref decl 'defs)]) (register-def! mod d))]
              [(string=? kind "fun_table")
               (for ([entry (hash-ref decl 'entries)])
                 (hash-set! fun-entries
                            (def-key (hash-ref entry 'module)
                                     (hash-ref entry 'name)
                                     (length (hash-ref entry 'args)))
                            (cons mod entry)))]
              [(string=? kind "theorem")
               (set! theorems (cons (cons mod decl) theorems))]
              [else (void)])))))
    (set! theorems (reverse theorems))))

;; ---------------------------------------------------------------------------
;; Values and patterns
;; ---------------------------------------------------------------------------

(define (lookup-var env name)
  (hash-ref env name (lambda () (lx-unknown! (format "unbound variable ~a" name)))))

(define (bind-one var v env)
  (if (string=? (kind-of var) "var")
      (hash-set env (hash-ref var 'name) v)
      env))

(define (bind-list vars vals env)
  (if (or (null? vars) (null? vals))
      env
      (bind-list (cdr vars) (cdr vals) (bind-one (car vars) (car vals) env))))

(define (bind-vars vars v env)
  (cond
    [(null? vars) env]
    [(null? (cdr vars)) (bind-one (car vars) v env)]
    [(and (t-values? v) (= (length vars) (length (t-values-vs v))))
     (bind-list vars (t-values-vs v) env)]
    [else (lx-unknown! "mismatched Core values")]))

(define (eval-values es env k)
  (if (null? es)
      (k '())
      (eval-value (car es) env
                  (lambda (v)
                    (eval-values (cdr es) env (lambda (vs) (k (cons v vs))))))))

(define (eval-entries es env k)
  (if (null? es)
      (k '())
      (eval-value (hash-ref (car es) 'key) env
                  (lambda (key)
                    (eval-value (hash-ref (car es) 'value) env
                                (lambda (value)
                                  (eval-entries (cdr es) env
                                                (lambda (rest) (k (cons (cons key value) rest))))))))))

(define (eval-value e env k)
  (let ([kind (kind-of e)])
    (cond
      [(string=? kind "var") (k (lookup-var env (hash-ref e 'name)))]
      [(string=? kind "integer") (k (t-int (hash-ref e 'value)))]
      [(string=? kind "atom") (k (mk-atom (hash-ref e 'value)))]
      [(string=? kind "nil") (k (t-nil))]
      [(string=? kind "cons")
       (eval-value (hash-ref e 'head) env
                   (lambda (hd)
                     (eval-value (hash-ref e 'tail) env
                                 (lambda (tl) (k (t-cons hd tl))))))]
      [(string=? kind "tuple")
       (eval-values (hash-ref e 'elements) env (lambda (vs) (k (t-tuple vs))))]
      [(string=? kind "map")
       (eval-entries (hash-ref e 'entries) env
                     (lambda (pairs)
                       (map-put-all '() pairs (lambda (entries) (k (t-map entries))))))]
      [(string=? kind "bitstring")
       (k (t-bits (hash-ref e 'bytes) (hash-ref e 'last_bits)))]
      [(string=? kind "float") (k (t-float e))]
      [(string=? kind "function")
       (eval-values (hash-ref e 'captures) env
                    (lambda (captures)
                      (k (t-fun (if (hash-ref e 'external #f) #t #f)
                                (hash-ref e 'module)
                                (hash-ref e 'name)
                                (hash-ref e 'arity)
                                captures))))]
      [else (lx-unknown! (format "construct `~a`" kind))])))

(define (value-kind? kind)
  (and (member kind '("var" "integer" "atom" "nil" "cons" "tuple" "map"
                      "bitstring" "float" "function"))
       #t))

;; The keys of map patterns are literals or variables bound outside.
(define (simple-value e env)
  (let ([kind (kind-of e)])
    (cond
      [(string=? kind "var") (lookup-var env (hash-ref e 'name))]
      [(string=? kind "integer") (t-int (hash-ref e 'value))]
      [(string=? kind "atom") (mk-atom (hash-ref e 'value))]
      [else (lx-unknown! (format "map pattern key `~a`" kind))])))

(define (with-cond c env)
  (if (c-false? c) #f (cons c env)))

;; Gives `(condition . env)` where the pattern can match and #f where it cannot.
(define (match-pattern pat v c env)
  (let ([kind (kind-of pat)])
    (cond
      [(string=? kind "var") (cons c (hash-set env (hash-ref pat 'name) v))]
      [(string=? kind "wildcard") (cons c env)]
      [(string=? kind "alias")
       (let ([r (match-pattern (hash-ref pat 'pattern) v c env)])
         (if r (cons (car r) (bind-one (hash-ref pat 'var) v (cdr r))) #f))]
      [(string=? kind "integer")
       (if (t-int? v)
           (with-cond (&& c (= (t-int-v v) (hash-ref pat 'value))) env)
           #f)]
      [(string=? kind "atom")
       (let ([name (hash-ref pat 'value)])
         (cond
           [(string=? name "true") (if (t-bool? v) (with-cond (&& c (t-bool-f v)) env) #f)]
           [(string=? name "false") (if (t-bool? v) (with-cond (&& c (! (t-bool-f v))) env) #f)]
           [(and (t-atom? v) (string=? (t-atom-name v) name)) (cons c env)]
           [else #f]))]
      [(string=? kind "nil") (if (t-nil? v) (cons c env) #f)]
      [(string=? kind "cons")
       (if (t-cons? v)
           (let ([r (match-pattern (hash-ref pat 'head) (t-cons-hd v) c env)])
             (if r (match-pattern (hash-ref pat 'tail) (t-cons-tl v) (car r) (cdr r)) #f))
           #f)]
      [(string=? kind "tuple")
       (if (t-tuple? v)
           (match-patterns (hash-ref pat 'elements) (t-tuple-elems v) c env)
           #f)]
      [(string=? kind "map")
       (if (t-map? v)
           (match-map-entries (hash-ref pat 'entries) (t-map-entries v) c env)
           #f)]
      [(string=? kind "bitstring")
       (if (and (t-bits? v)
                (bits-same? v (t-bits (hash-ref pat 'bytes) (hash-ref pat 'last_bits))))
           (cons c env)
           #f)]
      [(string=? kind "bitstring_pattern")
       (if (t-bits? v)
           (if (= (t-bits-last v) 0)
               (match-bitstring-segments (hash-ref pat 'segments '()) (t-bits-bytes v) c env)
               (lx-unknown! "unaligned bitstring pattern"))
           #f)]
      [(string=? kind "float")
       (if (and (t-float? v) (float-same? v (t-float pat))) (cons c env) #f)]
      [else (lx-unknown! (format "pattern `~a`" kind))])))

(define (match-bitstring-segments segs bytes c env)
  (cond
    [(null? segs)
     (if (null? bytes) (cons c env) #f)]
    [else
     (let* ([seg (car segs)]
            [rest-segs (cdr segs)]
            [type (hash-ref seg 'type "")]
            [size (hash-ref seg 'size #f)]
            [unit (hash-ref seg 'unit 1)]
            [signed (hash-ref seg 'signed #f)]
            [val-pat (hash-ref seg 'value)])
       (cond
         ;; Unsigned 8-bit integer segment
         [(and (string=? type "integer")
               (not signed)
               (hash? size)
               (string=? (kind-of size) "integer")
               (= (* (hash-ref size 'value 0) unit) 8))
          (if (null? bytes)
              #f
              (let ([r (match-pattern val-pat (t-int (car bytes)) c env)])
                (if r
                    (match-bitstring-segments rest-segs (cdr bytes) (car r) (cdr r))
                    #f)))]
         ;; Trailing binary/bitstring rest segment
         [(and (or (string=? type "binary") (string=? type "bitstring"))
               (null? rest-segs)
               (hash? size)
               (string=? (kind-of size) "atom")
               (string=? (hash-ref size 'value "") "all"))
          (match-pattern val-pat (t-bits bytes 0) c env)]
         ;; Fixed-size byte-aligned binary segment
         [(and (string=? type "binary")
               (= unit 8)
               (hash? size)
               (string=? (kind-of size) "integer"))
          (let ([n (hash-ref size 'value 0)])
            (if (< (length bytes) n)
                #f
                (let ([r (match-pattern val-pat (t-bits (take bytes n) 0) c env)])
                  (if r
                      (match-bitstring-segments rest-segs (drop bytes n) (car r) (cdr r))
                      #f))))]
         [else (lx-unknown! "bitstring pattern")]))]))

(define (match-patterns pats vals c env)
  (cond
    [(and (null? pats) (null? vals)) (cons c env)]
    [(or (null? pats) (null? vals)) #f]
    [else
     (let ([r (match-pattern (car pats) (car vals) c env)])
       (if r (match-patterns (cdr pats) (cdr vals) (car r) (cdr r)) #f))]))

(define (match-map-entries pats entries c env)
  (if (null? pats)
      (cons c env)
      (let* ([key (simple-value (hash-ref (car pats) 'key) env)]
             [found
              (let loop ([es entries])
                (if (null? es)
                    #f
                    (let ([f (t-eq key (car (car es)) #t)])
                      (cond [(term? f) (lx-unknown! "symbolic key in a map pattern")]
                            [f (car es)]
                            [else (loop (cdr es))]))))])
        (if found
            (let ([r (match-pattern (hash-ref (car pats) 'value) (cdr found) c env)])
              (if r (match-map-entries (cdr pats) entries (car r) (cdr r)) #f))
            #f))))

;; ---------------------------------------------------------------------------
;; Computations
;; ---------------------------------------------------------------------------

(define (ret k v) (k (r-ok v)))
(define (err k reason) (k (r-exn "error" reason)))
(define (badarg k) (err k (t-atom "badarg")))
(define (badarith k) (err k (t-atom "badarith")))

(define (try-cases cases vals env mod k)
  (if (null? cases)
      (lx-unknown! "no clause matched")
      (let* ([c (car cases)]
             [next (lambda () (try-cases (cdr cases) vals env mod k))]
             [r (match-patterns (hash-ref c 'patterns) vals #t env)])
        (if r
            (lx-branch
             (car r)
             (lambda ()
               (let ([env1 (cdr r)] [guard (hash-ref c 'guard #f)])
                 (if (hash? guard)
                     (eval-comp guard env1 mod
                                (lambda (g)
                                  (if (and (r-ok? g) (t-bool? (r-ok-v g)))
                                      (lx-branch (t-bool-f (r-ok-v g))
                                                 (lambda () (eval-comp (hash-ref c 'body) env1 mod k))
                                                 next)
                                      (next))))
                     (eval-comp (hash-ref c 'body) env1 mod k))))
             next)
            (next)))))

(define (label-key name) (string-append "label:" name))

(define (eval-comp e env mod k)
  (let ([kind (kind-of e)])
    (cond
      [(string=? kind "return")
       (eval-values (hash-ref e 'values) env
                    (lambda (vs)
                      (ret k (if (and (pair? vs) (null? (cdr vs))) (car vs) (t-values vs)))))]
      [(string=? kind "bind")
       (eval-comp (hash-ref e 'computation) env mod
                  (lambda (r)
                    (if (r-ok? r)
                        (eval-comp (hash-ref e 'body)
                                   (bind-vars (hash-ref e 'vars) (r-ok-v r) env)
                                   mod k)
                        (k r))))]
      [(string=? kind "match")
       (eval-values (hash-ref e 'expressions) env
                    (lambda (vs) (try-cases (hash-ref e 'cases) vs env mod k)))]
      [(string=? kind "local_call")
       (eval-values (hash-ref e 'args) env
                    (lambda (args) (call-fn mod (hash-ref e 'name) args k)))]
      [(string=? kind "remote_call")
       (eval-values (hash-ref e 'args) env
                    (lambda (args) (call-fn (hash-ref e 'module) (hash-ref e 'name) args k)))]
      [(string=? kind "fun_call")
       (eval-value (hash-ref e 'function) env
                   (lambda (f)
                     (eval-values (hash-ref e 'args) env
                                  (lambda (args) (apply-fun f args k)))))]
      [(string=? kind "raise")
       (eval-value (hash-ref e 'reason) env
                   (lambda (reason) (k (r-exn (hash-ref e 'class) reason))))]
      ;; Only the computation is protected, not the body that follows it.
      [(string=? kind "try")
       (eval-comp (hash-ref e 'computation) env mod
                  (lambda (r)
                    (if (r-ok? r)
                        (eval-comp (hash-ref e 'body)
                                   (bind-vars (hash-ref e 'vars) (r-ok-v r) env)
                                   mod k)
                        (eval-comp (hash-ref e 'handler)
                                   (bind-list (hash-ref e 'exception_vars)
                                              (list (t-atom (r-exn-class r))
                                                    (r-exn-reason r)
                                                    (t-exn (r-exn-class r) (r-exn-reason r)))
                                              env)
                                   mod k))))]
      [(or (string=? kind "andalso") (string=? kind "orelse"))
       (let ([and? (string=? kind "andalso")]
             [badbool (if (hash-ref e 'badbool #f) #t #f)]
             [right (hash-ref e 'right)])
         (eval-comp (hash-ref e 'left) env mod
                    (lambda (r)
                      (cond
                        [(r-exn? r) (k r)]
                        [(t-bool? (r-ok-v r))
                         (lx-branch (t-bool-f (r-ok-v r))
                                    (lambda ()
                                      (if and? (eval-comp right env mod k) (ret k (t-bool #t))))
                                    (lambda ()
                                      (if and? (ret k (t-bool #f)) (eval-comp right env mod k))))]
                        [badbool
                         (err k (t-tuple (list (t-atom "badbool")
                                               (t-atom (if and? "and" "or"))
                                               (r-ok-v r))))]
                        [else (err k (t-tuple (list (t-atom "badarg") (r-ok-v r))))]))))]
      [(string=? kind "in")
       (eval-value (hash-ref e 'value) env
                   (lambda (v)
                     (eval-values (hash-ref e 'elements) env
                                  (lambda (els)
                                    (ret k (t-bool (any-of (map (lambda (x) (t-eq v x #t)) els))))))))]
      [(string=? kind "label")
       (eval-comp (hash-ref e 'body)
                  (hash-set env (label-key (hash-ref e 'label))
                            (cons (hash-ref e 'continuation) env))
                  mod k)]
      [(string=? kind "jump")
       (let ([saved (lookup-var env (label-key (hash-ref e 'label)))])
         (eval-comp (car saved) (cdr saved) mod k))]
      ;; The runtime does not record stack frames.
      [(string=? kind "stacktrace") (ret k (t-nil))]
      [(string=? kind "reraise")
       (eval-value (hash-ref e 'exception) env
                   (lambda (exception)
                     (eval-value (hash-ref e 'reason) env
                                 (lambda (reason)
                                   (if (t-exn? exception)
                                       (k (r-exn (t-exn-class exception) reason))
                                       (lx-unknown! "re-raise of a computed exception"))))))]
      [(string=? kind "raise_dynamic")
       (eval-value (hash-ref e 'class) env
                   (lambda (cls)
                     (eval-value (hash-ref e 'reason) env
                                 (lambda (reason)
                                   (if (and (t-atom? cls)
                                            (member (t-atom-name cls) '("error" "throw" "exit")))
                                       (k (r-exn (t-atom-name cls) reason))
                                       (ret k (t-atom "badarg")))))))]
      [(string=? kind "bitstring_constructor")
       (eval-bitstring-constructor (hash-ref e 'segments '()) env '() k)]
      [(string=? kind "receive")
       (if (not conc-state)
           (lx-unknown! "receive outside concurrent mode")
           (eval-receive e env mod k))]
      [(value-kind? kind) (eval-value e env (lambda (v) (ret k v)))]
      [else (lx-unknown! (format "construct `~a`" kind))])))

(define (call-def d args k)
  (tick!)
  (set! path-calls (+ path-calls 1))
  (if (> path-calls max-path-calls)
      (lx-unknown! "the bound on calls along one path")
      (let* ([mod (car d)] [j (cdr d)] [body (hash-ref j 'body)])
        (if (string=? (kind-of body) "cutoff")
            (lx-unknown! (format "cutoff function ~a" (hash-ref j 'name)))
            (eval-comp body (bind-list (hash-ref j 'params) args (hash)) mod k)))))

(define (call-fn mod name args k)
  (let* ([key (def-key mod name (length args))]
         [d (hash-ref defs key #f)])
    (if d
        (call-def d args k)
        (let ([b (hash-ref builtins key #f)])
          (if b
              (apply b k args)
              (lx-unknown! (format "~a:~a/~a" mod name (length args))))))))

(define (apply-fun f args k)
  (cond
    [(not (t-fun? f)) (err k (t-tuple (list (t-atom "badfun") f)))]
    [(not (= (t-fun-arity f) (length args)))
     (lx-unknown! "a function value called with the wrong number of arguments")]
    [else
     (let ([entry (hash-ref fun-entries
                            (def-key (t-fun-module f) (t-fun-name f) (length args))
                            #f)])
       (cond
         [entry
          (tick!)
          (eval-comp (hash-ref (cdr entry) 'body)
                     (bind-list (hash-ref (cdr entry) 'args) args
                                (bind-list (hash-ref (cdr entry) 'captures)
                                           (t-fun-captures f)
                                           (hash)))
                     (car entry) k)]
         [(null? (t-fun-captures f))
          (call-fn (qualify (t-fun-module f)) (t-fun-name f) args k)]
         [else (lx-unknown! "a closure missing from the function table")]))]))

;; ---------------------------------------------------------------------------
;; Built-ins. Each takes the continuation, then the arguments.
;; ---------------------------------------------------------------------------

(define (defb! mod name arity proc)
  (hash-set! builtins (def-key mod name arity) proc))

(define E "Erlang.erlang")
(define M "Erlang.maps")
(define L "Erlang.lists")

(define (number-term? t) (or (t-int? t) (t-float? t)))

(define (arith2 op)
  (lambda (k a b)
    (cond [(and (t-int? a) (t-int? b)) (ret k (t-int (op (t-int-v a) (t-int-v b))))]
          [(and (number-term? a) (number-term? b)) (lx-unknown! "float arithmetic")]
          [else (badarith k)])))

(defb! E "+" 2 (arith2 +))
(defb! E "-" 2 (arith2 -))
(defb! E "*" 2 (arith2 *))

(defb! E "+" 1
  (lambda (k a) (if (number-term? a) (ret k a) (badarith k))))

(defb! E "-" 1
  (lambda (k a)
    (cond [(t-int? a) (ret k (t-int (- (t-int-v a))))]
          [(t-float? a) (lx-unknown! "float arithmetic")]
          [else (badarith k)])))

;; Erlang's div and rem truncate toward zero, as quotient and remainder do.
(define (int-division op)
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (lx-branch (= (t-int-v b) 0)
                   (lambda () (badarith k))
                   (lambda () (ret k (t-int (op (t-int-v a) (t-int-v b))))))
        (badarith k))))

(defb! E "div" 2 (int-division quotient))
(defb! E "rem" 2 (int-division remainder))

(defb! E "abs" 1
  (lambda (k a)
    (cond [(t-int? a)
           (lx-branch (< (t-int-v a) 0)
                      (lambda () (ret k (t-int (- (t-int-v a)))))
                      (lambda () (ret k a)))]
          [(t-float? a) (lx-unknown! "float arithmetic")]
          [else (badarg k)])))

(define (concrete-ints? a b)
  (and (t-int? a) (t-int? b) (not (term? (t-int-v a))) (not (term? (t-int-v b)))))

(define (bit2 op)
  (lambda (k a b)
    (cond [(concrete-ints? a b) (ret k (t-int (op (t-int-v a) (t-int-v b))))]
          [(and (t-int? a) (t-int? b)) (lx-unknown! "bitwise operation on a symbolic integer")]
          [else (badarith k)])))

(defb! E "band" 2 (bit2 bitwise-and))
(defb! E "bor" 2 (bit2 bitwise-ior))
(defb! E "bxor" 2 (bit2 bitwise-xor))

(define (shift2 direction)
  (lambda (k a b)
    (cond [(and (concrete-ints? a b) (<= (abs (t-int-v b)) 4096))
           (ret k (t-int (arithmetic-shift (t-int-v a) (* direction (t-int-v b)))))]
          [(and (t-int? a) (t-int? b)) (lx-unknown! "shift by a symbolic or large amount")]
          [else (badarith k)])))

(defb! E "bsl" 2 (shift2 1))
(defb! E "bsr" 2 (shift2 -1))

(defb! E "bnot" 1
  (lambda (k a)
    (if (t-int? a) (ret k (t-int (- (- (t-int-v a)) 1))) (badarith k))))

;; Comparisons never raise; they stay formulas.
(defb! E "=:=" 2 (lambda (k a b) (ret k (t-bool (t-eq a b #t)))))
(defb! E "=/=" 2 (lambda (k a b) (ret k (t-bool (! (t-eq a b #t))))))
(defb! E "==" 2 (lambda (k a b) (ret k (t-bool (t-eq a b #f)))))
(defb! E "/=" 2 (lambda (k a b) (ret k (t-bool (! (t-eq a b #f))))))
(defb! E "<" 2 (lambda (k a b) (ret k (t-bool (t-lt a b)))))
(defb! E ">" 2 (lambda (k a b) (ret k (t-bool (t-lt b a)))))
(defb! E "=<" 2 (lambda (k a b) (ret k (t-bool (! (t-lt b a))))))
(defb! E ">=" 2 (lambda (k a b) (ret k (t-bool (! (t-lt a b))))))

(defb! E "min" 2
  (lambda (k a b) (lx-branch (t-lt b a) (lambda () (ret k b)) (lambda () (ret k a)))))
(defb! E "max" 2
  (lambda (k a b) (lx-branch (t-lt a b) (lambda () (ret k b)) (lambda () (ret k a)))))

(defb! "Erlang.erts_internal" "cmp_term" 2
  (lambda (k a b)
    (lx-branch (t-lt a b)
               (lambda () (ret k (t-int -1)))
               (lambda ()
                 (lx-branch (t-lt b a)
                            (lambda () (ret k (t-int 1)))
                            (lambda () (ret k (t-int 0))))))))

(define (bool2 op)
  (lambda (k a b)
    (if (and (t-bool? a) (t-bool? b))
        (ret k (t-bool (op (t-bool-f a) (t-bool-f b))))
        (badarg k))))

(defb! E "and" 2 (bool2 (lambda (x y) (&& x y))))
(defb! E "or" 2 (bool2 (lambda (x y) (|| x y))))
(defb! E "xor" 2 (bool2 (lambda (x y) (! (f-iff x y)))))
(defb! E "not" 1
  (lambda (k a) (if (t-bool? a) (ret k (t-bool (! (t-bool-f a)))) (badarg k))))

;; Type tests. Inputs never hold pids, references or ports.
(define (test1 pred)
  (lambda (k a) (ret k (t-bool (if (pred a) #t #f)))))

(defb! E "is_integer" 1 (test1 t-int?))
(defb! E "is_float" 1 (test1 t-float?))
(defb! E "is_number" 1 (test1 number-term?))
(defb! E "is_atom" 1 (test1 (lambda (a) (or (t-atom? a) (t-bool? a)))))
(defb! E "is_boolean" 1 (test1 t-bool?))
(defb! E "is_list" 1 (test1 (lambda (a) (or (t-nil? a) (t-cons? a)))))
(defb! E "is_tuple" 1 (test1 t-tuple?))
(defb! E "is_map" 1 (test1 t-map?))
(defb! E "is_bitstring" 1 (test1 t-bits?))
(defb! E "is_binary" 1 (test1 (lambda (a) (and (t-bits? a) (= (t-bits-last a) 0)))))
(defb! E "is_pid" 1 (test1 t-pid?))
(defb! E "is_reference" 1 (test1 t-ref?))
(defb! E "is_function" 1 (test1 t-fun?))
(defb! E "is_pid" 1 (test1 (lambda (a) #f)))
(defb! E "is_reference" 1 (test1 (lambda (a) #f)))
(defb! E "is_port" 1 (test1 (lambda (a) #f)))

(defb! E "is_function" 2
  (lambda (k f arity)
    (if (and (t-int? arity) (not (term? (t-int-v arity))) (>= (t-int-v arity) 0))
        (ret k (t-bool (and (t-fun? f) (= (t-fun-arity f) (t-int-v arity)))))
        (lx-unknown! "is_function/2 with a symbolic or invalid arity"))))

;; Lists
(defb! E "hd" 1 (lambda (k a) (if (t-cons? a) (ret k (t-cons-hd a)) (badarg k))))
(defb! E "tl" 1 (lambda (k a) (if (t-cons? a) (ret k (t-cons-tl a)) (badarg k))))

(defb! E "length" 1
  (lambda (k a)
    (let ([xs (term->list a)])
      (if xs (ret k (t-int (length xs))) (badarg k)))))

(defb! E "++" 2
  (lambda (k a b)
    (let ([xs (term->list a)])
      (if xs (ret k (list->term xs b)) (badarg k)))))

(define (remove-first xs y k)
  (let loop ([before '()] [rest xs])
    (if (null? rest)
        (k xs)
        (lx-branch (t-eq (car rest) y #t)
                   (lambda () (k (append (reverse before) (cdr rest))))
                   (lambda () (loop (cons (car rest) before) (cdr rest)))))))

(define (subtract xs ys k)
  (if (null? ys)
      (k xs)
      (remove-first xs (car ys) (lambda (left) (subtract left (cdr ys) k)))))

(defb! E "--" 2
  (lambda (k a b)
    (let ([xs (term->list a)] [ys (term->list b)])
      (if (and xs ys)
          (subtract xs ys (lambda (left) (ret k (list->term left (t-nil)))))
          (badarg k)))))

(defb! L "reverse" 2
  (lambda (k a tail)
    (let ([xs (term->list a)])
      (if xs (ret k (list->term (reverse xs) tail)) (badarg k)))))

(defb! L "member" 2
  (lambda (k x a)
    (let ([xs (term->list a)])
      (if xs
          (ret k (t-bool (any-of (map (lambda (y) (t-eq x y #t)) xs))))
          (badarg k)))))

;; The tuples of `xs` whose element `n` compares equal to `key`, as formulas.
(define (key-matches key n xs)
  (map (lambda (x)
         (if (and (t-tuple? x) (>= (length (t-tuple-elems x)) n))
             (t-eq key (list-ref (t-tuple-elems x) (- n 1)) #f)
             #f))
       xs))

(define (keyed proc)
  (lambda (k key n a)
    (let ([xs (term->list a)])
      (cond
        [(not (and (t-int? n) (not (term? (t-int-v n)))))
         (lx-unknown! "a key position that is not a literal")]
        [(or (< (t-int-v n) 1) (not xs)) (badarg k)]
        [else (proc k xs (key-matches key (t-int-v n) xs))]))))

(defb! L "keymember" 3
  (keyed (lambda (k xs matches) (ret k (t-bool (any-of matches))))))

(defb! L "keyfind" 3
  (keyed (lambda (k xs matches)
           (let loop ([xs xs] [matches matches])
             (if (null? xs)
                 (ret k (t-bool #f))
                 (lx-branch (car matches)
                            (lambda () (ret k (car xs)))
                            (lambda () (loop (cdr xs) (cdr matches)))))))))

;; Tuples. Positions start at one.
(define (with-index n size k-ok k-bad)
  (if (term? n)
      (let loop ([i 1])
        (if (> i size)
            (k-bad)
            (lx-branch (= n i) (lambda () (k-ok i)) (lambda () (loop (+ i 1))))))
      (if (and (>= n 1) (<= n size)) (k-ok n) (k-bad))))

(defb! E "tuple_size" 1
  (lambda (k a) (if (t-tuple? a) (ret k (t-int (length (t-tuple-elems a)))) (badarg k))))

(defb! E "element" 2
  (lambda (k n a)
    (if (and (t-int? n) (t-tuple? a))
        (with-index (t-int-v n) (length (t-tuple-elems a))
                    (lambda (i) (ret k (list-ref (t-tuple-elems a) (- i 1))))
                    (lambda () (badarg k)))
        (badarg k))))

(defb! E "setelement" 3
  (lambda (k n a v)
    (if (and (t-int? n) (t-tuple? a))
        (with-index (t-int-v n) (length (t-tuple-elems a))
                    (lambda (i) (ret k (t-tuple (replace-at (t-tuple-elems a) (- i 1) v))))
                    (lambda () (badarg k)))
        (badarg k))))

(defb! E "tuple_to_list" 1
  (lambda (k a) (if (t-tuple? a) (ret k (list->term (t-tuple-elems a) (t-nil))) (badarg k))))

(defb! E "list_to_tuple" 1
  (lambda (k a)
    (let ([xs (term->list a)])
      (if xs (ret k (t-tuple xs)) (badarg k)))))

(define (bits-byte-size a) (length (t-bits-bytes a)))

(define (bits-bit-size a)
  (if (= (t-bits-last a) 0)
      (* 8 (length (t-bits-bytes a)))
      (+ (* 8 (- (length (t-bits-bytes a)) 1)) (t-bits-last a))))

(defb! E "size" 1
  (lambda (k a)
    (cond [(t-tuple? a) (ret k (t-int (length (t-tuple-elems a))))]
          [(t-bits? a) (ret k (t-int (bits-byte-size a)))]
          [else (badarg k)])))

(defb! E "byte_size" 1
  (lambda (k a) (if (t-bits? a) (ret k (t-int (bits-byte-size a))) (badarg k))))
(defb! E "bit_size" 1
  (lambda (k a) (if (t-bits? a) (ret k (t-int (bits-bit-size a))) (badarg k))))

;; Maps
(define (badmap k m) (err k (t-tuple (list (t-atom "badmap") m))))
(define (badkey k key) (err k (t-tuple (list (t-atom "badkey") key))))

(defb! E "map_size" 1
  (lambda (k m) (if (t-map? m) (ret k (t-int (length (t-map-entries m)))) (badarg k))))
(defb! M "new" 0 (lambda (k) (ret k (t-map '()))))

(define (map-get k key m)
  (if (t-map? m)
      (map-find (t-map-entries m) key
                (lambda (i v) (ret k v))
                (lambda () (badkey k key)))
      (badmap k m)))

(define (map-is-key k key m)
  (if (t-map? m)
      (map-find (t-map-entries m) key
                (lambda (i v) (ret k (t-bool #t)))
                (lambda () (ret k (t-bool #f))))
      (badmap k m)))

(defb! E "map_get" 2 map-get)
(defb! M "get" 2 map-get)
(defb! E "is_map_key" 2 map-is-key)
(defb! M "is_key" 2 map-is-key)

(defb! M "find" 2
  (lambda (k key m)
    (if (t-map? m)
        (map-find (t-map-entries m) key
                  (lambda (i v) (ret k (t-tuple (list (t-atom "ok") v))))
                  (lambda () (ret k (t-atom "error"))))
        (badmap k m))))

(defb! M "put" 3
  (lambda (k key v m)
    (if (t-map? m)
        (map-put (t-map-entries m) key v (lambda (entries) (ret k (t-map entries))))
        (badmap k m))))

(defb! M "update" 3
  (lambda (k key v m)
    (if (t-map? m)
        (map-find (t-map-entries m) key
                  (lambda (i old)
                    (ret k (t-map (replace-at (t-map-entries m) i
                                              (cons (car (list-ref (t-map-entries m) i)) v)))))
                  (lambda () (badkey k key)))
        (badmap k m))))

(defb! M "remove" 2
  (lambda (k key m)
    (if (t-map? m)
        (map-find (t-map-entries m) key
                  (lambda (i v) (ret k (t-map (remove-at (t-map-entries m) i))))
                  (lambda () (ret k m)))
        (badmap k m))))

(defb! M "take" 2
  (lambda (k key m)
    (if (t-map? m)
        (map-find (t-map-entries m) key
                  (lambda (i v)
                    (ret k (t-tuple (list v (t-map (remove-at (t-map-entries m) i))))))
                  (lambda () (ret k (t-atom "error"))))
        (badmap k m))))

(defb! M "merge" 2
  (lambda (k a b)
    (cond [(not (t-map? a)) (badmap k a)]
          [(not (t-map? b)) (badmap k b)]
          [else (map-put-all (t-map-entries a) (t-map-entries b)
                             (lambda (entries) (ret k (t-map entries))))])))

(define (pairs-of xs)
  (cond [(null? xs) '()]
        [(and (t-tuple? (car xs)) (= (length (t-tuple-elems (car xs))) 2))
         (let ([rest (pairs-of (cdr xs))])
           (if rest
               (cons (cons (car (t-tuple-elems (car xs))) (cadr (t-tuple-elems (car xs)))) rest)
               #f))]
        [else #f]))

(defb! M "from_list" 1
  (lambda (k a)
    (let* ([xs (term->list a)] [pairs (if xs (pairs-of xs) #f)])
      (if pairs
          (map-put-all '() pairs (lambda (entries) (ret k (t-map entries))))
          (badarg k)))))

(defb! M "from_keys" 2
  (lambda (k a v)
    (let ([xs (term->list a)])
      (if xs
          (map-put-all '() (map (lambda (key) (cons key v)) xs)
                       (lambda (entries) (ret k (t-map entries))))
          (badarg k)))))

;; Erlang does not order the keys of a map by their text, so anything that
;; observes the order of two or more keys is left to Lean.
(define (ordered-view name view)
  (lambda (k m)
    (cond [(not (t-map? m)) (badmap k m)]
          [(> (length (t-map-entries m)) 1)
           (lx-unknown! (format "maps:~a/1 on a map of several keys" name))]
          [else (ret k (list->term (map view (t-map-entries m)) (t-nil)))])))

(defb! M "keys" 1 (ordered-view "keys" car))
(defb! M "values" 1 (ordered-view "values" cdr))
(defb! M "to_list" 1
  (ordered-view "to_list" (lambda (entry) (t-tuple (list (car entry) (cdr entry))))))

;; Exceptions
(defb! E "error" 2 (lambda (k reason args) (err k reason)))
(defb! E "error" 3 (lambda (k reason args options) (err k reason)))
(defb! E "exit" 1 (lambda (k reason) (k (r-exn "exit" reason))))
(defb! E "throw" 1 (lambda (k reason) (k (r-exn "throw" reason))))
(defb! E "raise" 3
  (lambda (k cls reason stacktrace)
    (if (and (t-atom? cls) (member (t-atom-name cls) '("error" "throw" "exit")))
        (k (r-exn (t-atom-name cls) reason))
        (ret k (t-atom "badarg")))))

(define (eval-bitstring-constructor segs env acc-bytes k)
  (if (null? segs)
      (ret k (t-bits (reverse acc-bytes) 0))
      (let* ([seg (car segs)]
             [rest (cdr segs)]
             [type (hash-ref seg 'type "")]
             [size (hash-ref seg 'size #f)]
             [unit (hash-ref seg 'unit 1)]
             [val-expr (hash-ref seg 'value)])
        (eval-value
         val-expr env
         (lambda (v)
           (cond
             ;; 8-bit integer segment
             [(and (string=? type "integer")
                   (hash? size)
                   (string=? (kind-of size) "integer")
                   (= (* (hash-ref size 'value 0) unit) 8))
              (if (t-int? v)
                  (let ([b (modulo (t-int-v v) 256)])
                    (eval-bitstring-constructor rest env (cons b acc-bytes) k))
                  (badarg k))]
             ;; Binary/bitstring segment with size "all"
             [(and (or (string=? type "binary") (string=? type "bitstring"))
                   (hash? size)
                   (string=? (kind-of size) "atom")
                   (string=? (hash-ref size 'value "") "all"))
              (if (and (t-bits? v) (= (t-bits-last v) 0))
                  (eval-bitstring-constructor rest env
                                              (append (reverse (t-bits-bytes v)) acc-bytes)
                                              k)
                  (if (t-bits? v)
                      (lx-unknown! "unaligned bitstring in constructor")
                      (badarg k)))]
             ;; Fixed-size byte-aligned binary segment
             [(and (string=? type "binary")
                   (= unit 8)
                   (hash? size)
                   (string=? (kind-of size) "integer"))
              (let ([n (hash-ref size 'value 0)])
                (if (and (t-bits? v) (= (t-bits-last v) 0) (>= (length (t-bits-bytes v)) n))
                    (eval-bitstring-constructor rest env
                                                (append (reverse (take (t-bits-bytes v) n)) acc-bytes)
                                                k)
                    (badarg k)))]
             [else (lx-unknown! "bitstring constructor segment")]))))))

;; Concurrent scheduler helpers
(define (sched-dispatch!)
  (when (> (cstate-steps conc-state) max-interleavings)
    (lx-unknown! "the bound on concurrent interleavings"))
  (let ([runnable (cstate-runnable-pids conc-state)])
    (when (null? runnable)
      (lx-unknown! "concurrent deadlock or waiting without timeout"))
    (let ([saved-conc conc-state]
          [saved-self proc-self]
          [saved-dict proc-dict]
          [saved-ref proc-next-ref]
          [saved-cond path-cond]
          [saved-forks path-forks]
          [saved-calls path-calls])
      (for ([pid runnable])
        (let* ([p (cstate-proc saved-conc pid)]
               [cont (cproc-cont p)]
               [st1 (cstate-update-proc saved-conc pid
                                        (lambda (pr) (struct-copy cproc pr [cont #f])))])
          (set! conc-state st1)
          (set! proc-self (t-pid pid))
          (set! proc-dict (cproc-dict p))
          (set! proc-next-ref saved-ref)
          (set! path-cond saved-cond)
          (set! path-forks saved-forks)
          (set! path-calls saved-calls)
          (with-handlers ([path-end? (lambda (e) (void))])
            (cont))))
      (set! conc-state saved-conc)
      (set! proc-self saved-self)
      (set! proc-dict saved-dict)
      (set! proc-next-ref saved-ref)
      (set! path-cond saved-cond)
      (set! path-forks saved-forks)
      (set! path-calls saved-calls))))

(define (sched-yield! status cont)
  (let ([pid (t-pid-id proc-self)])
    (set! conc-state
          (cstate-update-proc
           conc-state pid
           (lambda (p)
             (struct-copy cproc p [dict proc-dict] [status status] [cont cont]))))
    (sched-dispatch!)))

(define (eval-receive e env mod k)
  (let* ([pid (t-pid-id proc-self)]
         [p (cstate-proc conc-state pid)]
         [mb (cproc-mailbox p)]
         [cases (hash-ref e 'cases '())]
         [timeout (hash-ref e 'timeout #f)]
         [after-comp (hash-ref e 'after #f)])
    (define (try-mailbox idx rest)
      (if (null? rest)
          ;; No message matched.
          (if (and (hash? timeout)
                   (string=? (kind-of timeout) "integer")
                   (= (hash-ref timeout 'value -1) 0)
                   after-comp)
              (eval-comp after-comp env mod k)
              (sched-yield! 'waiting (lambda () (eval-receive e env mod k))))
          (let ([msg (car rest)])
            (define (try-cases cs)
              (if (null? cs)
                  (try-mailbox (+ idx 1) (cdr rest))
                  (let* ([c (car cs)]
                         [m (match-pattern (hash-ref c 'pattern) msg #t env)])
                    (if (not m)
                        (try-cases (cdr cs))
                        (lx-branch
                         (car m)
                         (lambda ()
                           (let ([env2 (cdr m)])
                             (eval-comp
                              (hash-ref c 'guard) env2 mod
                              (lambda (gr)
                                (if (and (r-ok? gr) (t-bool? (r-ok-v gr)))
                                    (lx-branch
                                     (t-bool-f (r-ok-v gr))
                                     (lambda ()
                                       (set! conc-state
                                             (cstate-update-proc
                                              conc-state pid
                                              (lambda (pr)
                                                (struct-copy cproc pr
                                                             [mailbox (remove-at (cproc-mailbox pr) idx)]))))
                                       (eval-comp (hash-ref c 'body) env2 mod k))
                                     (lambda () (try-cases (cdr cs))))
                                    (try-cases (cdr cs)))))))
                         (lambda () (try-cases (cdr cs))))))))
            (try-cases cases))))
    (try-mailbox 0 mb)))

(defb! E "spawn" 1
  (lambda (k f)
    (if (not conc-state)
        (lx-unknown! "Erlang.erlang:spawn/1")
        (let* ([res (cstate-spawn
                     conc-state
                     (lambda ()
                       (apply-fun f '()
                                  (lambda (r)
                                    (let ([my-pid (t-pid-id proc-self)])
                                      (set! conc-state
                                            (cstate-update-proc
                                             conc-state my-pid
                                             (lambda (pr)
                                               (struct-copy cproc pr [status 'done] [cont #f] [result r]))))
                                      (sched-dispatch!))))))]
               [new-pid (car res)])
          (set! conc-state (cdr res))
          (sched-yield! 'running (lambda () (ret k (t-pid new-pid))))))))

(defb! E "spawn" 3
  (lambda (k m f a)
    (if (not conc-state)
        (lx-unknown! "Erlang.erlang:spawn/3")
        (let ([args (term->list a)])
          (if (and (t-atom? m) (t-atom? f) args)
              (let* ([res (cstate-spawn
                           conc-state
                           (lambda ()
                             (call-fn (qualify (t-atom-name m)) (t-atom-name f) args
                                      (lambda (r)
                                        (let ([my-pid (t-pid-id proc-self)])
                                          (set! conc-state
                                                (cstate-update-proc
                                                 conc-state my-pid
                                                 (lambda (pr)
                                                   (struct-copy cproc pr [status 'done] [cont #f] [result r]))))
                                          (sched-dispatch!))))))]
                     [new-pid (car res)])
                (set! conc-state (cdr res))
                (sched-yield! 'running (lambda () (ret k (t-pid new-pid)))))
              (badarg k))))))

(define (do-send k dest msg)
  (cond
    [(not conc-state) (lx-unknown! "Erlang.erlang:send/2")]
    [(not (t-pid? dest)) (badarg k)]
    [else
     (set! conc-state
           (cstate-send conc-state (t-pid-id proc-self) (t-pid-id dest) msg (show msg #f)))
     (sched-yield! 'running (lambda () (ret k msg)))]))

(defb! E "!" 2 do-send)
(defb! E "send" 2 do-send)

;; Sequential process primitives (self, make_ref, process dictionary)
(defb! E "self" 0 (lambda (k) (ret k proc-self)))
(defb! E "make_ref" 0
  (lambda (k)
    (let ([id proc-next-ref])
      (set! proc-next-ref (+ id 1))
      (ret k (t-ref id)))))

(defb! E "get" 0
  (lambda (k)
    (ret k (list->term (map (lambda (e) (t-tuple (list (car e) (cdr e)))) proc-dict) (t-nil)))))

(defb! E "get" 1
  (lambda (k key)
    (map-find proc-dict key
              (lambda (_i val) (ret k val))
              (lambda () (ret k (t-atom "undefined"))))))

(defb! E "put" 2
  (lambda (k key val)
    (map-find proc-dict key
              (lambda (i old)
                (set! proc-dict (replace-at proc-dict i (cons key val)))
                (ret k old))
              (lambda ()
                (set! proc-dict (cons (cons key val) proc-dict))
                (ret k (t-atom "undefined"))))))

(defb! E "erase" 0
  (lambda (k)
    (let ([old proc-dict])
      (set! proc-dict '())
      (ret k (list->term (map (lambda (e) (t-tuple (list (car e) (cdr e)))) old) (t-nil))))))

(defb! E "erase" 1
  (lambda (k key)
    (map-find proc-dict key
              (lambda (i old)
                (set! proc-dict (remove-at proc-dict i))
                (ret k old))
              (lambda () (ret k (t-atom "undefined"))))))

;; Bitwise operators (exact on concrete ints; algebraic fast-paths on symbolic ints)
(define (power-of-two? n)
  (and (exact-integer? n) (> n 0) (= (bitwise-and n (- n 1)) 0)))

(defb! E "band" 2
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (let ([va (t-int-v a)] [vb (t-int-v b)])
          (cond
            [(and (not (term? va)) (not (term? vb))) (ret k (t-int (bitwise-and va vb)))]
            [(or (equal? va 0) (equal? vb 0)) (ret k (t-int 0))]
            [(and (not (term? vb)) (power-of-two? (+ vb 1)))
             (ret k (t-int (modulo va (+ vb 1))))]
            [(and (not (term? va)) (power-of-two? (+ va 1)))
             (ret k (t-int (modulo vb (+ va 1))))]
            [else (lx-unknown! "symbolic band/2")]))
        (badarg k))))

(defb! E "bor" 2
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (let ([va (t-int-v a)] [vb (t-int-v b)])
          (cond
            [(and (not (term? va)) (not (term? vb))) (ret k (t-int (bitwise-ior va vb)))]
            [(equal? va 0) (ret k b)]
            [(equal? vb 0) (ret k a)]
            [else (lx-unknown! "symbolic bor/2")]))
        (badarg k))))

(defb! E "bxor" 2
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (let ([va (t-int-v a)] [vb (t-int-v b)])
          (cond
            [(and (not (term? va)) (not (term? vb))) (ret k (t-int (bitwise-xor va vb)))]
            [(equal? va 0) (ret k b)]
            [(equal? vb 0) (ret k a)]
            [else (lx-unknown! "symbolic bxor/2")]))
        (badarg k))))

(defb! E "bnot" 1
  (lambda (k a)
    (if (t-int? a)
        (ret k (t-int (- (- (t-int-v a)) 1)))
        (badarg k))))

(defb! E "bsl" 2
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (let ([va (t-int-v a)] [vb (t-int-v b)])
          (cond
            [(and (not (term? va)) (not (term? vb)) (<= (abs vb) 1024))
             (ret k (t-int (arithmetic-shift va vb)))]
            [(equal? vb 0) (ret k a)]
            [(and (not (term? vb)) (>= vb 0) (<= vb 30))
             (ret k (t-int (* va (expt 2 vb))))]
            [else (lx-unknown! "symbolic bsl/2")]))
        (badarg k))))

(defb! E "bsr" 2
  (lambda (k a b)
    (if (and (t-int? a) (t-int? b))
        (let ([va (t-int-v a)] [vb (t-int-v b)])
          (cond
            [(and (not (term? va)) (not (term? vb)) (<= (abs vb) 1024))
             (ret k (t-int (arithmetic-shift va (- vb))))]
            [(equal? vb 0) (ret k a)]
            [(and (not (term? vb)) (>= vb 0) (<= vb 30))
             (ret k (t-int (floor (/ va (expt 2 vb)))))]
            [else (lx-unknown! "symbolic bsr/2")]))
        (badarg k))))

;; Binary helpers
(defb! E "binary_to_list" 1
  (lambda (k a)
    (if (and (t-bits? a) (= (t-bits-last a) 0))
        (ret k (list->term (map t-int (t-bits-bytes a)) (t-nil)))
        (badarg k))))

(defb! E "list_to_binary" 1
  (lambda (k a)
    (let ([xs (term->list a)])
      (cond
        [(not xs) (badarg k)]
        [(andmap t-int? xs)
         (let ([bs (map t-int-v xs)])
           (lx-branch (all-of (map (lambda (b) (&& (<= 0 b) (<= b 255))) bs))
                      (lambda () (ret k (t-bits bs 0)))
                      (lambda () (badarg k))))]
        [else (lx-unknown! "list_to_binary/1 on nested iolist")]))))

(defb! E "iolist_to_binary" 1
  (lambda (k a)
    (cond
      [(and (t-bits? a) (= (t-bits-last a) 0)) (ret k a)]
      [(term->list a)
       => (lambda (xs)
            (if (andmap t-int? xs)
                (let ([bs (map t-int-v xs)])
                  (lx-branch (all-of (map (lambda (b) (&& (<= 0 b) (<= b 255))) bs))
                             (lambda () (ret k (t-bits bs 0)))
                             (lambda () (badarg k))))
                (lx-unknown! "iolist_to_binary/1 on nested iolist")))]
      [else (badarg k)])))

(defb! E "binary_part" 3
  (lambda (k bin pos len)
    (if (and (t-bits? bin) (= (t-bits-last bin) 0) (t-int? pos) (t-int? len))
        (let ([p (t-int-v pos)] [l (t-int-v len)] [bs (t-bits-bytes bin)])
          (if (or (term? p) (term? l))
              (lx-unknown! "binary_part/3 with symbolic slice bounds")
              (let* ([n (length bs)]
                     [start (if (< l 0) (+ p l) p)]
                     [size (abs l)])
                (if (and (>= start 0) (<= (+ start size) n))
                    (ret k (t-bits (take (drop bs start) size) 0))
                    (badarg k)))))
        (badarg k))))

;; Function application
(defb! E "apply" 2
  (lambda (k f a)
    (let ([args (term->list a)])
      (if args (apply-fun f args k) (badarg k)))))

(defb! E "apply" 3
  (lambda (k m f a)
    (let ([args (term->list a)])
      (if (and (t-atom? m) (t-atom? f) args)
          (call-fn (qualify (t-atom-name m)) (t-atom-name f) args k)
          (lx-unknown! "apply/3 on computed arguments")))))

;; ---------------------------------------------------------------------------
;; Inputs
;; ---------------------------------------------------------------------------

(define (fresh-int)
  (define-symbolic* i integer?)
  (t-int i))

(define (fresh-bool)
  (define-symbolic* b boolean?)
  (t-bool b))

(define (ints n)
  (if (= n 0) '() (cons (fresh-int) (ints (- n 1)))))

;; The atoms that the code reached from `keys` names, other than in the
;; reasons it raises, and the functions it names that capture nothing, so that
;; inputs include the atoms and functions the law is about. Gives a pair.
(define (extract-struct-fields entries)
  (let loop ([es entries] [struct-name #f] [fields '()])
    (if (null? es)
        (if struct-name (cons struct-name (reverse fields)) #f)
        (let* ([e (car es)]
               [k (hash-ref e 'key #f)]
               [v (hash-ref e 'value #f)])
          (if (and (hash? k) (string=? (kind-of k) "atom"))
              (let ([kname (hash-ref k 'value)])
                (if (string=? kname "__struct__")
                    (if (and (hash? v) (string=? (kind-of v) "atom"))
                        (loop (cdr es) (hash-ref v 'value) fields)
                        (loop (cdr es) struct-name fields))
                    (loop (cdr es) struct-name (cons kname fields))))
              (loop (cdr es) struct-name fields))))))

(define (collect-literals keys)
  (let ([seen (make-hash)] [atoms '()] [funs '()] [structs '()])
    (letrec ([add! (lambda (name)
                     (unless (or (member name atoms)
                                 (member name '("true" "false" "nil" "__struct__")))
                       (set! atoms (cons name atoms))))]
             [add-struct! (lambda (sf)
                            (when (and sf (not (assoc (car sf) structs)))
                              (set! structs (cons sf structs))))]
             [visit (lambda (key)
                      (unless (hash-ref seen key #f)
                        (hash-set! seen key #t)
                        (let ([d (hash-ref defs key #f)])
                          (when d (walk (hash-ref (cdr d) 'body) (car d))))))]
             [walk (lambda (j mod)
                     (cond
                       [(hash? j)
                        (let ([kind (kind-of j)])
                          (cond
                            [(string=? kind "atom") (add! (hash-ref j 'value))]
                            [(string=? kind "raise") (void)]
                            [(string=? kind "function")
                             (let ([key (string-append "fun:" (def-key (hash-ref j 'module)
                                                                        (hash-ref j 'name)
                                                                        (hash-ref j 'arity)))])
                               (when (and (null? (hash-ref j 'captures)) (not (hash-ref seen key #f)))
                                 (hash-set! seen key #t)
                                 (set! funs (cons j funs))))]
                            [else
                             (when (or (string=? kind "map") (string=? kind "map_pattern"))
                               (add-struct! (extract-struct-fields (hash-ref j 'entries '()))))
                             (when (string=? kind "local_call")
                               (visit (def-key mod (hash-ref j 'name) (length (hash-ref j 'args)))))
                             (when (string=? kind "remote_call")
                               (visit (def-key (hash-ref j 'module) (hash-ref j 'name)
                                               (length (hash-ref j 'args)))))
                             (for ([(key value) (in-hash j)])
                               (unless (member key '(span kind module name))
                                 (walk value mod)))]))]
                       [(pair? j) (for ([x j]) (walk x mod))]
                       [else (void)]))])
      (for ([key keys]) (visit key))
      (list (take-up-to (reverse atoms) 4)
            (take-up-to (reverse funs) 2)
            (take-up-to (reverse structs) 2)))))

;; Makers of inputs, the likeliest first: laws of several parameters only try
;; the first few for each.
(define (fresh-byte)
  (define-symbolic* b integer?)
  b)

(define (term-constraints t)
  (cond
    [(t-bits? t)
     (all-of (map (lambda (b) (&& (<= 0 b) (<= b 255))) (t-bits-bytes t)))]
    [(t-cons? t) (&& (term-constraints (t-cons-hd t)) (term-constraints (t-cons-tl t)))]
    [(t-tuple? t) (all-of (map term-constraints (t-tuple-elems t)))]
    [(t-map? t)
     (all-of (map (lambda (e) (&& (term-constraints (car e)) (term-constraints (cdr e))))
                  (t-map-entries t)))]
    [else #t]))

(define (shape-makers atoms funs structs)
  (let ([key (if (null? atoms) "a" (car atoms))])
    (append
     (map (lambda (sf)
            (lambda ()
              (t-map (cons (cons (t-atom "__struct__") (t-atom (car sf)))
                           (map (lambda (f) (cons (t-atom f) (fresh-int))) (cdr sf))))))
          structs)
     (list fresh-int
           (lambda () (list->term (ints 2) (t-nil)))
           fresh-bool
           (lambda () (t-atom "nil"))
           (lambda () (t-nil))
           (lambda () (t-tuple (ints 2)))
           (lambda () (list->term (ints 1) (t-nil)))
           (lambda () (t-bits '() 0))
           (lambda () (t-bits (list (fresh-byte)) 0))
           (lambda () (t-bits (list (fresh-byte) (fresh-byte)) 0)))
     (map (lambda (a) (lambda () (t-atom a))) atoms)
     (map (lambda (j)
            (lambda ()
              (t-fun (if (hash-ref j 'external #f) #t #f)
                     (hash-ref j 'module)
                     (hash-ref j 'name)
                     (hash-ref j 'arity)
                     '())))
          funs)
     (list (lambda () (list->term (ints 3) (t-nil))))
     (map (lambda (a) (lambda () (t-tuple (list (t-atom a) (fresh-int)))))
          (take-up-to atoms 2))
     (list (lambda () (t-map '()))
           (lambda () (t-map (list (cons (t-atom key) (fresh-int)))))
           (lambda () (list->term (list (t-tuple (ints 2))) (t-nil)))
           (lambda () (t-atom "lynx_other"))))))

(define (shape-limit n total)
  (let loop ([m total])
    (if (or (<= m 1) (<= (expt m n) max-combos)) (max m 1) (loop (- m 1)))))

(define (product lists)
  (if (null? lists)
      (list '())
      (let ([rest (product (cdr lists))])
        (apply append
               (map (lambda (x) (map (lambda (r) (cons x r)) rest)) (car lists))))))

;; ---------------------------------------------------------------------------
;; Printing, in Elixir's syntax
;; ---------------------------------------------------------------------------

(define (concrete x sol default)
  (let ([y (if (and sol (term? x)) (evaluate x sol) x)])
    (if (term? y) default y)))

(define (show-atom name)
  (cond [(string=? name "nil") "nil"]
        [(elixir-module? name) (substring name 7)]
        [(regexp-match? #px"^[a-z_][a-zA-Z0-9_@]*[?!]?$" name) (string-append ":" name)]
        [else (format ":~s" name)]))

(define (show v sol)
  (cond
    [(t-int? v) (number->string (concrete (t-int-v v) sol 0))]
    [(t-bool? v) (if (concrete (t-bool-f v) sol #f) "true" "false")]
    [(t-atom? v) (show-atom (t-atom-name v))]
    [(t-nil? v) "[]"]
    [(t-cons? v)
     (let loop ([t v] [acc '()])
       (cond [(t-cons? t) (loop (t-cons-tl t) (cons (show (t-cons-hd t) sol) acc))]
             [(t-nil? t) (string-append "[" (join (reverse acc) ", ") "]")]
             [else (string-append "[" (join (reverse acc) ", ") " | " (show t sol) "]")]))]
    [(t-tuple? v)
     (string-append "{" (join (map (lambda (x) (show x sol)) (t-tuple-elems v)) ", ") "}")]
    [(t-map? v)
     (string-append
      "%{"
      (join (map (lambda (entry)
                   (string-append (show (car entry) sol) " => " (show (cdr entry) sol)))
                 (t-map-entries v))
            ", ")
      "}")]
    [(t-bits? v)
     (string-append "<<"
                    (join (map (lambda (b) (number->string (concrete b sol 0))) (t-bits-bytes v)) ", ")
                    ">>")]
    [(t-pid? v) (format "#PID<0.~a.0>" (t-pid-id v))]
    [(t-ref? v) (format "#Reference<0.0.0.~a>" (t-ref-id v))]
    [(t-float? v) "a float"]
    [(t-fun? v) (format "&~a.~a/~a" (t-fun-module v) (t-fun-name v) (t-fun-arity v))]
    [else "a term"]))

(define (param-name p index)
  (cond [(string? p) p]
        [(and (hash? p) (string? (hash-ref p 'name #f))) (hash-ref p 'name)]
        [else (format "arg~a" index)]))

(define (show-args params args sol)
  (let loop ([ps params] [as args] [i 0] [acc '()])
    (if (or (null? ps) (null? as))
        (join (reverse acc) ", ")
        (loop (cdr ps) (cdr as) (+ i 1)
              (cons (format "~a = ~a" (param-name (car ps) i) (show (car as) sol)) acc)))))

(define (show-result r sol)
  (if (r-ok? r)
      (format "ensures returned ~a" (show (r-ok-v r) sol))
      (format "ensures raised ~a: ~a" (r-exn-class r) (show (r-exn-reason r) sol))))

;; ---------------------------------------------------------------------------
;; Laws
;; ---------------------------------------------------------------------------

;; Ends the law with a counterexample when `violated` can hold on this path.
(define (leaf! violated r)
  (let ([f (&& path-cond violated)])
    (cond
      [(term? f)
       (let ([s (lx-solve f)])
         (cond [(sat? s) (raise (lx-abort 'counterexample (list s r)))]
               [(unsat? s) (void)]
               [else (note-unknown! "a query the solver could not decide")]))]
      [f (raise (lx-abort 'counterexample (list #f r)))]
      [else (void)])))

(define (run-law req-def ens-def args concurrent? reaches?)
  (let ([ensures
         (lambda ()
           (set! reached (|| reached path-cond))
           (set! explored-paths (+ explored-paths 1))
           (when concurrent?
             (set! conc-state (make-cstate))
             (set! proc-self (t-pid 0)))
           (call-def ens-def args
                     (lambda (r)
                       (if reaches?
                           (when (and (r-ok? r) (t-bool? (r-ok-v r)))
                             (let ([f (&& path-cond (t-bool-f (r-ok-v r)))])
                               (cond
                                 [(term? f)
                                  (when (sat? (lx-solve f))
                                    (raise (lx-abort 'witness #t)))]
                                 [f (raise (lx-abort 'witness #t))])))
                           (if (and (r-ok? r) (t-bool? (r-ok-v r)))
                               (leaf! (! (t-bool-f (r-ok-v r))) r)
                               (leaf! #t r))))))])
    (if req-def
        (call-def req-def args
                  (lambda (r)
                    (when (and (r-ok? r) (t-bool? (r-ok-v r)))
                      (lx-branch (t-bool-f (r-ok-v r)) ensures (lambda () (void))))))
        (ensures))))

(define (report status label message)
  (if message
      (printf "[~a] ~a: ~a\n" status label message)
      (printf "[~a] ~a\n" status label))
  (flush-output))

(define (feasible-unknowns)
  (let loop ([entries (hash->list unknowns)] [acc '()])
    (cond [(null? entries) (reverse acc)]
          [(>= (length acc) 20) (reverse acc)]
          [(feasible? (cdr (car entries))) (loop (cdr entries) (cons (car (car entries)) acc))]
          [else (loop (cdr entries) acc)])))

(define (not-modelled reasons)
  (string-append "not modelled: " (join (take-up-to reasons 4) "; ")
                 (if (> (length reasons) 4) "; ..." "")))

(define (find-def mod name arity)
  (hash-ref defs (def-key mod name arity) #f))

;; Infer strict parameter types from top-level conjunctions in `requires:`.
;; Returns a hash mapping param var-key -> type symbol ('integer, 'boolean,
;; 'binary, 'list, 'tuple, 'map, 'atom).
(define (var-name-of e)
  (and (hash? e) (string=? (kind-of e) "var") (hash-ref e 'name #f)))

(define (returns-false? e)
  (and (hash? e)
       (string=? (kind-of e) "return")
       (let ([vs (hash-ref e 'values '())])
         (and (= (length vs) 1)
              (hash? (car vs))
              (string=? (kind-of (car vs)) "atom")
              (equal? (hash-ref (car vs) 'value #f) "false")))))

(define (guard->type name)
  (cond
    [(string=? name "is_integer") 'integer]
    [(string=? name "is_boolean") 'boolean]
    [(or (string=? name "is_binary") (string=? name "is_bitstring")) 'binary]
    [(string=? name "is_list") 'list]
    [(string=? name "is_tuple") 'tuple]
    [(string=? name "is_map") 'map]
    [(string=? name "is_atom") 'atom]
    [else #f]))

(define (infer-param-types req-def)
  (let ([types (make-hash)] [visited (make-hash)])
    (define (record! vname t)
      (when (and vname t (not (hash-ref types vname #f)))
        (hash-set! types vname t)))
    (define (walk-conj e mod alias-env depth)
      (when (and (hash? e) (< depth 20))
        (let ([kind (kind-of e)])
          (cond
            [(string=? kind "remote_call")
             (let ([m (hash-ref e 'module "")]
                   [nm (hash-ref e 'name "")]
                   [args (hash-ref e 'args '())])
               (cond
                 [(and (string=? m "Erlang.erlang") (= (length args) 1))
                  (let* ([t (guard->type nm)]
                         [vn (var-name-of (car args))]
                         [orig (if vn (hash-ref alias-env vn vn) #f)])
                    (record! orig t))]
                 [(and (string=? m "Erlang.erlang") (string=? nm "and") (= (length args) 2))
                  (for ([a args])
                    (let ([vn (var-name-of a)])
                      (when (and vn (hash-ref alias-env vn #f))
                        (walk-conj (hash-ref alias-env vn) mod alias-env (+ depth 1)))))]))]
            [(string=? kind "local_call")
             (let* ([nm (hash-ref e 'name "")]
                    [args (hash-ref e 'args '())]
                    [key (def-key mod nm (length args))])
               (unless (hash-ref visited key #f)
                 (hash-set! visited key #t)
                 (let ([d (hash-ref defs key #f)])
                   (when d
                     (let* ([ps (hash-ref (cdr d) 'params '())]
                            [sub-env (make-hash)])
                       (for ([p ps] [a args])
                         (let* ([pvn (var-name-of p)]
                                [avn (var-name-of a)]
                                [orig (if avn (hash-ref alias-env avn avn) #f)])
                           (when (and pvn orig) (hash-set! sub-env pvn orig))))
                       (walk-conj (hash-ref (cdr d) 'body) (car d) sub-env (+ depth 1)))))))]
            [(string=? kind "bind")
             (let* ([vs (hash-ref e 'vars '())]
                    [comp (hash-ref e 'computation #f)]
                    [body (hash-ref e 'body #f)])
               (if (and (= (length vs) 1) (var-name-of (car vs)))
                   (let ([env2 (hash-copy alias-env)])
                     (hash-set! env2 (var-name-of (car vs)) comp)
                     (walk-conj body mod env2 (+ depth 1)))
                   (walk-conj body mod alias-env (+ depth 1))))]
            [(string=? kind "match")
             ;; Core Erlang `a andalso b`: case a of true -> b; false -> false end
             (let ([exps (hash-ref e 'expressions '())]
                   [cases (hash-ref e 'cases '())])
               (when (and (= (length exps) 1) (>= (length cases) 2))
                 (let ([c1 (car cases)] [c2 (cadr cases)])
                   (when (returns-false? (hash-ref c2 'body #f))
                     (let* ([scrut (car exps)]
                            [vn (var-name-of scrut)]
                            [bound (if vn (hash-ref alias-env vn #f) #f)])
                       (when (hash? bound)
                         (walk-conj bound mod alias-env (+ depth 1)))
                       (walk-conj (hash-ref c1 'body #f) mod alias-env (+ depth 1)))))))]))))
    (when req-def
      (let* ([mod (car req-def)]
             [j (cdr req-def)]
             [env0 (make-hash)])
        (for ([p (hash-ref j 'params '())])
          (let ([vn (var-name-of p)])
            (when vn (hash-set! env0 vn vn))))
        (walk-conj (hash-ref j 'body) mod env0 0)))
    types))

(define (makers-for-type t atoms funs structs default-makers)
  (let ([key (if (null? atoms) "a" (car atoms))])
    (case t
      [(integer) (list fresh-int)]
      [(boolean) (list fresh-bool)]
      [(binary)
       (list (lambda () (t-bits '() 0))
             (lambda () (t-bits (list (fresh-byte)) 0))
             (lambda () (t-bits (list (fresh-byte) (fresh-byte)) 0))
             (lambda () (t-bits (list (fresh-byte) (fresh-byte) (fresh-byte)) 0))
             (lambda () (t-bits (list (fresh-byte) (fresh-byte) (fresh-byte) (fresh-byte)) 0)))]
      [(list)
       (list (lambda () (t-nil))
             (lambda () (list->term (ints 1) (t-nil)))
             (lambda () (list->term (ints 2) (t-nil)))
             (lambda () (list->term (ints 3) (t-nil)))
             (lambda () (list->term (ints 4) (t-nil)))
             (lambda () (list->term (list (t-tuple (ints 2))) (t-nil))))]
      [(tuple)
       (append (list (lambda () (t-tuple (ints 2)))
                     (lambda () (t-tuple (ints 3))))
               (map (lambda (a) (lambda () (t-tuple (list (t-atom a) (fresh-int)))))
                    (take-up-to atoms 2)))]
      [(map)
       (append (map (lambda (sf)
                      (lambda ()
                        (t-map (cons (cons (t-atom "__struct__") (t-atom (car sf)))
                                     (map (lambda (f) (cons (t-atom f) (fresh-int))) (cdr sf))))))
                    structs)
               (list (lambda () (t-map '()))
                     (lambda () (t-map (list (cons (t-atom key) (fresh-int)))))))]
      [(atom)
       (append (map (lambda (a) (lambda () (t-atom a))) atoms)
               (list (lambda () (t-atom "nil"))
                     (lambda () (t-atom "lynx_other"))))]
      [else default-makers])))

(define (run-theorem label impl-mod params req-name ens-name concurrent? reaches?)
  (let* ([n (length params)]
         [ens-def (find-def impl-mod ens-name n)]
         [req-def (if req-name (find-def impl-mod req-name n) #f)])
    (cond
      [(not ens-def) (report "SKIP" label "the ensures function was not found")]
      [(and req-name (not req-def)) (report "SKIP" label "the requires function was not found")]
      [else
       (set! steps 0)
       (set! explored-paths 0)
       (hash-clear! unknowns)
       (let* ([literals (collect-literals
                         (append (list (def-key impl-mod ens-name n))
                                 (if req-name (list (def-key impl-mod req-name n)) '())))]
              [atoms (car literals)]
              [funs (cadr literals)]
              [structs (caddr literals)]
              [default-makers (shape-makers atoms funs structs)]
              [inferred (infer-param-types req-def)]
              [req-params (if req-def (hash-ref (cdr req-def) 'params '()) '())]
              [param-types
               (if (= (length req-params) n)
                   (map (lambda (p) (hash-ref inferred (var-name-of p) #f)) req-params)
                   (map (lambda (_) #f) params))]
              [unbounded-complete?
               (and (not concurrent?)
                    (not reaches?)
                    (andmap (lambda (t) (or (eq? t 'integer) (eq? t 'boolean))) param-types))]
              [per-param-makers
               (map (lambda (t)
                      (makers-for-type t atoms funs structs default-makers))
                    param-types)]
              [max-per (shape-limit (max n 1) (apply max (cons 1 (map length per-param-makers))))]
              [limited-per (map (lambda (ms) (take-up-to ms max-per)) per-param-makers)]
              [combos (product limited-per)]
              [any-reached #f]
              [outcome
               (let loop ([cs combos])
                 (if (null? cs)
                     #f
                     (let* ([args (map (lambda (make) (make)) (car cs))]
                            [result
                             (begin
                               (set! path-cond (all-of (map term-constraints args)))
                               (set! path-forks 0)
                               (set! path-calls 0)
                               (set! proc-dict '())
                               (set! proc-next-ref 1)
                               (set! proc-self (t-pid 0))
                               (set! conc-state #f)
                               (set! reached #f)
                               (with-handlers
                                 ([lx-abort?
                                   (lambda (a)
                                     (cond
                                       [(eq? (lx-abort-kind a) 'counterexample)
                                        (list 'counterexample args
                                              (car (lx-abort-info a))
                                              (cadr (lx-abort-info a))
                                              (if conc-state (cstate-format-trace conc-state) #f)
                                              path-forks)]
                                       [(eq? (lx-abort-kind a) 'witness)
                                        (list 'witness)]
                                       [else (list 'stopped (lx-abort-info a))]))]
                                  [path-end? (lambda (e) #f)])
                                 (run-law req-def ens-def args concurrent? reaches?)
                                 #f))])
                       (unless any-reached
                         (when (feasible? reached) (set! any-reached #t)))
                       (if result result (loop (cdr cs))))))])
         (cond
           [(and outcome (eq? (car outcome) 'witness))
            (report "PASS (bounded)" label (format "witness found (~a paths)" explored-paths))]
           [(and outcome (eq? (car outcome) 'counterexample))
            (let* ([args (cadr outcome)]
                   [sol (caddr outcome)]
                   [r (cadddr outcome)]
                   [trace (list-ref outcome 4)]
                   [forks (list-ref outcome 5)]
                   [base (if (null? args)
                             (show-result r sol)
                             (format "~a -- ~a" (show-args params args sol) (show-result r sol)))]
                   [with-trace (if (and trace (not (string=? trace "")))
                                   (format "~a [schedule: ~a]" base trace)
                                   base)]
                   [msg (if (> forks 0)
                            (format "~a [forks: ~a]" with-trace forks)
                            with-trace)])
              (report "FAIL (counterexample)" label msg))]
           [outcome
            (report "PARTIAL" label (format "no counterexample before ~a" (cadr outcome)))]
           [reaches?
            (report "PARTIAL" label "no witness found within bounds")]
           [else
            (let ([reasons (feasible-unknowns)])
              (cond
                [(and (null? reasons) any-reached unbounded-complete?)
                 (report "PROVED (SMT)" label
                         (format "all inputs verified (~a paths)" explored-paths))]
                [(and (null? reasons) any-reached)
                 (report "PASS (bounded)" label
                         (format "~a paths explored" explored-paths))]
                [(and (null? reasons) req-def)
                 (report "VACUOUS" label
                         (if unbounded-complete?
                             "requires is unsatisfiable (law holds vacuously)"
                             "no input within the bounds satisfies requires"))]
                [(null? reasons)
                 (report "SKIP" label "no input within the bounds satisfies requires")]
                [any-reached
                 (report "PARTIAL" label
                         (string-append "no counterexample; " (not-modelled reasons)))]
                [else (report "SKIP" label (not-modelled reasons))]))]))])))

(define (supported-purity? helper)
  (let ([purity (hash-ref helper 'purity "pure")])
    (and (string? purity)
         (or (string=? purity "pure")
             (string=? purity "apply")
             (string=? purity "sequential")
             (string=? purity "concurrent")))))

(define (concurrent-purity? helper)
  (and (hash? helper)
       (equal? (hash-ref helper 'purity "pure") "concurrent")))

(define (check-theorem law-mod thm)
  (let* ([label (format "~a.~a" law-mod (hash-ref thm 'name))]
         [ens (hash-ref thm 'ensures #f)]
         [rch (hash-ref thm 'reaches #f)]
         [prop (or ens rch)]
         [reaches? (and (not ens) (hash? rch))]
         [req (hash-ref thm 'requires #f)]
         ;; Laws live in `<Mod>._laws`; what they require and ensure, in `<Mod>`.
         [impl-mod (regexp-replace #rx"[.]_?laws$" law-mod "")])
    (cond
      [(not (hash? prop)) (report "SKIP" label "not an ensures or reaches law")]
      [(not (and (supported-purity? prop) (or (not (hash? req)) (supported-purity? req))))
       (report "SKIP" label "the law purity is not supported")]
      [else
       (with-handlers ([exn:fail?
                        (lambda (e)
                          (report "SKIP" label (format "falsifier error: ~a" (exn-message e))))])
         (run-theorem label impl-mod (hash-ref thm 'params)
                      (if (hash? req) (hash-ref req 'name) #f)
                      (hash-ref prop 'name)
                      (or (concurrent-purity? prop) (concurrent-purity? req))
                      reaches?))])))

;; ---------------------------------------------------------------------------
;; Entry
;; ---------------------------------------------------------------------------

(define (parse-args argv)
  (let loop ([i 0] [pos '()])
    (if (>= i (vector-length argv))
        (reverse pos)
        (let ([arg (vector-ref argv i)])
          (cond
            [(and (string=? arg "--max-combos") (< (+ i 1) (vector-length argv)))
             (let ([v (string->number (vector-ref argv (+ i 1)))])
               (when v (set! max-combos v)))
             (loop (+ i 2) pos)]
            [(and (string=? arg "--max-steps") (< (+ i 1) (vector-length argv)))
             (let ([v (string->number (vector-ref argv (+ i 1)))])
               (when v (set! max-steps v)))
             (loop (+ i 2) pos)]
            [(and (string=? arg "--max-path-calls") (< (+ i 1) (vector-length argv)))
             (let ([v (string->number (vector-ref argv (+ i 1)))])
               (when v (set! max-path-calls v)))
             (loop (+ i 2) pos)]
            [(and (string=? arg "--solver-timeout") (< (+ i 1) (vector-length argv)))
             (let ([v (string->number (vector-ref argv (+ i 1)))])
               (when v (set! solver-timeout-ms v)))
             (loop (+ i 2) pos)]
            [(string=? arg "--server")
             (set! server-mode? #t)
             (loop (+ i 1) pos)]
            [else (loop (+ i 1) (cons arg pos))])))))

(define (run-file! json-path seconds)
  (let ([deadline (+ (current-inexact-milliseconds) (* 1000 seconds))])
    (load-ir! json-path)
    (let loop ([ts theorems])
      (unless (null? ts)
        (let ([now (current-inexact-milliseconds)])
          (if (>= now deadline)
              (report "SKIP" (format "~a.~a" (car (car ts)) (hash-ref (cdr (car ts)) 'name))
                      "the time limit")
              (begin
                ;; Each law may take twice its share of what is left.
                (set! law-deadline
                      (min deadline (+ now (max 2000 (/ (* 2 (- deadline now)) (length ts))))))
                (check-theorem (car (car ts)) (cdr (car ts))))))
        (loop (cdr ts))))))

(define (run-server!)
  (current-solver (z3 #:options (hash ':timeout solver-timeout-ms)))
  (let loop ()
    (let ([line (read-line)])
      (unless (eof-object? line)
        (let ([trimmed (string-trim line)])
          (when (> (string-length trimmed) 0)
            (with-handlers ([exn:fail?
                             (lambda (e)
                               (printf "[ERROR] ~a\n" (exn-message e)))])
              (let* ([req (string->jsexpr trimmed)]
                     [json-path (hash-ref req 'json)]
                     [seconds (hash-ref req 'timeout 30)]
                     [mc (hash-ref req 'max_combos #f)]
                     [ms (hash-ref req 'max_steps #f)]
                     [mpc (hash-ref req 'max_path_calls #f)]
                     [st (hash-ref req 'solver_timeout #f)])
                (set! max-combos (if mc mc 250))
                (set! max-steps (if ms ms 300000))
                (set! max-path-calls (if mpc mpc 400))
                (when (and st (not (= st solver-timeout-ms)))
                  (set! solver-timeout-ms st)
                  (current-solver (z3 #:options (hash ':timeout solver-timeout-ms))))
                (run-file! json-path seconds)))
            (printf "---END---\n")
            (flush-output)))
        (loop)))))

(define (main argv)
  (let ([pos (parse-args argv)])
    (cond
      [server-mode? (run-server!)]
      [(null? pos)
       (eprintf "usage: racket falsifier.rkt translation.json [seconds] [--max-combos N] [--max-steps N] [--max-path-calls N] [--solver-timeout MS] | --server\n")
       (exit 2)]
      [else
       (current-solver (z3 #:options (hash ':timeout solver-timeout-ms)))
       (let ([json-path (car pos)]
             [seconds (or (and (not (null? (cdr pos))) (string->number (cadr pos))) 60)])
         ;; The limits above are checked between calls; this one also covers a
         ;; solver query that does not return.
         (thread (lambda ()
                   (sleep (+ (* 2 seconds) 10))
                   (eprintf "falsifier: timed out\n")
                   (exit 3)))
         (run-file! json-path seconds))])))

(main (current-command-line-arguments))
