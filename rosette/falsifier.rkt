#lang rosette

(require json)

;; --- Lynx Term & Except Representation ---
(struct term-int (val) #:transparent)
(struct term-atom (val) #:transparent)
(struct term-nil () #:transparent)
(struct term-cons (head tail) #:transparent)
(struct term-tuple (elems) #:transparent)
(struct term-map (entries) #:transparent)

(struct except-ok (val) #:transparent)
(struct except-err (err) #:transparent)
(struct except-unknown (reason) #:transparent)

(define (term-true) (term-atom "true"))
(define (term-false) (term-atom "false"))
(define (bool->term b) (if b (term-true) (term-false)))

(define (term-equal? a b)
  (cond
    [(and (term-int? a) (term-int? b)) (= (term-int-val a) (term-int-val b))]
    [(and (term-atom? a) (term-atom? b)) (equal? (term-atom-val a) (term-atom-val b))]
    [(and (term-nil? a) (term-nil? b)) #t]
    [(and (term-cons? a) (term-cons? b))
     (and (term-equal? (term-cons-head a) (term-cons-head b))
          (term-equal? (term-cons-tail a) (term-cons-tail b)))]
    [(and (term-tuple? a) (term-tuple? b))
     (and (= (length (term-tuple-elems a)) (length (term-tuple-elems b)))
          (andmap term-equal? (term-tuple-elems a) (term-tuple-elems b)))]
    [(and (term-map? a) (term-map? b))
     (and (= (length (term-map-entries a)) (length (term-map-entries b)))
          (andmap (lambda (ea eb)
                    (and (term-equal? (car ea) (car eb))
                         (term-equal? (cdr ea) (cdr eb))))
                  (term-map-entries a)
                  (term-map-entries b)))]
    [else #f]))

(define (eval-builtin mod name args)
  (match (list mod name args)
    [(list "Erlang.erlang" "+" (list (term-int a) (term-int b)))
     (except-ok (term-int (+ a b)))]
    [(list "Erlang.erlang" "-" (list (term-int a) (term-int b)))
     (except-ok (term-int (- a b)))]
    [(list "Erlang.erlang" "*" (list (term-int a) (term-int b)))
     (except-ok (term-int (* a b)))]
    [(list "Erlang.erlang" "=:=" (list a b))
     (except-ok (bool->term (term-equal? a b)))]
    [(list "Erlang.erlang" "==" (list a b))
     (except-ok (bool->term (term-equal? a b)))]
    [(list "Erlang.erlang" "<" (list (term-int a) (term-int b)))
     (except-ok (bool->term (< a b)))]
    [(list "Erlang.erlang" ">" (list (term-int a) (term-int b)))
     (except-ok (bool->term (> a b)))]
    [(list "Erlang.erlang" "=<" (list (term-int a) (term-int b)))
     (except-ok (bool->term (<= a b)))]
    [(list "Erlang.erlang" ">=" (list (term-int a) (term-int b)))
     (except-ok (bool->term (>= a b)))]
    [(list "Erlang.erlang" "is_integer" (list a))
     (except-ok (bool->term (term-int? a)))]
    [(list "Erlang.erlang" "is_atom" (list a))
     (except-ok (bool->term (term-atom? a)))]
    [(list "Erlang.erlang" "is_list" (list a))
     (except-ok (bool->term (or (term-nil? a) (term-cons? a))))]
    [(list "Erlang.erlang" "is_map" (list a))
     (except-ok (bool->term (term-map? a)))]
    [(list "Erlang.erlang" "is_float" (list _))
     (except-ok (term-false))]
    [(list "Erlang.erlang" "map_size" (list (term-map entries)))
     (except-ok (term-int (length entries)))]
    [(list "Erlang.erlang" "max" (list (term-int a) (term-int b)))
     (except-ok (term-int (if (>= a b) a b)))]
    [(list "Erlang.erlang" "length" (list a))
     (let loop ([cur a] [n 0])
       (cond
         [(term-nil? cur) (except-ok (term-int n))]
         [(term-cons? cur) (loop (term-cons-tail cur) (+ n 1))]
         [else (except-err (term-atom "badarg"))]))]
    [_ (except-unknown (format "unsupported builtin ~a:~a/~a" mod name (length args)))]))

(define (bind-except res k)
  (match res
    [(except-ok v) (k v)]
    [(except-err e) (except-err e)]
    [(except-unknown r) (except-unknown r)]))

;; Pattern matching: returns #f on mismatch, or updated env on match
(define (match-pattern pat val env)
  (define kind (hash-ref pat 'kind))
  (match kind
    ["var"
     (define vname (hash-ref pat 'name))
     (hash-set env vname val)]
    ["wildcard" env]
    ["integer"
     (if (and (term-int? val) (= (term-int-val val) (hash-ref pat 'value)))
         env
         #f)]
    ["atom"
     (if (and (term-atom? val) (equal? (term-atom-val val) (hash-ref pat 'value)))
         env
         #f)]
    ["nil"
     (if (term-nil? val) env #f)]
    ["cons"
     (if (term-cons? val)
         (let ([env1 (match-pattern (hash-ref pat 'head) (term-cons-head val) env)])
           (if env1
               (match-pattern (hash-ref pat 'tail) (term-cons-tail val) env1)
               #f))
         #f)]
    ["tuple"
     (define pelems (hash-ref pat 'elements))
     (if (and (term-tuple? val) (= (length (term-tuple-elems val)) (length pelems)))
         (for/fold ([e env]) ([p pelems] [v (term-tuple-elems val)] #:break (not e))
           (match-pattern p v e))
         #f)]
    ["map"
     (if (term-map? val)
         (let ([entries (term-map-entries val)])
           (for/fold ([e env]) ([pe (hash-ref pat 'entries)] #:break (not e))
             (define pkey (eval-expr (hash-ref pe 'key) e "" (hash)))
             (define found (findf (lambda (kv) (term-equal? (car kv) pkey)) entries))
             (if found
                 (match-pattern (hash-ref pe 'value) (cdr found) e)
                 #f)))
         #f)]
    [_ #f]))

(define (eval-match cases vals env mod defs)
  (if (null? cases)
      (except-err (term-atom "function_clause"))
      (let* ([c (first cases)]
             [pats (hash-ref c 'patterns)]
             [env1 (for/fold ([e env]) ([p pats] [v vals] #:break (not e))
                     (match-pattern p v e))])
        (if (not env1)
            (eval-match (rest cases) vals env mod defs)
            (let ([guard (hash-ref c 'guard #f)])
              (if guard
                  (match (eval-expr guard env1 mod defs)
                    [(except-ok (term-atom "true"))
                     (eval-expr (hash-ref c 'body) env1 mod defs)]
                    [_ (eval-match (rest cases) vals env mod defs)])
                  (eval-expr (hash-ref c 'body) env1 mod defs)))))))

(define (eval-expr expr env mod defs)
  (define kind (hash-ref expr 'kind))
  (match kind
    ["var"
     (hash-ref env (hash-ref expr 'name))]
    ["integer"
     (term-int (hash-ref expr 'value))]
    ["atom"
     (term-atom (hash-ref expr 'value))]
    ["nil"
     (term-nil)]
    ["cons"
     (term-cons (eval-expr (hash-ref expr 'head) env mod defs)
                (eval-expr (hash-ref expr 'tail) env mod defs))]
    ["tuple"
     (term-tuple (map (lambda (e) (eval-expr e env mod defs))
                      (hash-ref expr 'elements)))]
    ["map"
     (term-map (map (lambda (e)
                      (cons (eval-expr (hash-ref e 'key) env mod defs)
                            (eval-expr (hash-ref e 'value) env mod defs)))
                    (hash-ref expr 'entries)))]
    ["try"
     (match (eval-expr (hash-ref expr 'body) env mod defs)
       [(except-ok v)
        (define vars (hash-ref expr 'vars))
        (define env2 (if (null? vars) env
                         (hash-set env (hash-ref (first vars) 'name) v)))
        (eval-expr (hash-ref expr 'of) env2 mod defs)]
       [(except-err e)
        (eval-expr (hash-ref expr 'handler) env mod defs)])]
    ["return"
     (define vals (hash-ref expr 'values))
     (except-ok (eval-expr (first vals) env mod defs))]
    ["raise"
     (except-err (eval-expr (hash-ref expr 'reason) env mod defs))]
    ["bind"
     (define comp (eval-expr (hash-ref expr 'computation) env mod defs))
     (define vars (hash-ref expr 'vars))
     (define body (hash-ref expr 'body))
     (bind-except comp
                  (lambda (v)
                    (define vname (hash-ref (first vars) 'name #f))
                    (define env2 (if vname (hash-set env vname v) env))
                    (eval-expr body env2 mod defs)))]
    ["match"
     (define vals (map (lambda (e) (eval-expr e env mod defs))
                       (hash-ref expr 'expressions)))
     (eval-match (hash-ref expr 'cases) vals env mod defs)]
    ["remote_call"
     (define rmod (hash-ref expr 'module))
     (define name (hash-ref expr 'name))
     (define args (map (lambda (a) (eval-expr a env mod defs)) (hash-ref expr 'args)))
     (define arity (length args))
     (if (hash-has-key? defs (list rmod name arity))
         (call-def rmod name args defs)
         (eval-builtin rmod name args))]
    ["local_call"
     (define name (hash-ref expr 'name))
     (define args (map (lambda (a) (eval-expr a env mod defs)) (hash-ref expr 'args)))
     (call-def mod name args defs)]
    [_ (except-unknown (format "unsupported expr ~a" kind))]))

(define (call-def mod name args defs)
  (define key (list mod name (length args)))
  (define fn (hash-ref defs key #f))
  (if (not fn)
      (except-err (term-atom "undef"))
      (let* ([params (hash-ref fn 'params)]
             [env (for/hash ([p params] [a args])
                    (values (hash-ref p 'name) a))])
        (eval-expr (hash-ref fn 'body) env mod defs))))

(define (load-ir json-path)
  (define data (call-with-input-file json-path read-json))
  (define defs (make-hash))
  (define theorems '())
  (for ([file (hash-ref data 'files)])
    (define mod (hash-ref file 'module))
    (for ([decl (hash-ref file 'contents)])
      (match (hash-ref decl 'kind #f)
        ["def"
         (define key (list mod (hash-ref decl 'name) (length (hash-ref decl 'params))))
         (hash-set! defs key decl)]
        ["mutual"
         (for ([d (hash-ref decl 'defs)])
           (define key (list mod (hash-ref d 'name) (length (hash-ref d 'params))))
           (hash-set! defs key d))]
        ["theorem"
         (set! theorems (append theorems (list (cons mod decl))))]
        [_ (void)])))
  (values defs theorems))

;; Symbolic Term generator (bounded: int | atom | nil | cons(int, nil) | map)
(define (make-symbolic-term)
  (define-symbolic* tag integer?)
  (define-symbolic* iv integer?)
  (cond
    [(= tag 0) (term-int iv)]
    [(= tag 1) (term-atom "a")]
    [(= tag 2) (term-nil)]
    [(= tag 3) (term-cons (term-int iv) (term-nil))]
    [else (term-map (list (cons (term-atom "a") (term-int iv))))]))

(define (check-theorem law-mod thm defs)
  (define name (hash-ref thm 'name))
  (define params (hash-ref thm 'params))
  (define req (hash-ref thm 'requires #f))
  (define ens (hash-ref thm 'ensures #f))
  (if (not ens)
      (printf "  [SKIP (unknown)] ~a.~a (no ensures)\n" law-mod name)
      (let ()
        ;; Theorems live in `<Mod>.laws` or `<Mod>._laws`; their requires/ensures live in `<Mod>`
        (define impl-mod (regexp-replace #rx"\\._?laws$" law-mod ""))
        (define sym-args (for/list ([_ params]) (make-symbolic-term)))
        (clear-vc!)
        (define saw-unknown #f)
        (define sol
          (verify
           (begin
             (when req
               (define r (call-def impl-mod (hash-ref req 'name) sym-args defs))
               (when (except-unknown? r) (set! saw-unknown #t))
               (assume (and (except-ok? r)
                            (term-equal? (except-ok-val r) (term-true)))))
             (define e (call-def impl-mod (hash-ref ens 'name) sym-args defs))
             (cond
               [(except-unknown? e) (set! saw-unknown #t)]
               [else
                (assert (and (except-ok? e)
                             (term-equal? (except-ok-val e) (term-true))))]))))
        (cond
          [saw-unknown
           (printf "  [SKIP (unknown)] ~a.~a\n" law-mod name)]
          [(unsat? sol)
           (printf "  [PASS (bounded)] ~a.~a\n" law-mod name)]
          [else
           (printf "  [FAIL (counterexample)] ~a.~a -> ~a\n" law-mod name (evaluate sym-args sol))]))))

(define args (current-command-line-arguments))
(define json-path
  (if (> (vector-length args) 0)
      (vector-ref args 0)
      "../test/fixtures/translations/sum.json"))

(define-values (defs theorems) (load-ir json-path))
(printf "Checking ~a (~a theorems)...\n" json-path (length theorems))
(for ([entry theorems])
  (check-theorem (car entry) (cdr entry) defs))
