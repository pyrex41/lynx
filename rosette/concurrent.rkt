#lang rosette

;; Bounded interleaving scheduler for concurrent Lynx laws.
;;
;; Maintains an immutable process table so CPS path-forking in `falsifier.rkt`
;; can backtrack cleanly across both symbolic branches and schedule choices.

(provide (struct-out cproc)
         (struct-out cstate)
         make-cstate
         cstate-proc
         cstate-update-proc
         cstate-spawn
         cstate-send
         cstate-runnable-pids
         cstate-format-trace)

(struct cproc (pid mailbox dict status cont result) #:transparent)
(struct cstate (procs next-pid trace steps) #:transparent)

(define (make-cstate)
  (cstate (list (cproc 0 '() '() 'running #f #f)) 1 '() 0))

(define (cstate-proc st pid)
  (findf (lambda (p) (= (cproc-pid p) pid)) (cstate-procs st)))

(define (cstate-update-proc st pid fn)
  (struct-copy cstate st
               [procs (map (lambda (p)
                             (if (= (cproc-pid p) pid) (fn p) p))
                           (cstate-procs st))]))

(define (cstate-spawn st thunk)
  (let* ([pid (cstate-next-pid st)]
         [p (cproc pid '() '() 'running thunk #f)]
         [st2 (struct-copy cstate st
                           [procs (append (cstate-procs st) (list p))]
                           [next-pid (+ pid 1)]
                           [trace (cons (format "spawn #PID<0.~a.0>" pid) (cstate-trace st))]
                           [steps (+ (cstate-steps st) 1)])])
    (cons pid st2)))

(define (cstate-send st from-pid to-pid msg show-msg)
  (let ([target (cstate-proc st to-pid)])
    (if (not target)
        st
        (let ([st2 (cstate-update-proc
                    st to-pid
                    (lambda (p)
                      (struct-copy cproc p
                                   [mailbox (append (cproc-mailbox p) (list msg))]
                                   [status (if (eq? (cproc-status p) 'waiting)
                                               'running
                                               (cproc-status p))])))])
          (struct-copy cstate st2
                       [trace (cons (format "#PID<0.~a.0> ! #PID<0.~a.0>: ~a"
                                            from-pid to-pid show-msg)
                                    (cstate-trace st2))]
                       [steps (+ (cstate-steps st2) 1)])))))

(define (cstate-runnable-pids st)
  (filter-map (lambda (p)
                (and (eq? (cproc-status p) 'running)
                     (cproc-cont p)
                     (cproc-pid p)))
              (cstate-procs st)))

(define (cstate-format-trace st)
  (string-join (reverse (cstate-trace st)) " -> "))
