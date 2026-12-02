\\ Experimental, inert instruction machine for a bounded concurrency slice.
\\ It is deliberately not imported by the certificate checker. This machine
\\ does not yet decode Core or establish universal/reaches proof obligations.
\\
\\ [configuration next-pid processes]
\\ [process pid lexical-env instructions signal-queue mailbox status]
\\ A signal queue contains [signal sender value]; mailbox holds handled values.
\\ PIDs are local integers in this model; they are not OTP PID encodings.
\\ Compared with Lean/Lynx/Concurrent.lean State.send, State.handle and
\\ Task.transitions, and OTP-27.3.4.1 erts/emulator/beam/bif.c (erl_send),
\\ erl_message.c (queue_messages), and erl_proc_sig_queue.c (signal handling).
\\ Instructions include self-directed exit: OTP's exit/2 suicide case only,
\\ when target is self and the process does not trap exits. Receive uses a
\\ closed exact-value pattern or any; receive-zero has the bounded zero-timeout
\\ case and first handles pending ordinary message signals.

(define cc.start
  Code -> [configuration 1 [[process 0 [] Code [] [] running]]])

(define cc.value
  [literal Value] _ -> (if (cc.term? Value) [found Value] [unknown "invalid literal"])
  [variable Name] Env -> (cc.lookup Name Env)
  [sequence Start End] _ -> (cc.bounded-sequence Start End)
  [tuple Expressions] Env -> (cc.value-tuple (cc.values Expressions Env))
  _ _ -> [unknown "unsupported expression"])
(define cc.sequence
  Start End -> [nil] where (> Start End)
  Start End -> [cons [integer Start] (cc.sequence (+ Start 1) End)])
(define cc.bounded-sequence
  Start End ->
    (if (and (and (integer? Start) (integer? End))
             (and (and (>= Start 0) (<= Start End)) (<= End 50000)))
      [found (cc.sequence Start End)] [unknown "sequence outside probe bound"]))
(define cc.value-tuple
  [found Values] -> [found [tuple Values]]
  [unknown Reason] -> [unknown Reason])
(define cc.term?
  [atom Name] -> (string? Name)
  [integer N] -> (integer? N)
  [pid N] -> (and (integer? N) (>= N 0))
  [reference N] -> (and (integer? N) (>= N 0))
  [tuple Values] -> (cc.terms? Values)
  [nil] -> true
  [cons Head Tail] -> (and (cc.term? Head) (cc.term? Tail))
  _ -> false)
(define cc.terms?
  [] -> true
  [Value | More] -> (and (cc.term? Value) (cc.terms? More))
  _ -> false)
(define cc.lookup
  Name [[Name Value] | _] -> [found Value]
  Name [_ | More] -> (cc.lookup Name More)
  _ [] -> [unknown "unbound variable"])

(define cc.replace
  Id Process [[process Id _ _ _ _ _] | More] -> [Process | More]
  Id Process [Other | More] -> [Other | (cc.replace Id Process More)]
  _ _ [] -> [])
(define cc.find
  Id [[process Id Env Code Queue Mailbox Status] | _] ->
    [found [process Id Env Code Queue Mailbox Status]]
  Id [_ | More] -> (cc.find Id More)
  _ [] -> missing)
(define cc.enqueue
  [configuration Next Processes] Source Target Message ->
    (cc.enqueue-found (cc.find Target Processes) Next Processes Source Message))
(define cc.enqueue-found
  [found [process Id Env Code Queue Mailbox running]] Next Processes Source Message ->
    [configuration Next
      (cc.replace Id [process Id Env Code (append Queue [[signal Source Message]]) Mailbox running] Processes)]
  [found [process Id Env Code Queue Mailbox [await-exit]]] Next Processes Source Message ->
    [configuration Next
      (cc.replace Id [process Id Env Code (append Queue [[signal Source Message]]) Mailbox [await-exit]] Processes)]
  [found [process Id Env Code Queue Mailbox [await-persistent Name More Reply]]] Next Processes Source Message ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[signal Source Message]]) Mailbox
        [await-persistent Name More Reply]] Processes)]
  _ Next Processes _ _ -> [configuration Next Processes])

\\ Preserve skipped messages. Exact patterns compare only concrete values;
\\ an invalid pattern blocks exploration rather than guessing non-matching.
(define cc.pattern-ready
  [any] _ -> yes
  [reference] _ -> yes
  [tuple-pattern Patterns] Env -> (cc.patterns-ready Patterns Env)
  [equals Expression] Env -> (cc.pattern-value (cc.value Expression Env))
  _ _ -> [unknown "unsupported receive pattern"])
(define cc.patterns-ready
  [] _ -> yes
  [Pattern | More] Env ->
    (cc.pattern-ready-next (cc.pattern-ready Pattern Env) More Env)
  _ _ -> [unknown "malformed tuple receive pattern"])
(define cc.pattern-ready-next
  yes More Env -> (cc.patterns-ready More Env)
  [unknown Reason] _ _ -> [unknown Reason]
  _ _ _ -> no)
(define cc.pattern-value
  [found _] -> yes
  [unknown Reason] -> [unknown Reason])

(define cc.select
  [] _ _ -> none
  [Message | More] Pattern Env ->
    (cc.select-match (cc.match Pattern Message Env) Message More Pattern Env))
(define cc.match
  [any] _ _ -> yes
  [reference] [reference _] _ -> yes
  [reference] _ _ -> no
  [tuple-pattern Patterns] [tuple Values] Env -> (cc.match-tuple Patterns Values Env)
  [tuple-pattern _] _ _ -> no
  [equals Expression] Message Env -> (cc.match-value (cc.value Expression Env) Message)
  _ _ _ -> [unknown "unsupported receive pattern"])
(define cc.match-tuple
  [] [] _ -> yes
  [Pattern | MorePatterns] [Value | MoreValues] Env ->
    (cc.match-tuple-next (cc.match Pattern Value Env) MorePatterns MoreValues Env)
  _ _ _ -> no)
(define cc.match-tuple-next
  yes MorePatterns MoreValues Env -> (cc.match-tuple MorePatterns MoreValues Env)
  [unknown Reason] _ _ _ -> [unknown Reason]
  _ _ _ _ -> no)
(define cc.match-value
  [found Value] Message -> (if (= Value Message) yes no)
  [unknown Reason] _ -> [unknown Reason])
(define cc.select-match
  yes Message More _ _ -> [selected Message More]
  no Message More Pattern Env -> (cc.select-keep (cc.select More Pattern Env) Message)
  [unknown Reason] _ _ _ _ -> [unknown Reason])
(define cc.select-keep
  [selected Value Remaining] Message -> [selected Value [Message | Remaining]]
  none _ -> none
  [unknown Reason] _ -> [unknown Reason])

\\ Every running process may independently take its own step or handle the
\\ first pending signal. Both choices are emitted when both are enabled.
(define cc.steps
  [configuration Next Processes] ->
    (append (cc.steps-processes Processes Next Processes)
      (append (cc.timer-steps Processes Next Processes)
        (cc.persistent-steps Processes Next))))
(define cc.steps-processes
  [] _ _ -> []
  [Process | More] Next Processes ->
    (append (cc.process-steps Process Next Processes) (cc.steps-processes More Next Processes)))
(define cc.process-steps
  [process Id Env Code Queue Mailbox running] Next Processes ->
    (append (cc.own Id Env Code Queue Mailbox Next Processes)
            (cc.handle Id Env Code Queue Mailbox running Next Processes))
  [process Id Env Code Queue Mailbox [await-persistent Name More Reply]] Next Processes ->
    (cc.handle Id Env Code Queue Mailbox [await-persistent Name More Reply] Next Processes)
  [process Id Env Code Queue Mailbox [await-exit]] Next Processes ->
    (cc.handle Id Env Code Queue Mailbox [await-exit] Next Processes)
  [process Id Env _ _ _ [exiting Parent Reference Reason]] Next Processes ->
    (cc.monitor-down-step Id Env Parent Reference Reason Next Processes)
  _ _ _ -> [])
(define cc.timer-steps
  [] _ _ -> []
  [[process Owner Env _ _ _ _] | More] Next Processes ->
    (append (cc.timer-steps-owner Owner Env Next Processes)
      (cc.timer-steps More Next Processes))
  [_ | More] Next Processes -> (cc.timer-steps More Next Processes))
(define cc.timer-steps-owner
  Owner [[timer-state Reference Target Message active] | More] Next Processes ->
    (append (cc.timer-steps-owner Owner More Next Processes)
      [[transition [fire-timer Owner Reference]
        (cc.timer-fire Owner Reference Target Message Next Processes)]])
  Owner [_ | More] Next Processes -> (cc.timer-steps-owner Owner More Next Processes)
  _ [] _ _ -> [])
(define cc.timer-fire
  Owner Reference Target Message Next Processes ->
    (let Updated [configuration Next (cc.timer-set Owner Reference fired Processes)]
      (cc.enqueue Updated -1 Target Message)))
(define cc.timer-set
  Owner Reference Status [[process Owner Env Code Queue Mailbox ProcessStatus] | More] ->
    [[process Owner (cc.timer-set-env Reference Status Env) Code Queue Mailbox ProcessStatus] | More]
  Owner Reference Status [Process | More] ->
    [Process | (cc.timer-set Owner Reference Status More)]
  _ _ _ [] -> [])
(define cc.timer-set-env
  Reference Status [[timer-state Reference Target Message _] | More] ->
    [[timer-state Reference Target Message Status] | More]
  Reference Status [Binding | More] -> [Binding | (cc.timer-set-env Reference Status More)]
  _ _ [] -> [])
(define cc.timer-prune-processes
  Target [[process Id Env Code Queue Mailbox Status] | More] ->
    [[process Id (cc.timer-prune-env Target Env) Code Queue Mailbox Status]
      | (cc.timer-prune-processes Target More)]
  Target [Entry | More] -> [Entry | (cc.timer-prune-processes Target More)]
  _ [] -> [])
(define cc.timer-prune-env
  Target [[timer-state Reference Destination Message Status] | More] ->
    (if (= Target Destination)
      [[timer-state Reference Destination Message cancelled]
        | (cc.timer-prune-env Target More)]
      [[timer-state Reference Destination Message Status]
        | (cc.timer-prune-env Target More)])
  Target [Binding | More] -> [Binding | (cc.timer-prune-env Target More)]
  _ [] -> [])
(define cc.timer-state
  Reference [[timer-state Reference _ _ Status] | _] -> Status
  Reference [_ | More] -> (cc.timer-state Reference More)
  _ [] -> missing)
(define cc.timer-global-info
  Reference [[process Owner Env _ _ _ _] | More] ->
    (cc.timer-global-info-next (cc.timer-env-info Owner Reference Env)
      Reference More)
  _ [] -> missing)
(define cc.timer-global-info-next
  missing Reference More -> (cc.timer-global-info Reference More)
  Info _ _ -> Info)
(define cc.timer-env-info
  Owner Reference [[timer-state Reference _ _ Status] | _] -> [found [Owner Status]]
  Owner Reference [_ | More] -> (cc.timer-env-info Owner Reference More)
  _ _ [] -> missing)
(define cc.running?
  [found [process _ _ _ _ _ running]] -> yes
  _ -> no)
(define cc.handle
  _ _ _ [] _ _ _ _ -> []
  Id Env _ [[exit-signal Id Reason] | More] Mailbox [await-exit] Next Processes ->
    [[transition [exit-signal Id Reason] [configuration Next (cc.replace Id
      [process Id Env [] [] [] (cc.process-exit-status (cc.monitor-info Env)
        (cc.exit-reason Reason))] Processes)]]]
  Id Env Code [[exit-signal Source Reason] | More] Mailbox Status Next Processes ->
    (cc.handle-exit-signal Id Env Code More Mailbox Status Next Processes Source Reason)
  Id Env Code [[down Source Reference Message] | More] Mailbox Status Next Processes ->
    (cc.handle-down (cc.is-watching Reference Env) Id Env Code More Source Reference Message Mailbox Status Next Processes)
  Id Env Code [[signal Source Message] | More] Mailbox Status Next Processes ->
    [[transition [handle Id Source Message]
      [configuration Next (cc.replace Id
        [process Id Env Code More (append Mailbox [Message]) Status] Processes)]]])

(define cc.own
  Id Env [[self Name] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      [[transition [self Id] [configuration Next
        (cc.replace Id [process Id [[Name [pid Id]] | Env] More Queue Mailbox running] Processes)]]]
      [[unsupported "invalid self binder"]])
  Id Env [[spawn Name Child] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      [[transition [spawn Id Next] [configuration (+ Next 1)
        (append (cc.replace Id [process Id [[Name [pid Next]] | Env] More Queue Mailbox running] Processes)
                [[process Next (cc.capture-env Env) Child [] [] running]])]]]
      [[unsupported "invalid spawn binder"]])
  Id Env [[spawn-monitor Name Child] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      [[transition [spawn-monitor Id Next] [configuration (+ Next 1)
        (append (cc.replace Id
                  [process Id [[Name [tuple [[pid Next] [reference Next]]]] [watching [reference Next]] | Env]
                    More Queue Mailbox running] Processes)
                [[process Next [[monitor Id [reference Next]] | (cc.capture-env Env)] Child [] [] running]])]]]
      [[unsupported "invalid spawn-monitor binder"]])
  Id Env [[send Name Destination Message] | More] Queue Mailbox Next Processes ->
    (cc.send-values (cc.value Destination Env) (cc.value Message Env)
      Name Id Env More Queue Mailbox Next Processes)
  Id Env [[exit Target Reason] | _] Queue Mailbox Next Processes ->
    (cc.exit-values (cc.value Target Env) (cc.value Reason Env)
      Id Env Queue Mailbox Next Processes)
  Id Env [[exit-send Name Target Reason] | More] Queue Mailbox Next Processes ->
    (cc.exit-send-values (cc.value Target Env) (cc.value Reason Env)
      Name Id Env More Queue Mailbox Next Processes)
  Id Env [[send-after Name Target Message] | More] Queue Mailbox Next Processes ->
    (cc.send-after-values (cc.value Target Env) (cc.value Message Env)
      Name Id Env More Queue Mailbox Next Processes)
  Id Env [[cancel-timer Name Reference] | More] Queue Mailbox Next Processes ->
    (cc.cancel-timer-values (cc.value Reference Env)
      Name Id Env More Queue Mailbox Next Processes)
  Id Env [[persistent-get Name Key Default] | More] Queue Mailbox Next Processes ->
    (cc.persistent-get-values (cc.value Key Env) (cc.value Default Env)
      Name Id Env More Queue Mailbox Next Processes)
  Id Env [[persistent-put Name Key Value] | More] Queue Mailbox Next Processes ->
    (cc.persistent-update-values put Name (cc.value Key Env) (cc.value Value Env) [atom "ok"]
      Id Env More Queue Mailbox Next Processes)
  Id Env [[persistent-erase Name Key] | More] Queue Mailbox Next Processes ->
    (cc.persistent-update-values erase Name (cc.value Key Env) [found [absent]] [atom "true"]
      Id Env More Queue Mailbox Next Processes)
  Id Env [[receive Name Pattern] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      (cc.receive-ready (cc.pattern-ready Pattern Env) Mailbox Pattern Name Id Env More Queue Next Processes)
      [[unsupported "invalid receive binder"]])
  Id Env [[receive-zero Name Pattern TimeoutValue] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      (cc.receive-zero-ready (cc.select Mailbox Pattern Env) (cc.value TimeoutValue Env)
        Name Id Env More Queue Mailbox Next Processes)
      [[unsupported "invalid receive-zero binder"]])
  Id Env [[receive-timeout Name Pattern MatchCode TimeoutValue TimeoutCode] | _] Queue Mailbox Next Processes ->
    (if (string? Name)
      (cc.receive-timeout-ready (cc.select Mailbox Pattern Env)
        (cc.value TimeoutValue Env) Name Id Env MatchCode TimeoutCode Queue Mailbox Next Processes)
      [[unsupported "invalid receive-timeout binder"]])
  Id Env [[demonitor Name Reference Options] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      (cc.demonitor-values (cc.value Reference Env) (cc.value Options Env)
        Name Id Env More Queue Mailbox Next Processes)
      [[unsupported "invalid demonitor binder"]])
  Id Env [[builtin Name Operator Arguments] | More] Queue Mailbox Next Processes ->
    (if (string? Name)
      (cc.builtin-result (cc.builtin Operator (cc.values Arguments Env))
        Name Id Env More Queue Mailbox Next Processes)
      [[unsupported "invalid builtin binder"]])
  Id Env [[return Expression]] Queue Mailbox Next Processes ->
    (cc.return-value (cc.value Expression Env) Id Env Queue Mailbox Next Processes)
  _ _ _ _ _ _ _ -> [[unsupported "unsupported or malformed instruction"]])
(define cc.send-values
  [found [pid Target]] [found Message] Name Id Env More Queue Mailbox Next Processes ->
    (if (string? Name)
      (let Parent [process Id [[Name Message] | Env] More Queue Mailbox running]
           Updated [configuration Next (cc.replace Id Parent Processes)]
        [[transition [send Id Target Message] (cc.enqueue Updated Id Target Message)]])
      [[unsupported "invalid send binder"]])
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ _ _ -> [[unsupported "send destination is not a PID"]])
(define cc.exit-values
  [found [pid Id]] [found Reason] Id Env Queue Mailbox Next Processes ->
    [[transition [exit-self Id Reason]
      [configuration Next (cc.replace Id
        [process Id Env [] (append Queue [[exit-signal Id (cc.exit-reason Reason)]])
          Mailbox [await-exit]] Processes)]]]
  [found [pid _]] [found _] _ _ _ _ _ _ ->
    [[unsupported "only self-directed exit is modeled"]]
  [unknown Reason] _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ -> [[unsupported "exit target is not a PID"]])
(define cc.exit-reason
  [atom "kill"] -> [atom "killed"]
  Reason -> Reason)
(define cc.handle-exit-signal
  Id Env Code More Mailbox Status Next Processes Source [atom "normal"] ->
    [[transition [ignore-exit Id Source [atom "normal"]] [configuration Next
      (cc.replace Id [process Id Env Code More Mailbox Status] Processes)]]]
  Id Env _ _ _ _ Next Processes Source Reason ->
    [[transition [exit-signal Id Source Reason] [configuration Next
      (cc.replace Id [process Id Env [] [] []
        (cc.process-exit-status (cc.monitor-info Env) (cc.exit-reason Reason))]
        (cc.timer-prune-processes Id Processes))]]])
(define cc.enqueue-exit
  [configuration Next Processes] Source Target Reason ->
    (cc.enqueue-exit-found (cc.find Target Processes) Next Processes Source Reason))
(define cc.enqueue-exit-found
  [found [process Id Env Code Queue Mailbox running]] Next Processes Source Reason ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[exit-signal Source Reason]]) Mailbox running] Processes)]
  [found [process Id Env Code Queue Mailbox [await-exit]]] Next Processes Source Reason ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[exit-signal Source Reason]]) Mailbox [await-exit]] Processes)]
  [found [process Id Env Code Queue Mailbox [await-persistent Name More Reply]]] Next Processes Source Reason ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[exit-signal Source Reason]]) Mailbox
        [await-persistent Name More Reply]] Processes)]
  _ Next Processes _ _ -> [configuration Next Processes])
(define cc.exit-send-values
  [found [pid Id]] [found Reason] Name Id Env More Queue Mailbox Next Processes ->
    (cc.exit-values [found [pid Id]] [found Reason] Id Env Queue Mailbox Next Processes)
  [found [pid Target]] [found Reason] Name Id Env More Queue Mailbox Next Processes ->
    (if (string? Name)
      (let Parent [process Id [[Name [atom "true"]] | Env] More Queue Mailbox running]
           Updated [configuration Next (cc.replace Id Parent Processes)]
        [[transition [exit-send Id Target Reason]
          (cc.enqueue-exit Updated Id Target Reason)]])
      [[unsupported "invalid exit-send binder"]])
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ _ _ -> [[unsupported "exit-send target is not a PID"]])
(define cc.send-after-values
  [found [pid Target]] [found Message] Name Id Env More Queue Mailbox Next Processes ->
    (if (and (string? Name) (= (cc.running? (cc.find Target Processes)) yes))
      (let Reference [reference Next]
           Parent [process Id [[Name Reference] [timer-state Reference Target Message active] | Env]
             More Queue Mailbox running]
        [[transition [send-after Id Reference Target Message]
          [configuration (+ Next 1) (cc.replace Id Parent Processes)]]])
      [[unsupported "send_after destination is outside the live local PID fragment"]])
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ _ _ -> [[unsupported "send_after destination is not a PID"]])
(define cc.cancel-timer-values
  [found [reference Reference]] Name Id Env More Queue Mailbox Next Processes ->
    (cc.cancel-timer-owner (cc.timer-global-info [reference Reference] Processes)
      Reference Name Id Env More Queue Mailbox Next Processes)
  [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ _ -> [[unsupported "cancel_timer requires a reference"]])
(define cc.cancel-timer-owner
  [found [Owner active]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.cancel-timer-step active Owner Reference Name Id Env More Queue Mailbox Next Processes)
  [found [Owner Status]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.cancel-timer-step Status Owner Reference Name Id Env More Queue Mailbox Next Processes)
  missing Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.cancel-timer-step missing Id Reference Name Id Env More Queue Mailbox Next Processes))
(define cc.cancel-timer-step
  active Owner Reference Name Id Env More Queue Mailbox Next Processes ->
    (let Result [integer 0]
         UpdatedProcesses (cc.timer-set Owner [reference Reference] cancelled Processes)
         UpdatedEnv [[Name Result] | (cc.timer-set-env [reference Reference] cancelled Env)]
      [[transition [cancel-timer Id Reference [integer 0]]
        [configuration Next (cc.replace Id
          [process Id UpdatedEnv More Queue Mailbox running] UpdatedProcesses)]]])
  _ _ Reference Name Id Env More Queue Mailbox Next Processes ->
    (let Result [atom "false"]
         UpdatedEnv [[Name Result] | Env]
      [[transition [cancel-timer Id Reference [atom "false"]]
        [configuration Next (cc.replace Id
          [process Id UpdatedEnv More Queue Mailbox running] Processes)]]]))
\\ A monitor belongs to the process record, outside closure captures.
(define cc.capture-env
  [[monitor _ _] | More] -> (cc.capture-env More)
  [[watching _] | More] -> (cc.capture-env More)
  [[timer-state _ _ _ _] | More] -> (cc.capture-env More)
  [Binding | More] -> [Binding | (cc.capture-env More)]
  [] -> [])
(define cc.monitor-info
  [[monitor Parent Reference] | _] -> [found [Parent Reference]]
  [_ | More] -> (cc.monitor-info More)
  [] -> none)
(define cc.process-exit-status
  [found [Parent Reference]] Reason -> [exiting Parent Reference Reason]
  none Reason -> [exited Reason])
(define cc.return-process-status
  [found [Parent Reference]] _ -> [exiting Parent Reference [atom "normal"]]
  none Value -> [done Value])
(define cc.monitor-down-step
  Id Env Parent Reference Reason Next Processes ->
    (let Message [tuple [[atom "DOWN"] Reference [atom "process"] [pid Id] Reason]]
         Updated [configuration Next
           (cc.replace Id [process Id Env [] [] [] [exited Reason]] Processes)]
      [[transition [monitor-down Id Parent Reference Reason]
        (cc.enqueue-down Updated Id Parent Reference Message)]]))
(define cc.enqueue-down
  [configuration Next Processes] Source Target Reference Message ->
    (cc.enqueue-down-found (cc.find Target Processes) Next Processes Source Reference Message))
(define cc.enqueue-down-found
  [found [process Id Env Code Queue Mailbox running]] Next Processes Source Reference Message ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[down Source Reference Message]]) Mailbox running] Processes)]
  [found [process Id Env Code Queue Mailbox [await-exit]]] Next Processes Source Reference Message ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[down Source Reference Message]]) Mailbox [await-exit]] Processes)]
  [found [process Id Env Code Queue Mailbox [await-persistent Name More Reply]]] Next Processes Source Reference Message ->
    [configuration Next (cc.replace Id
      [process Id Env Code (append Queue [[down Source Reference Message]]) Mailbox
        [await-persistent Name More Reply]] Processes)]
  _ Next Processes _ _ _ -> [configuration Next Processes])
(define cc.is-watching
  Reference [[watching Reference] | _] -> yes
  Reference [_ | More] -> (cc.is-watching Reference More)
  _ [] -> no)
(define cc.remove-watching
  Reference [[watching Reference] | More] -> More
  Reference [Binding | More] -> [Binding | (cc.remove-watching Reference More)]
  _ [] -> [])
(define cc.handle-down
  yes Id Env Code More Source Reference Message Mailbox Status Next Processes ->
    [[transition [handle-down Id Source Message] [configuration Next
      (cc.replace Id [process Id (cc.remove-watching Reference Env) Code More
        (append Mailbox [Message]) Status] Processes)]]]
  no Id Env Code More Source Reference _ Mailbox Status Next Processes ->
    [[transition [drop-down Id Source Reference] [configuration Next
      (cc.replace Id [process Id Env Code More Mailbox Status] Processes)]]])
(define cc.receive-timeout-ready
  [selected Message Rest] _ Name Id Env MatchCode _ Queue Mailbox Next Processes ->
    [[transition [receive Id Message] [configuration Next
      (cc.replace Id [process Id [[Name Message] | Env] MatchCode Queue Rest running] Processes)]]]
  none [found Timeout] Name Id Env _ TimeoutCode Queue Mailbox Next Processes ->
    (cc.receive-timeout-or-clock-queue (cc.only-clock-signals? Queue)
      Timeout Name Id Env TimeoutCode Queue Mailbox Next Processes)
  [unknown Reason] _ _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]])
(define cc.only-clock-signals?
  [] -> yes
  [[signal -1 _] | More] -> (cc.only-clock-signals? More)
  _ -> no)
(define cc.receive-timeout-or-clock-queue
  yes Timeout Name Id Env TimeoutCode Queue Mailbox Next Processes ->
    [[transition [timeout Id] [configuration Next
      (cc.replace Id [process Id [[Name Timeout] | Env] TimeoutCode Queue Mailbox running] Processes)]]]
  _ _ _ _ _ _ _ _ _ _ -> [])
(define cc.demonitor-values
  [found [reference Reference]] [found Options] Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-options Options [reference Reference] Name Id Env More Queue Mailbox Next Processes)
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ _ _ _ _ _ _ _ -> [[unsupported "demonitor requires a reference"]])
(define cc.demonitor-options
  [nil] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-step Reference false false Name Id Env More Queue Mailbox Next Processes)
  [cons [atom "flush"] [nil]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-step Reference true false Name Id Env More Queue Mailbox Next Processes)
  [cons [atom "info"] [nil]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-step Reference false true Name Id Env More Queue Mailbox Next Processes)
  [cons [atom "flush"] [cons [atom "info"] [nil]]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-step Reference true true Name Id Env More Queue Mailbox Next Processes)
  [cons [atom "info"] [cons [atom "flush"] [nil]]] Reference Name Id Env More Queue Mailbox Next Processes ->
    (cc.demonitor-step Reference true true Name Id Env More Queue Mailbox Next Processes)
  _ _ _ _ _ _ _ _ _ _ -> [[unsupported "demonitor options are outside the probe fragment"]])
(define cc.demonitor-step
  Reference Flush Info Name Id Env More Queue Mailbox Next Processes ->
    (let Active (cc.is-watching Reference Env)
         Remaining (if (and Flush (= Active no)) (cc.flush-down Reference Mailbox) Mailbox)
         Result (if Info (if (= Active yes) [atom "true"] [atom "false"]) [atom "true"])
         UpdatedEnv [[Name Result] | (cc.remove-watching Reference Env)]
      [[transition [demonitor Id Reference Active Flush]
        [configuration Next
          (cc.replace Id [process Id UpdatedEnv More Queue Remaining running] Processes)]]]))
(define cc.flush-down
  _ [] -> []
  Reference [Message | More] ->
    (if (cc.is-down-message Reference Message)
      More
      [Message | (cc.flush-down Reference More)]))
(define cc.is-down-message
  Reference [tuple [_ Reference _ _ _]] -> true
  _ _ -> false)
(define cc.receive-ready
  yes Mailbox Pattern Name Id Env More Queue Next Processes ->
    (cc.receive-selected (cc.select Mailbox Pattern Env) Name Id Env More Queue Next Processes)
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]])
(define cc.receive-zero-ready
  [selected Message Rest] [found _] Name Id Env More Queue Mailbox Next Processes ->
    [[transition [receive Id Message] [configuration Next
      (cc.replace Id [process Id [[Name Message] | Env] More Queue Rest running] Processes)]]]
  none [found Timeout] Name Id Env More [] Mailbox Next Processes ->
    [[transition [timeout Id] [configuration Next
      (cc.replace Id [process Id [[Name Timeout] | Env] More [] Mailbox running] Processes)]]]
  none [found _] _ _ _ _ [[signal _ _] | _] _ _ _ -> []
  none [found _] _ _ _ _ [[exit-signal _ _] | _] _ _ _ -> []
  none [found _] _ _ _ _ [_ | _] _ _ _ ->
    [[unsupported "receive-zero queue contains an unsupported signal"]]
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]])
(define cc.receive-selected
  [selected Message Rest] Name Id Env More Queue Next Processes ->
    [[transition [receive Id Message] [configuration Next
      (cc.replace Id [process Id [[Name Message] | Env] More Queue Rest running] Processes)]]]
  none _ _ _ _ _ _ _ -> []
  [unknown Reason] _ _ _ _ _ _ _ -> [[unsupported Reason]])
\\ A deliberately narrow integer/equality fragment for the standalone probe.
\\ Restrict arithmetic to small operands; unsupported values are not errors.
(define cc.values
  [] _ -> [found []]
  [Expr | More] Env -> (cc.values-cons (cc.value Expr Env) (cc.values More Env))
  _ _ -> [unknown "malformed argument list"])
(define cc.values-cons
  [found Value] [found More] -> [found [Value | More]]
  [unknown Reason] _ -> [unknown Reason]
  _ [unknown Reason] -> [unknown Reason])
(define cc.builtin
  "sequence" [found [[integer Start] [integer End]]] ->
    (cc.bounded-sequence Start End)
  "add" [found [[integer A] [integer B]]] ->
    (if (and (and (>= A -1000000000) (<= A 1000000000))
             (and (>= B -1000000000) (<= B 1000000000)))
      [found [integer (+ A B)]] [unknown "integer outside probe bound"])
  "element" [found [[integer Index] [tuple Values]]] ->
    (cc.element-index Index Values)
  "element" [found _] -> [unknown "element operands are outside the probe fragment"]
  "equal" [found [A B]] -> [found [atom (if (= A B) "true" "false")]]
  _ [unknown Reason] -> [unknown Reason]
  _ _ -> [unknown "unsupported builtin arguments"])

\\ Persistent terms are global diagnostic state. An update is staged by the
\\ process instruction, then a separate scheduler transition publishes it and
\\ resumes that updater, following Lean State.stage/commit.
(define cc.persistent-table
  [[persistent Table _] | _] -> Table
  [_ | More] -> (cc.persistent-table More)
  [] -> [])
(define cc.persistent-stage
  [[persistent _ Stage] | _] -> Stage
  [_ | More] -> (cc.persistent-stage More)
  [] -> none)
(define cc.persistent-find
  Key [[Key Value] | _] -> [found Value]
  Key [_ | More] -> (cc.persistent-find Key More)
  _ [] -> missing)
(define cc.persistent-write
  Key Value [[Key _] | More] -> [[Key Value] | (cc.persistent-write Key Value More)]
  Key Value [Entry | More] -> [Entry | (cc.persistent-write Key Value More)]
  Key Value [] -> [[Key Value]])
(define cc.persistent-remove
  Key [[Key _] | More] -> (cc.persistent-remove Key More)
  Key [Entry | More] -> [Entry | (cc.persistent-remove Key More)]
  _ [] -> [])
(define cc.persistent-set
  Table Stage [[persistent _ _] | More] -> [[persistent Table Stage] | More]
  Table Stage [Entry | More] -> [Entry | (cc.persistent-set Table Stage More)]
  Table Stage [] -> [[persistent Table Stage]])
(define cc.persistent-steps
  Processes Next -> (cc.persistent-steps-search [] Processes Next))
(define cc.persistent-steps-search
  Prefix [[persistent Table [update Owner Key Value Name More Reply]] | Rest] Next ->
    [[transition [persistent-commit Owner Key]
      [configuration Next (cc.persistent-commit-all Owner Name More Reply
        (cc.persistent-write Key Value Table)
        (append (reverse Prefix) [[persistent Table [update Owner Key Value Name More Reply]] | Rest]))]]]
  Prefix [[persistent Table [erase Owner Key Name More Reply]] | Rest] Next ->
    [[transition [persistent-commit-erase Owner Key]
      [configuration Next (cc.persistent-commit-all Owner Name More Reply
        (cc.persistent-remove Key Table)
        (append (reverse Prefix) [[persistent Table [erase Owner Key Name More Reply]] | Rest]))]]]
  Prefix [Entry | More] Next -> (cc.persistent-steps-search [Entry | Prefix] More Next)
  _ [] _ -> [])
(define cc.persistent-commit-all
  Owner Name More Reply Table [[persistent _ _] | Rest] ->
    [[persistent Table none] | (cc.persistent-commit-all Owner Name More Reply Table Rest)]
  Owner Name More Reply Table [[process Owner Env _ Queue Mailbox [await-persistent _ _ _]] | Rest] ->
    [[process Owner [[Name Reply] | Env] More Queue Mailbox running]
      | (cc.persistent-commit-all Owner Name More Reply Table Rest)]
  Owner Name More Reply Table [Entry | Rest] ->
    [Entry | (cc.persistent-commit-all Owner Name More Reply Table Rest)]
  _ _ _ _ _ [] -> [])
(define cc.persistent-get-values
  [found Key] [found Default] Name Id Env More Queue Mailbox Next Processes ->
    (if (and (= (cc.persistent-safe? Key) yes) (= (cc.persistent-safe? Default) yes))
      (cc.persistent-get-step Key Default Name Id Env More Queue Mailbox Next Processes)
      [[unsupported "persistent-term key/default shape is outside the exact fragment"]])
  [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]])
(define cc.persistent-get-step
  Key Default Name Id Env More Queue Mailbox Next Processes ->
    (let Value (cc.persistent-find Key (cc.persistent-table Processes))
      Actual (if (= Value missing) Default (cc.persistent-get-found Value))
      [[transition [persistent-get Id Key]
        [configuration Next (cc.replace Id
          [process Id [[Name Actual] | Env] More Queue Mailbox running] Processes)]]]))
(define cc.persistent-get-found
  [found Value] -> Value
  _ -> [atom "undefined"])
(define cc.persistent-safe?
  [atom _] -> yes
  [integer _] -> yes
  [nil] -> yes
  [tuple Values] -> (cc.persistent-safe-list? Values)
  [cons Head Tail] ->
    (if (and (= (cc.persistent-safe? Head) yes)
             (= (cc.persistent-safe? Tail) yes)) yes no)
  _ -> no)
(define cc.persistent-safe-list?
  [] -> yes
  [Value | More] ->
    (if (= (cc.persistent-safe? Value) yes) (cc.persistent-safe-list? More) no)
  _ -> no)
(define cc.persistent-update-values
  Mode Name [found Key] [found Value] Reply Id Env More Queue Mailbox Next Processes ->
    (if (and (= (cc.persistent-safe? Key) yes)
             (or (= Mode erase) (= (cc.persistent-safe? Value) yes)))
      (cc.persistent-update-step Mode Name Key Value Reply Id Env More Queue Mailbox Next Processes)
      [[unsupported "persistent-term key/value shape is outside the exact fragment"]])
  _ _ [unknown Reason] _ _ _ _ _ _ _ _ _ -> [[unsupported Reason]]
  _ _ _ [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]])
(define cc.persistent-update-step
  put Name Key Value Reply Id Env More Queue Mailbox Next Processes ->
    (if (not (= (cc.persistent-stage Processes) none)) []
      (let Existing (cc.persistent-find Key (cc.persistent-table Processes))
        (if (= Existing [found Value])
          [[transition [persistent-put-same Id Key]
            [configuration Next (cc.replace Id
              [process Id [[Name Reply] | Env] More Queue Mailbox running] Processes)]]]
          [[transition [persistent-stage Id Key]
            [configuration Next (cc.persistent-stage-set Id Key Value Name More Reply Env Queue Mailbox Processes)]]])))
  erase Name Key Value Reply Id Env More Queue Mailbox Next Processes ->
    (if (not (= (cc.persistent-stage Processes) none)) []
      (let Existing (cc.persistent-find Key (cc.persistent-table Processes))
        (if (= Existing missing)
          [[transition [persistent-erase-missing Id Key]
            [configuration Next (cc.replace Id
              [process Id [[Name [atom "false"]] | Env] More Queue Mailbox running] Processes)]]]
          [[transition [persistent-stage-erase Id Key]
            [configuration Next (cc.persistent-erase-set Id Key Name More Reply Env Queue Mailbox Processes)]]])))
  _ _ _ _ _ _ _ _ _ _ _ _ -> [[unsupported "invalid persistent-term operation"]])
(define cc.persistent-stage-set
  Id Key Value Name More Reply Env Queue Mailbox Processes ->
    (cc.persistent-set (cc.persistent-table Processes)
      [update Id Key Value Name More Reply]
      (cc.replace Id [process Id Env [] Queue Mailbox [await-persistent Name More Reply]] Processes)))
(define cc.persistent-erase-set
  Id Key Name More Reply Env Queue Mailbox Processes ->
    (cc.persistent-set (cc.persistent-table Processes)
      [erase Id Key Name More Reply]
      (cc.replace Id [process Id Env [] Queue Mailbox [await-persistent Name More Reply]] Processes)))
(define cc.element-index
  1 [Value | _] -> [found Value]
  Index [_ | More] ->
    (if (> Index 1) (cc.element-index (- Index 1) More)
      [unknown "tuple index is outside the probe fragment"])
  _ [] -> [unknown "tuple index is outside the probe fragment"])
(define cc.builtin-result
  [found Value] Name Id Env More Queue Mailbox Next Processes ->
    [[transition [builtin Id] [configuration Next
      (cc.replace Id [process Id [[Name Value] | Env] More Queue Mailbox running] Processes)]]]
  [unknown Reason] _ _ _ _ _ _ _ _ -> [[unsupported Reason]])

(define cc.return-value
  [found Value] Id Env Queue Mailbox Next Processes ->
    [[transition [exit Id Value] [configuration Next
      (cc.replace Id [process Id Env [] Queue Mailbox
        (cc.return-process-status (cc.monitor-info Env) Value)]
        (cc.timer-prune-processes Id Processes))]]]
  [unknown Reason] _ _ _ _ _ _ -> [[unsupported Reason]])

(define cc.finished?
  [] -> true
  [[process _ _ _ _ _ [done _]] | More] -> (cc.finished? More)
  [[process _ _ _ _ _ [exited _]] | More] -> (cc.finished? More)
  [[persistent _ none] | More] -> (cc.finished? More)
  _ -> false)
\\ A cutoff is not a terminal or deadlock outcome. Every transition is
\\ explored, without sleep sets, forced steps, or partial-order reduction.
(define cc.explore
  State Fuel -> (cc.walk State Fuel []))
(define cc.walk
  [configuration _ Processes] _ Trace -> [[terminal Processes (reverse Trace)]]
    where (cc.finished? Processes)
  State Fuel Trace -> (cc.frontier (cc.steps State) State Fuel Trace))
(define cc.frontier
  [] State _ Trace -> [[deadlock State (reverse Trace)]]
  _ State Fuel Trace -> [[cutoff State (reverse Trace)]] where (<= Fuel 0)
  Steps _ Fuel Trace -> (cc.walk-steps Steps Fuel Trace))
(define cc.walk-steps
  [] _ _ -> []
  [[transition Event Next] | More] Fuel Trace ->
    (append (cc.walk Next (- Fuel 1) [Event | Trace]) (cc.walk-steps More Fuel Trace))
  [[unsupported Reason] | More] Fuel Trace ->
    [[blocked Reason (reverse Trace)] | (cc.walk-steps More Fuel Trace)])

\\ Summaries report incomplete frontiers separately; they are diagnostics,
\\ not universal or reachability proof verdicts.
(define cc.summarize
  Results -> (cc.summarize-loop Results 0 0 0 0 []))
(define cc.summarize-loop
  [] Done Dead Cut Block Values -> [summary Done Dead Cut Block Values]
  [[terminal [[process 0 _ _ _ _ [done Value]] | _] _] | More] Done Dead Cut Block Values ->
    (cc.summarize-loop More (+ Done 1) Dead Cut Block
      (if (element? Value Values) Values [Value | Values]))
  [[deadlock _ _] | More] Done Dead Cut Block Values ->
    (cc.summarize-loop More Done (+ Dead 1) Cut Block Values)
  [[cutoff _ _] | More] Done Dead Cut Block Values ->
    (cc.summarize-loop More Done Dead (+ Cut 1) Block Values)
  [[blocked _ _] | More] Done Dead Cut Block Values ->
    (cc.summarize-loop More Done Dead Cut (+ Block 1) Values)
  _ _ _ _ _ _ -> [invalid-summary])

\\ A diagnostic witness records the order in which the root consumes messages.
\\ Normalize runtime-specific PID/reference fields in DOWN to its reason.
(define cc.root-receive-witnesses
  Results -> (cc.root-receive-witnesses-loop Results []))
(define cc.root-receive-witnesses-loop
  [] Seen -> Seen
  [[terminal _ Trace] | More] Seen ->
    (let Sequence (cc.root-receive-sequence Trace)
      (cc.root-receive-witnesses-add (cc.root-receive-witnesses-loop More Seen) Sequence))
  [_ | More] Seen -> (cc.root-receive-witnesses-loop More Seen))
(define cc.root-receive-witnesses-add
  Seen Sequence -> (if (element? Sequence Seen) Seen [Sequence | Seen]))
(define cc.root-outcome-witnesses
  Results -> (cc.root-outcome-witnesses-loop Results []))
(define cc.root-outcome-witnesses-loop
  [] Seen -> Seen
  [[terminal [[process 0 _ _ _ _ [done Value]] | _] _] | More] Seen ->
    (cc.root-receive-witnesses-add (cc.root-outcome-witnesses-loop More Seen)
      (cc.canonical-outcome-witness Value))
  [_ | More] Seen -> (cc.root-outcome-witnesses-loop More Seen))
\\ Traverse in reverse so the returned order remains that of the last
\\ occurrence of each complete trace. Hashes select buckets only.
(define cc.scheduler-witnesses
  Results ->
    (let Size 4096
         Buckets (cc.empty-trace-buckets (vector (+ Size 1)) (+ Size 1))
      (cc.scheduler-witnesses-loop (reverse Results) Buckets Size [])))
(define cc.empty-trace-buckets
  Buckets 0 -> Buckets
  Buckets N -> (cc.empty-trace-buckets (vector-> Buckets N []) (- N 1)))
(define cc.scheduler-witnesses-loop
  [] _ _ Seen -> Seen
  [[terminal _ Trace] | More] Buckets Size Seen ->
    (let Canonical (cc.canonical-scheduler-trace Trace)
         Index (+ 1 (hash Canonical Size))
         Bucket (<-vector Buckets Index)
      (if (element? Canonical Bucket)
        (cc.scheduler-witnesses-loop More Buckets Size Seen)
        (cc.scheduler-witnesses-loop More
          (vector-> Buckets Index [Canonical | Bucket]) Size [Canonical | Seen])))
  [_ | More] Buckets Size Seen -> (cc.scheduler-witnesses-loop More Buckets Size Seen))
(define cc.persistent-commit-after-root-exit?
  Results -> (cc.persistent-commit-after-root-exit-loop Results))
(define cc.persistent-commit-after-root-exit-loop
  [] -> no
  [[terminal _ Trace] | More] ->
    (if (= (cc.trace-commit-after-root-exit Trace no) yes) yes
      (cc.persistent-commit-after-root-exit-loop More))
  [_ | More] -> (cc.persistent-commit-after-root-exit-loop More))
(define cc.trace-commit-after-root-exit
  [] _ -> no
  [[exit 0 _] | More] _ -> (cc.trace-commit-after-root-exit More yes)
  [[persistent-commit _ _] | _] yes -> yes
  [_ | More] SawExit -> (cc.trace-commit-after-root-exit More SawExit))
(define cc.persistent-serialization-invariant?
  Results -> (cc.persistent-serialization-results Results))
(define cc.persistent-serialization-results
  [] -> yes
  [[terminal _ Trace] | More] ->
    (if (= (cc.persistent-trace-serialized? Trace none) yes)
      (cc.persistent-serialization-results More) no)
  [_ | More] -> (cc.persistent-serialization-results More))
(define cc.persistent-trace-serialized?
  [] none -> yes
  [] _ -> no
  [[persistent-stage Owner Key] | More] none ->
    (cc.persistent-trace-serialized? More [pending Owner Key put])
  [[persistent-stage-erase Owner Key] | More] none ->
    (cc.persistent-trace-serialized? More [pending Owner Key erase])
  [[persistent-commit Owner Key] | More] [pending PendingOwner PendingKey put] ->
    (if (= Owner PendingOwner)
      (if (= Key PendingKey) (cc.persistent-trace-serialized? More none) no) no)
  [[persistent-commit-erase Owner Key] | More] [pending PendingOwner PendingKey erase] ->
    (if (= Owner PendingOwner)
      (if (= Key PendingKey) (cc.persistent-trace-serialized? More none) no) no)
  [[persistent-stage _ _] | _] _ -> no
  [[persistent-stage-erase _ _] | _] _ -> no
  [[persistent-commit _ _] | _] _ -> no
  [[persistent-commit-erase _ _] | _] _ -> no
  [_ | More] Pending -> (cc.persistent-trace-serialized? More Pending))
(define cc.canonical-scheduler-trace
  [] -> []
  [Event | More] -> [(cc.canonical-scheduler-event Event) | (cc.canonical-scheduler-trace More)])
(define cc.canonical-scheduler-event
  [monitor-down Id Parent _ Reason] -> [monitor-down Id Parent Reason]
  [handle-down Id Source Message] -> [handle Id Source (cc.canonical-receive-witness Message)]
  [handle Id Source Message] -> [handle Id Source (cc.canonical-receive-witness Message)]
  [receive Id Message] -> [receive Id (cc.canonical-receive-witness Message)]
  [exit Id Value] -> [exit Id (cc.canonical-outcome-witness Value)]
  Event -> Event)
(define cc.root-receive-sequence
  [] -> []
  [[receive 0 Message] | More] ->
    [(cc.canonical-receive-witness Message) | (cc.root-receive-sequence More)]
  [_ | More] -> (cc.root-receive-sequence More))
(define cc.canonical-receive-witness
  [tuple [[atom "DOWN"] [reference _] [atom "process"] [pid _] Reason]] ->
    [tuple [[atom "DOWN"] Reason]]
  Value -> Value)
(define cc.canonical-outcome-witness
  [tuple [[atom "DOWN"] [reference _] [atom "process"] [pid _] Reason]] ->
    [tuple [[atom "DOWN"] Reason]]
  [tuple [First Second [tuple [[atom "DOWN"] [reference _] [atom "process"] [pid _] Reason]]]] ->
    [tuple [First Second [tuple [[atom "DOWN"] Reason]]]]
  Value -> Value)
(define cc.diagnostic
  State Fuel -> (let Results (cc.explore State Fuel)
    [diagnostic (cc.summarize Results) (cc.root-receive-witnesses Results)
      (cc.root-outcome-witnesses Results) (cc.scheduler-witnesses Results)
      (cc.persistent-commit-after-root-exit? Results)
      (cc.persistent-serialization-invariant? Results)]))
