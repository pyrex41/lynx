import LynxTest.ProofAudit
import Lynx.Shen.ConcurrentRefinement

namespace LynxTest.ShenConcurrentRefinement

open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.ConcurrentMachine
open Lynx.Concurrent

theorem selective_example : selectMessage (selector (fun value => value == .atom "b"))
    ([Value.atom "a", .atom "b", .atom "c"].map term) =
      some (term (.atom "b"), .atom "b", [term (.atom "a"), term (.atom "c")]) := by
  rw [selectMessage_term]
  rfl

example (next : Lynx.Result Lynx.Term) :
    Step (.running (state [] []) [([], Task.root (.send [] (term (.atom "m")) next))] none false)
      (.send [] [] (term (.atom "m")))
      (.running (state [.atom "m"] []) [([], Task.root next)] none false) := by
  simpa only [normalize_state, List.nil_append] using self_send_step [] [] (.atom "m") next

example (next : Option Value → Lynx.Result Lynx.Term) :
    Step (.running (state [] [.atom "a", .atom "b"])
      [([], Task.root (.receive .infinity (fun _ => selector (fun value => value == .atom "b")) next))] none false)
      (.receive [] (term (.atom "b")))
      (.running (state [] [.atom "a"]) [([], Task.root (next (some (.atom "b"))))] none false) := by
  apply receive_step (fun value => value == .atom "b") [] [.atom "a", .atom "b"] (.atom "b") [.atom "a"]
  rfl

end LynxTest.ShenConcurrentRefinement

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ConcurrentRefinement
  LynxTest.ProofAudit.checkModule `LynxTest.ShenConcurrentRefinement
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.initial_state
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.start_self_send
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.selectMessage_term
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_preserved
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_send_preserved
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.handle_preserved
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.receive_preserved
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.receive_wait_preserved
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_global
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_send_global
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.handle_global
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.receive_global
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_send_receive_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_send_receive_correspondence
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.receive_zero_own
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.receive_zero_step
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_request_and_handle
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_queued
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_queued_after
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_signal_request
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_task_flag
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_waiting_fatal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.self_exit_waiting_older_message
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.send_to_inactive
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.down_to_inactive
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.send_to_inactive_own
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.remote_exit_request_and_handle
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.remote_exit_delivery
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.remote_exit_fatal_task
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.remote_normal_exit_task
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.root_spawn_monitor
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.monitored_child_down_fifo
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.monitored_child_down_handle
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentRefinement.root_two_monitored_children
