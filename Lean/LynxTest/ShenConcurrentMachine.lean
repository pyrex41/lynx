import LynxTest.ProofAudit
import Lynx.Shen.ConcurrentMachine

namespace LynxTest.ShenConcurrentMachine

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference

private def initial : Config := ⟨1, [⟨0, [], [.self "me", .send "sent" (.variable "me")
  (.literal (.atom "hello")), .receive "received" .any, .returnValue (.variable "received")], [], [], .running⟩]⟩

example : (choices initial).length = 1 := by decide
example : ¬ finished initial := by decide
example : Branch.step (.self 0) (update initial
    ⟨0, [("me", .pid 0)], [.send "sent" (.variable "me") (.literal (.atom "hello")),
      .receive "received" .any, .returnValue (.variable "received")], [], [], .running⟩) ∈ choices initial := by decide
example : select (fun v => v == .atom "b") [.atom "a", .atom "b", .atom "c"] =
    some (.atom "b", [.atom "a", .atom "c"]) := by decide
example (config : Config) (branch : Branch Config Event String) :
    branch ∈ choices config ↔ Enabled config branch := choices_iff_enabled config branch

end LynxTest.ShenConcurrentMachine

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ConcurrentMachine
  LynxTest.ProofAudit.checkModule `LynxTest.ShenConcurrentMachine
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentMachine.select_length
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentMachine.handle_fifo
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentMachine.choices_iff_enabled
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentMachine.concrete_explore_iff
    #[``propext, ``Classical.choice, ``Quot.sound]
