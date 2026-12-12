import Aleph.«1.0.0.0.37.WorldLiftExhaustion»
import Aleph.«0.8.2.1.2.ReportedBoundaries»

namespace AgentFour.ArchivedReadouts
open ObstructionCore PrimitiveRepairBoundary PrimitiveRepairCertificate PrimitiveTerminalPacket

theorem unlisted_move :
    let reset := fun (_ : Unit) (_ : Nat) => 0
    ObserverWorld.Exhausted id reset [] 1 ∧ reset () 1 < 1 ∧
    ¬ ObserverWorld.Exhausted id reset [()] 1 := by
  refine ⟨by simp [ObserverWorld.Exhausted], by decide, ?_⟩
  intro h
  exact (by decide : ¬ (1 ≤ 0)) (h () (by simp))

theorem boundary_table :
    (∀ policy rule budget witness : Bool,
      reportedDecision ⟨rule,budget,policy,witness⟩ = .repaired ↔
      (policy ∧ rule ∧ budget ∧ witness)) ∧
    (∀ b w : Bool, reportedDecision ⟨false,b,true,w⟩ = .noRule) ∧
    reportedDecision ⟨true,true,true,false⟩ = .noRule := by decide

theorem reported_but_inadmissible :
    let C : ObstructionClassifier Unit := ⟨fun _ => 1, fun _ => 1⟩
    let packet := packetFor C () .repaired true
    packet.status = .openObstruction ∧ ReportedRepaired packet ∧
      ¬ HasRepairCertificate C (certificateEmptyRepairSystem Unit) () () := by
  exact ⟨rfl, ⟨rfl,rfl⟩, no_certificate_under_certificate_empty_system _ _ _⟩

end AgentFour.ArchivedReadouts
