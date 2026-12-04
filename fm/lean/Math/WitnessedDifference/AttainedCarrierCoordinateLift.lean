import WitnessedDifference.SharedCarrierGluing
import WitnessedDifference.ConditionalCoordinateLift

namespace WitnessedDifference.AttainedCarrierCoordinateLift

open RepairMassBridge SharedCarrierGluing ConditionalCoordinateLift
open FiniteHermitianization (Q)

def chartIndices (n : Nat) : List (Fin n) := List.ofFn id

def repairWeight {n : Nat} (charts : Fin n → SplitCycle) (i : Fin n) : Q :=
  Q.ofInt (charts i).minimum

/-- Read against the costs of any attaining potential on the declared carrier. -/
theorem attaining_potential_readout {n : Nat} (charts : Fin n → SplitCycle)
    (p : Vertex charts → Int)
    (attains : ∀ i, carrierCost charts i p = (charts i).minimum)
    (nonzero : sectorTotal (chartIndices n) (repairWeight charts) ≠ 0)
    (root : Fin n → Q) (phase : Fin n → Coordinate Q)
    (roots : ∀ i, root i * root i =
      repairWeight charts i / sectorTotal (chartIndices n) (repairWeight charts))
    (units : ∀ i, squaredMass (phase i) = 1) :
    let w := fun i => Q.ofInt (carrierCost charts i p)
    (chartIndices n).map (fun i => squaredMass (coordinate (root i) (phase i))) =
      (chartIndices n).map (fun i => w i / sectorTotal (chartIndices n) w) ∧
    sectorTotal (chartIndices n) (fun i => squaredMass (coordinate (root i) (phase i))) = 1 := by
  have costs : (fun i => Q.ofInt (carrierCost charts i p)) = repairWeight charts :=
    funext (fun i => congrArg Q.ofInt (attains i))
  have readout : (fun i => squaredMass (coordinate (root i) (phase i))) =
      fun i => repairWeight charts i / sectorTotal (chartIndices n) (repairWeight charts) :=
    funext (fun i => supplied_lift_has_weight _ _ _ (roots i) (units i))
  dsimp only
  rw [costs, readout]
  exact ⟨by simp only [attains, repairWeight], normalized_total _ _ nonzero⟩

/-- One rooted potential supplies all the repair costs used in the readout. -/
theorem joint_attainment_readout {n : Nat} (charts : Fin n → SplitCycle)
    (pairs : ∀ i j, JointAttainment (charts i) (charts j))
    (nonzero : sectorTotal (chartIndices n) (repairWeight charts) ≠ 0)
    (root : Fin n → Q) (phase : Fin n → Coordinate Q)
    (roots : ∀ i, root i * root i =
      repairWeight charts i / sectorTotal (chartIndices n) (repairWeight charts))
    (units : ∀ i, squaredMass (phase i) = 1) :
    ∃ p : Vertex charts → Int, p .root = 0 ∧
      (∀ i, carrierCost charts i p = (charts i).minimum) ∧
      let w := fun i => Q.ofInt (carrierCost charts i p)
      (chartIndices n).map (fun i => squaredMass (coordinate (root i) (phase i))) =
        (chartIndices n).map (fun i => w i / sectorTotal (chartIndices n) w) ∧
      sectorTotal (chartIndices n) (fun i => squaredMass (coordinate (root i) (phase i))) = 1 := by
  obtain ⟨p, rootZero, attained⟩ := (shared_carrier_joint_attainment charts).mpr pairs
  exact ⟨p, rootZero, attained, attaining_potential_readout charts p attained nonzero
    root phase roots units⟩

#print axioms attaining_potential_readout
#print axioms joint_attainment_readout

end WitnessedDifference.AttainedCarrierCoordinateLift
