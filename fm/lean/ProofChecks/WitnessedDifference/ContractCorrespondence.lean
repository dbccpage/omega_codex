import Aleph.«1.1.0.0.137.PrimitivePassage»
import WitnessedDifference.UnitCalibration
import FiniteToContinuum.EnclosureAlgebra

namespace WitnessedDifference.ContractCorrespondence

open PrimitivePassage

/-- The RPNF source replay statement generalized to any common initial state. -/
theorem equal_history_replay (s : PState) {a b : List PEvent} (h : a = b) :
    replayP a s = replayP b s := congrArg (fun events => replayP events s) h

/-- The two checkers take a list of nontrivial dependencies. Each list pair
is its determinant and its entire right side. Both classifiers are supplied. -/
theorem bcnf_implies_3nf {α : Type} (superkey : List α → Bool) (prime : α → Bool)
    (fds : List (List α × List α)) (h : fds.all (fun fd => superkey fd.1) = true) :
    fds.all (fun fd => superkey fd.1 || fd.2.all prime) = true := by
  apply List.all_eq_true.mpr
  intro fd hm
  simp [(List.all_eq_true.mp h) fd hm]

open FiniteToContinuum.EnclosureAlgebra

/-- The square readout E restricted to the real axis has the exact quadratic
trapezoid error at every grid size. The two in the curvature bound is sharp. -/
theorem axis_energy_quadrature (n : Nat) (hn : 0 < n) :
    let g := fun i : Nat => (UnitCalibration.E (i,0)).toNat
    3 * trapScaled g n = 2 * (n*n*n) + n ∧
      6 * trapScaled g n - n > 4 * (n*n*n) := by
  have e : (fun i : Nat => (UnitCalibration.E (i,0)).toNat) = sq := by
    funext i
    simp [UnitCalibration.E, sq]; rfl
  dsimp only
  rw [e]
  exact ⟨trapezoid_square_error n, understated_constant_misses n hn⟩

end WitnessedDifference.ContractCorrespondence
