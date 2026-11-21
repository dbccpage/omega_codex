import Computation.SourceCoding
import WitnessedDifference.RelabelNoether

namespace Reasoning.RegisterCorollaries
open OmegaCodex.Computation.SourceCoding

/-- Counts are positive, and at least one other letter contributes to the total. -/
theorem shannon_length_positive (ns : List Nat) (many : 2 ≤ ns.length)
    (positive : ∀ x ∈ ns, 0 < x) (m : Nat) (member : m ∈ ns) :
    1 ≤ shLen (lsum ns) m := by
  have hm := positive m member
  have proper : m < lsum ns := by
    cases ns with
    | nil => simp at member
    | cons x xs =>
      cases xs with
      | nil => simp at many
      | cons y ys =>
        have hx : 0 < x := positive x (by simp)
        have hy : 0 < y := positive y (by simp)
        rcases List.mem_cons.mp member with h|h
        · subst m; simp only [lsum]; omega
        · have bound := le_lsum_of_mem h
          change m < x + lsum (y :: ys)
          omega
  have bound := (shLen_spec (N := lsum ns) hm).1
  cases e : shLen (lsum ns) m with
  | zero => rw [e] at bound; simp at bound; omega
  | succ k => omega

open WitnessedDifference.RelabelNoether

theorem stationary_of_constant_charge {V : Type} {L : V → V → Int}
    {s t : V → V} (sym : Symmetry L s t) (p : Nat → V) (n : Nat)
    (constant : ∀ i, i ≤ n → charge L s t (p i) (p (i+1)) = charge L s t (p 0) (p 1)) :
    ∀ i, i < n → StationaryAt L s t (p i) (p (i+1)) (p (i+2)) := by
  intro i hi
  apply (stationary_iff_charge_kept sym _ _ _).mpr
  exact (constant i (by omega)).trans (constant (i+1) (by omega)).symm

end Reasoning.RegisterCorollaries
