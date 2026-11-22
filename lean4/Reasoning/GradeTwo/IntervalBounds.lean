import WitnessedDifference.ConstructiveRationalHost

namespace Reasoning.GradeTwo.IntervalBounds

open Std WitnessedDifference.FiniteHermitianization WitnessedDifference.ConstructiveRationalHost

def inReport (lo hi x : Q) : Prop := lo ≤ x ∧ x ≤ hi

theorem membership_constant_between_endpoints (lo hi x y : Q) (order : x ≤ y)
    (left : lo < x ∨ y < lo) (right : hi < x ∨ y < hi) :
    inReport lo hi x ↔ inReport lo hi y := by
  unfold inReport
  rcases left with hl | hl
  · rcases right with hr | hr
    · exact ⟨fun h => False.elim ((Std.not_le.mpr hr) h.2),
        fun h => False.elim ((Std.not_le.mpr hr) (Std.le_trans order h.2))⟩
    · exact ⟨fun _ => ⟨Std.le_trans (Std.le_of_lt hl) order, Std.le_of_lt hr⟩,
        fun _ => ⟨Std.le_of_lt hl, Std.le_trans order (Std.le_of_lt hr)⟩⟩
  · exact ⟨fun h => False.elim ((Std.not_le.mpr hl) (Std.le_trans h.1 order)),
      fun h => False.elim ((Std.not_le.mpr hl) h.1)⟩

theorem nonempty_signature_alphabet_bound (states endpoints : Nat)
    (hn : 0 < states) (he : endpoints ≤ 2 * states) :
    endpoints + (endpoints - 1) ≤ 4 * states - 1 := by omega

theorem fixed_pair_separation (lo hi lo' hi' : Q) (h : lo ≤ hi) (h' : lo' ≤ hi') :
    (¬ ∃ x, inReport lo hi x ∧ inReport lo' hi' x) ↔ hi < lo' ∨ hi' < lo := by
  constructor
  · intro no
    rcases Std.le_total (a := lo) (b := lo') with le | le
    · left
      apply Std.not_le.mp
      intro cross
      exact no ⟨lo', ⟨le, cross⟩, ⟨(Std.le_refl _), h'⟩⟩
    · right
      apply Std.not_le.mp
      intro cross
      exact no ⟨lo, ⟨(Std.le_refl _), h⟩, ⟨le, cross⟩⟩
  · rintro (disj | disj) ⟨x, hx, hx'⟩
    · exact Std.not_le.mpr disj (Std.le_trans hx'.1 hx.2)
    · exact Std.not_le.mpr disj (Std.le_trans hx.1 hx'.2)

end Reasoning.GradeTwo.IntervalBounds
