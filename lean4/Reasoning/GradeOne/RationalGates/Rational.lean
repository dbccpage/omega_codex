import WitnessedDifference.ConstructiveRationalHost

namespace Reasoning.GradeOne.RationalGates

open WitnessedDifference.FiniteHermitianization

/-- Embed the original reduced rational in the repository's quotient by cross multiplication. -/
def q (x : _root_.Rat) : Q :=
  Q.mk ⟨x.num, x.den, Int.natCast_pos.mpr x.den_pos⟩

@[simp] theorem q_nat (n : Nat) : q (OfNat.ofNat n) = Q.ofInt n := rfl

/-- The sign shortcuts in the original Boolean order decide the same cross product. -/
theorem lt_q (a b : _root_.Rat) : a < b ↔ q a < q b := by
  change a.blt b = true ↔ a.num * (b.den : Int) < b.num * (a.den : Int)
  have ad : 0 < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have bd : 0 < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  unfold _root_.Rat.blt
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact iff_of_true rfl (Int.lt_of_lt_of_le (Int.mul_neg_of_neg_of_pos h.1 bd)
      (Int.mul_nonneg h.2 (Int.le_of_lt ad)))
  · split
    · rename_i h
      rw [h, Int.zero_mul, decide_eq_true_eq]
      simpa only [Int.zero_mul] using (Int.mul_lt_mul_right (b := 0) (c := b.num) ad).symm
    · split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact iff_of_false (by decide) (Int.not_lt.mpr (Int.le_trans
          (Int.mul_nonpos_of_nonpos_of_nonneg h.2 (Int.le_of_lt ad))
          (Int.le_of_lt (Int.mul_pos h.1 bd))))
      · exact decide_eq_true_iff

theorem not_lt_q {a b : Q} : ¬a < b ↔ b ≤ a := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Int.not_lt

theorem le_q (a b : _root_.Rat) : a ≤ b ↔ q a ≤ q b := by
  rw [← _root_.Rat.not_lt, lt_q, not_lt_q]

theorem le_add_of_nonneg (x e : Q) (he : 0 ≤ e) : x ≤ x + e := by
  have h := Lean.Grind.OrderedAdd.add_le_add (Std.le_refl x) he
  simpa only [Q.add_zero] using h

theorem sub_eps_le (x e : Q) (he : 0 ≤ e) : x - e ≤ x := by
  apply (Lean.Grind.OrderedAdd.add_le_left_iff e).mpr
  have h : x - e + e = x := by rat_ring
  rw [h]
  exact le_add_of_nonneg x e he

end Reasoning.GradeOne.RationalGates
