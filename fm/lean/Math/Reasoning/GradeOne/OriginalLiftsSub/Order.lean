namespace Reasoning.GradeOne.OriginalLiftsSub

/-- A nonnegative rational tolerance cannot turn a strict increase into a decrease. -/
theorem no_decrease_of_increase (a b e : Rat) (he : 0 ≤ e) (hab : a < b) : ¬ b < a - e := by
  have num_nonneg := (Rat.le_iff 0 e).mp he
  change (0 : Int) * e.den ≤ e.num * 1 at num_nonneg
  simp only [Int.zero_mul, Int.mul_one] at num_nonneg
  have raw : (a.num * e.den - e.num * a.den) * b.den ≤ b.num * (↑(a.den * e.den) : Int) := calc
    _ ≤ (a.num * e.den) * b.den := Int.mul_le_mul_of_nonneg_right
      (Int.sub_le_self _ (Int.mul_nonneg num_nonneg (Int.natCast_nonneg _))) (Int.natCast_nonneg _)
    _ = (a.num * b.den) * e.den := Int.mul_right_comm ..
    _ ≤ (b.num * a.den) * e.den := Int.mul_le_mul_of_nonneg_right
      (Int.le_of_lt ((Rat.lt_iff a b).mp hab)) (Int.natCast_nonneg _)
    _ = _ := by rw [Int.natCast_mul, Int.mul_assoc]
  let r := Rat.normalize (a.num * e.den - e.num * a.den) (a.den * e.den)
    (Nat.mul_ne_zero a.den_nz e.den_nz)
  obtain ⟨g, gcd_ne_zero, num_eq, den_eq⟩ := Rat.normalize_num_den' (a.num * e.den - e.num * a.den)
    (a.den * e.den) (Nat.mul_ne_zero a.den_nz e.den_nz)
  apply Rat.not_lt.mpr
  rw [Rat.sub_def, Rat.le_iff]
  change r.num * b.den ≤ b.num * r.den
  apply (Int.mul_le_mul_right (Int.natCast_pos.mpr (Nat.pos_of_ne_zero gcd_ne_zero))).mp
  rw [Int.mul_right_comm r.num (b.den : Int), ← num_eq, Int.mul_assoc, ← Int.natCast_mul, ← den_eq]
  exact raw

end Reasoning.GradeOne.OriginalLiftsSub
