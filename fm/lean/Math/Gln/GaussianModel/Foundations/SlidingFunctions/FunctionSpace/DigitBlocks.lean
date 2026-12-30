import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Carries

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Space
open GaussianFoundations.Flag GaussianFoundations.Motives Finset
variable {q A a d : ℕ} [NeZero q]

def number (A : ℕ) (k : ℕ → ZMod q) : ℝ := ∑ a ∈ range A, (k a).val / (q : ℝ) ^ (a + 1)

theorem number_sub_mem (k : ℕ → ZMod q) (l : a ≤ A) : number A k - number a k ∈ Set.Icc 0 (1 / (q : ℝ) ^ a - 1 / q ^ A) := by
  have := NeZero.pos q
  induction A, l using Nat.le_induction with
  | base => simp
  | succ A _ h =>
    have p : 0 ≤ (k A).val / (q : ℝ) ^ (A + 1) := by positivity
    have : (k A).val / (q : ℝ) ^ (A + 1) + 1 / q ^ (A + 1) ≤ 1 / q ^ A := by
      rw [pow_succ]; field_simp; exact_mod_cast (k A).val_lt
    rw [number, sum_range_succ, ← number]
    constructor <;> linarith [h.1, h.2]

theorem abs_number_sub_le (k : ℕ → ZMod q) (l : a ≤ A) : |number A k - number a k| ≤ 1 / q ^ a := by
  grw [abs_of_nonneg (number_sub_mem k l).1, (number_sub_mem k l).2]; simp

theorem lead_eq_of_blocks {x y : UnitAddCircle} (h : ∀ a < A, lead q (q ^ a • x) = lead q (q ^ a • y)) : lead (q ^ A) x = lead (q ^ A) y := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico y
  simp only [← AddCircle.coe_nsmul, Motives.Digit.lead_coe, nsmul_eq_mul, ZMod.intCast_eq_intCast_iff', Nat.cast_pow] at h ⊢
  congr 1
  induction A with
  | zero => simp [Int.floor_eq_zero_iff.2, hx, hy]
  | succ A ih =>
    have e (t : ℝ) : ⌊q * t⌋ = q * ⌊t⌋ + ⌊q * t⌋ % q := by
      rw [← Int.natCast_mul_floor_div_cancel (NeZero.ne q) t, Int.mul_ediv_add_emod]
    rw [pow_succ', mul_assoc, mul_assoc, e, h A (by simp), ih fun a l => h a (by omega), ← e]

def head (f : Fin d → ℝ) (A : ℕ) (w : UnitAddCircle) (k : ℕ → Fin d → ZMod q) : UnitAddCircle := w + ↑(∑ j, number A (k · j) * f j)

theorem exists_block_carry {f : Fin d → ℝ} {i} (h : ∑ j, |f j - if i = j then 1 else 0| ≤ 1 / q) (l : a < A) (w) (k : ℕ → Fin d → ZMod q) :
    ∃ e : ℤ, |e| ≤ 2 ∧ lead q (q ^ a • head f A w k) = lead q (q ^ a • head f a w k) + k a i + e := by
  have := NeZero.pos q
  rw [← lead_add_toAddCircle]
  refine exists_carry (K := 2) ?_
  let r := ∑ j, (number A (k · j) - number a (k · j)) * (f j - if i = j then 1 else 0) + (number A (k · i) - number (a + 1) (k · i))
  have b : |r| ≤ 1 / q ^ a * (1 / q) + 1 / q ^ (a + 1) := by
    grw [abs_add_le, abs_number_sub_le _ l, abs_sum_le_sum_abs, ← h, mul_sum]
    gcongr with j
    grw [abs_mul, abs_number_sub_le _ l.le]
  have e : q ^ a • head f A w k - (q ^ a • head f a w k + (k a i).toAddCircle) = ↑(q ^ a * r) := by
    induction w using QuotientAddGroup.induction_on with | H w
    simp only [head, ZMod.toAddCircle_apply, ← AddCircle.coe_add, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
    congr 1
    have : number (a + 1) (k · i) = number a (k · i) + _ := sum_range_succ ..
    simp [r, this, mul_sub, sub_mul, -ZMod.natCast_val]
    field_simp; ring
  grw [dist_eq_norm, e, QuotientAddGroup.norm_mk_le_norm, Real.norm_eq_abs, abs_mul, b, abs_of_nonneg (by positivity)]
  apply le_of_eq; field_simp; ring

end GaussianFoundations.SlidingFunctions.Space
