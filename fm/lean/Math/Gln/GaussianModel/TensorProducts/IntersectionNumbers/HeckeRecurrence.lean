import Gln.GaussianModel.TensorProducts.Zeros.Defs

noncomputable section
namespace GaussianTensorProducts.Number
open Polynomial Finset Real ComplexConjugate

variable {Λ : Type} [Fintype Λ] (q : ℕ) (l : Λ → ℂ)

def recurrence : ℂ[X] := ∏ a, (1 - C ((√q : ℝ) * l a) * X) * (1 - C (((√q)⁻¹ : ℝ) * l a) * X)

variable (Λ) in
def count : ℕ := 2 * Fintype.card Λ + 1

def coef (j : ℕ) : ℂ := (recurrence q l).coeff j

theorem natDegree_lt : (recurrence q l).natDegree < count Λ := by
  refine Nat.lt_succ_of_le ((natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 2 fun a _ => ?_).trans (by simp [mul_comm])))
  compute_degree

theorem sum_coef (z : ℂ) : ∑ j ∈ range (count Λ), coef q l j * z ^ j = ∏ a, (1 - (√q : ℝ) * l a * z) * (1 - ((√q)⁻¹ : ℝ) * l a * z) := by
  simp only [coef]
  rw [← eval_eq_sum_range' (natDegree_lt q l)]
  simp only [recurrence, eval_prod, eval_mul, eval_sub, eval_one, eval_C, eval_X]

variable {q l}

theorem norm_root (h : ∀ a, ‖l a‖ = 1) {z : ℂ} (e : ∑ j ∈ range (count Λ), coef q l j * z ^ j = 0) : ‖z‖ = √q ∨ ‖z‖ = (√q)⁻¹ := by
  obtain ⟨a, -, e⟩ := prod_eq_zero_iff.1 (sum_coef q l z ▸ e)
  have key {r : ℝ} (pos : 0 ≤ r) (e : 1 - r * l a * z = 0) : ‖z‖ = r⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [h, abs_of_nonneg pos] using (congrArg norm (sub_eq_zero.1 e)).symm)
  obtain e | e := mul_eq_zero.1 e
  · exact .inr (key (sqrt_nonneg _) e)
  · exact .inl (by simpa using key (by positivity) e)

@[simps] def datum (q : ℕ) (h : ∀ a, ‖l a‖ = 1) (χ : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (compact : HasCompactSupport χ) (ne : χ ≠ 0) : Zeros.Datum q where
  d := count Λ
  dense j := conj (coef q l j)
  sparse := coef q l
  dense_roots z e := by simpa using norm_root (q := q) h (z := conj z) (by simpa using congrArg conj e)
  sparse_roots _ := norm_root h
  χ := χ
  smooth := smooth
  compact := compact
  ne_zero := ne

theorem sum_coef_eq_zero (pos : 0 < q) {a} (ne : l a ≠ 0) {s : ℝ} (hs : s = 1 / 2 ∨ s = -1 / 2) :
    ∑ j ∈ range (count Λ), coef q l j * ((exp (s * log q) : ℝ) / l a) ^ j = 0 := by
  have z : (0 : ℝ) < q := by positivity
  have e : √(q : ℝ) = exp (log q / 2) := by rw [exp_half, exp_log z]
  have key {r r' : ℝ} (h : r + r' = 0) : 1 - (exp r : ℝ) * l a * ((exp r' : ℝ) / l a) = 0 := by
    rw [mul_assoc, mul_div_cancel₀ _ ne, ← Complex.ofReal_mul, ← exp_add, h]; simp
  rw [sum_coef]
  refine prod_eq_zero (mem_univ a) ?_
  obtain rfl | rfl := hs
  · rw [e, ← exp_neg]; exact mul_eq_zero_of_right _ (key (by ring))
  · rw [e]; exact mul_eq_zero_of_left (key (by ring)) _

end GaussianTensorProducts.Number
