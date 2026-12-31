import Gln.GaussianModel.TensorProducts.IntersectionNumbers.HeckeRecurrence

noncomputable section
namespace GaussianTensorProducts.Number
open Finset Real MeasureTheory ComplexConjugate

variable {A B ψ : ℝ → ℝ} {α β r x : ℝ} {p q : ℕ}

def Around (r α : ℝ) (A : ℝ → ℝ) : Prop := ∀ σ, A σ ≠ 0 → |σ - α| ≤ r

namespace Around

theorem mul (h : Around r α A) (f : ℝ → ℝ) : Around r α fun σ => f σ * A σ := fun σ n => h σ (right_ne_zero_of_mul n)

theorem shift (h : Around r 0 A) (α) : Around r α fun σ => A (σ - α) := fun _ n => by simpa using h _ n

theorem compact (h : Around r α A) : HasCompactSupport A := .intro (isCompact_closedBall α r) fun σ => not_imp_comm.1 (h σ)

end Around

def overlap (A B : ℝ → ℝ) (x : ℝ) : ℝ := ∫ σ, A σ * B (σ - x)

theorem overlap_eq_zero (a : Around r α A) (b : Around r β B) (h : 2 * r < |α - β - x|) : overlap A B x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun σ => by_contra fun n => h.not_ge ?_)
  have := abs_le.1 (a _ (left_ne_zero_of_mul n))
  have := abs_le.1 (b _ (right_ne_zero_of_mul n))
  rw [abs_le]; constructor <;> linarith

theorem overlap_neg (A B x) : overlap A B (-x) = overlap B A x := by
  rw [overlap, ← integral_sub_right_eq_self _ x]; simp [overlap, mul_comm]

def crossAt (T : ℕ → ℂ) (p : ℕ) (A B : ℝ → ℝ) : ℂ := ∑' j : ℕ, T j * (log p * exp (-(j * log p) / 2) * overlap A B (j * log p) : ℝ)

theorem crossAt_eq_zero {T} (a : Around r α A) (b : Around r β B) (h : ∀ j : ℕ, 2 * r < |α - β - j * log p|) : crossAt T p A B = 0 := by
  simp [crossAt, overlap_eq_zero a b (h _)]

theorem crossAt_eq {T} (a : Around r α A) (b : Around r β B) (short : 4 * r < log p) {j : ℕ} (h : |α - β - j * log p| ≤ 2 * r) :
    crossAt T p A B = T j * (log p * exp (-(j * log p) / 2) * overlap A B (j * log p) : ℝ) := by
  refine tsum_eq_single j fun k ne => ?_
  rw [overlap_eq_zero a b]; · simp
  have z := log_natCast_nonneg p
  rw [abs_le] at h
  obtain l | l := ne.lt_or_gt
  · have : (k + 1 : ℝ) ≤ j := mod_cast l
    exact lt_abs.2 (.inl (by nlinarith))
  · have : (j + 1 : ℝ) ≤ k := mod_cast l
    exact lt_abs.2 (.inr (by nlinarith))

def terms (s : Finset ℕ) (T : ℕ → ℕ → ℂ) (m : ℕ) : ℂ := if m.minFac ∈ s then T m.minFac (m.factorization m.minFac) * ArithmeticFunction.vonMangoldt m else 0

variable {s : Finset ℕ} {T : ℕ → ℕ → ℂ}

theorem terms_pow (h : p.Prime) {j} (ne : j ≠ 0) : terms s T (p ^ j) = if p ∈ s then T p j * (log p : ℝ) else 0 := by
  rw [terms, h.pow_minFac ne, h.factorization_pow, Finsupp.single_eq_same, ArithmeticFunction.vonMangoldt_apply_pow ne, ArithmeticFunction.vonMangoldt_apply_prime h]

theorem norm_terms_le {M : ℝ} (z : 0 ≤ M) (h : ∀ p ∈ s, ∀ j, ‖T p j‖ ≤ M) (m) : ‖terms s T m‖ ≤ M * ArithmeticFunction.vonMangoldt m := by
  have := ArithmeticFunction.vonMangoldt_nonneg (n := m)
  unfold terms; split_ifs with k
  · rw [norm_mul, Complex.norm_real, norm_of_nonneg this]; gcongr; exact h _ k _
  · rw [norm_zero]; positivity

theorem crossing_eq (b : ℕ → ℂ) (φ ψ : ℝ → ℝ) (α β) :
    Zeros.crossing b φ ψ α β = ∑' m : ℕ, b m * ((√m)⁻¹ * overlap (fun σ => φ (σ - α)) (fun σ => ψ (σ - β)) (log m) : ℝ) := rfl

theorem sum_crossAt (prime : ∀ p ∈ s, p.Prime) (a : Around r α A) (b : Around r β B) (far : 2 * r < α - β) :
    ∑ p ∈ s, crossAt (T p) p A B = ∑' m : ℕ, terms s T m * ((√m)⁻¹ * overlap A B (log m) : ℝ) := by
  classical
  have split (m) : terms s T m = ∑ p ∈ s, terms {p} T m := by simp [terms]
  simp only [split, sum_mul]
  rw [Summable.tsum_finsetSum]
  · refine sum_congr rfl fun p m => ?_
    have h := prime p m
    rw [← (Nat.pow_right_injective h.two_le).tsum_eq]
    · refine tsum_congr fun j => ?_
      obtain rfl | ne := eq_or_ne j 0
      · simp [overlap_eq_zero (x := 0) a b (by simpa using far.trans_le (le_abs_self _))]
      have z : (0 : ℝ) < p ^ j := pow_pos (mod_cast h.pos) j
      rw [terms_pow h ne, ite_eq_left (mem_singleton_self p), Nat.cast_pow, ← log_pow, neg_div, exp_neg, exp_half, exp_log z]
      simp only [Complex.ofReal_mul]; ring
    · intro m ne
      obtain ⟨e, k⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul ne)
      exact ⟨_, mem_singleton.1 e ▸ (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul k))).minFac_pow_factorization_eq⟩
  · refine fun p _ => summable_of_ne_finset_zero (s := range (⌊exp (α - β + 2 * r)⌋₊ + 1)) fun m no => ?_
    have l := log_lt_log (exp_pos _) (Nat.lt_of_floor_lt (a := exp (α - β + 2 * r)) (n := m) (by simpa using no))
    rw [overlap_eq_zero a b (lt_abs.2 (.inr (by rw [log_exp] at l; linarith)))]; simp

variable {Λ : Type} [Fintype Λ] {l : Λ → ℂ}

def polar (q : ℕ) (l : Λ → ℂ) (A B : ℝ → ℝ) : ℂ :=
  ∑' j : ℤ, (∑ a, l a ^ j) * overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) (j * log q)

theorem crossAt_eq_polar (a : Around r α A) (b : Around r β B) (short : 2 * r < log q) (le : β ≤ α) :
    crossAt (fun j => ∑ a, l a ^ j) q (fun σ => exp σ * A σ) B = (log q : ℝ) * polar q l A B := by
  rw [polar, ← Nat.cast_injective.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun j => ?_
    have : exp (-(j * log q) / 2) * overlap (fun σ => exp σ * A σ) B (j * log q) =
        overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * B σ) (j * log q) := by
      rw [overlap, ← integral_const_mul]
      congr with σ
      have : exp (-(j * log q) / 2) * exp σ = exp (σ / 2) * exp ((σ - j * log q) / 2) := by rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination A σ * B (σ - j * log q) * this
    rw [mul_assoc, this]; simp only [zpow_natCast, Int.cast_natCast, Complex.ofReal_mul]; ring
  · refine fun j ne => ⟨j.toNat, Int.toNat_of_nonneg (not_lt.1 fun neg => ne ?_)⟩
    have : (j + 1 : ℝ) ≤ 0 := mod_cast neg
    have z := log_natCast_nonneg q
    simp only [overlap_eq_zero (x := j * log q) (a.mul _) (b.mul _) (lt_abs.2 (.inl (by nlinarith))), Complex.ofReal_zero, mul_zero]

theorem conj_polar (h : ∀ a, ‖l a‖ = 1) : conj (polar q l A B) = polar q l B A := by
  rw [polar, Complex.conj_tsum, ← tsum_comp_neg]
  refine tsum_congr fun j => ?_
  simp [overlap_neg, ← Complex.inv_eq_conj (h _)]

theorem summable_overlap (a : Around r α A) (b : Around r β B) (one : 1 < q) (f : ℤ → ℂ) : Summable fun j : ℤ => f j * overlap A B (j * log q) := by
  have z : 0 < log q := log_pos (mod_cast one)
  obtain ⟨k, lt⟩ := exists_nat_gt ((|α - β| + 2 * r) / log q)
  refine summable_of_ne_finset_zero (s := Icc (-k) k) fun j no => ?_
  have : (k : ℝ) ≤ |(j : ℝ)| := mod_cast (not_le.1 (mt abs_le.1 (mem_Icc.not.1 no))).le
  rw [overlap_eq_zero a b]; · simp
  have e := abs_sub_abs_le_abs_sub (j * log q) (α - β)
  rw [abs_mul, abs_of_pos z, abs_sub_comm (j * log q)] at e
  rw [div_lt_iff₀ z] at lt; nlinarith

theorem sum_polar (one : 1 < q) (ne : ∀ a, l a ≠ 0) (a : Around r α A) (b : Around r 0 ψ) (ca : Continuous A) (cb : Continuous ψ) (c c' β : ℝ) :
    ∑ k ∈ range (count Λ), coef q l k * polar q l A (fun σ => (c + c' * exp (-σ)) * ψ (σ - (β + k * log q))) = 0 := by
  let F (s x) := overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (s * σ) * ψ (σ - β)) x
  let G (s a) := ∑' j : ℤ, l a ^ j * F s (j * log q)
  have int (s x) : Integrable fun σ => exp (σ / 2) * A σ * (exp (s * (σ - x)) * ψ (σ - x - β)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (a.mul _).compact.mul_right
  have one (s a₀) (k : ℕ) : HasSum (fun j : ℤ => l a₀ ^ j * (exp (s * log q) ^ k * F s ((j + k : ℤ) * log q) : ℝ)) (((exp (s * log q) : ℝ) / l a₀) ^ k * G s a₀) := by
    convert ((Equiv.addRight (k : ℤ)).hasSum_iff.2 (summable_overlap (a.mul fun σ => exp (σ / 2)) ((b.shift β).mul fun σ => exp (s * σ)) one (l a₀ ^ ·)).hasSum).mul_left
      (((exp (s * log q) : ℝ) / l a₀) ^ k) using 2 with j
    have := ne a₀
    simp only [Function.comp, Equiv.coe_addRight, zpow_add₀ this, zpow_natCast, div_pow, Complex.ofReal_mul, Complex.ofReal_pow, F]; field_simp
  have key (k : ℕ) : polar q l A (fun σ => (c + c' * exp (-σ)) * ψ (σ - (β + k * log q))) =
      ∑ a, (c * (((exp (1 / 2 * log q) : ℝ) / l a) ^ k * G (1 / 2) a) + c' * (((exp (-1 / 2 * log q) : ℝ) / l a) ^ k * G (-1 / 2) a)) := by
    rw [← (hasSum_sum fun a _ => ((one _ a k).mul_left _).add ((one _ a k).mul_left _)).tsum_eq]
    refine tsum_congr fun j => (sum_mul ..).trans (sum_congr rfl fun a _ => ?_)
    suffices overlap (fun σ => exp (σ / 2) * A σ) (fun σ => exp (σ / 2) * ((c + c' * exp (-σ)) * ψ (σ - (β + k * log q)))) (j * log q) =
        c * exp (1 / 2 * log q) ^ k * F (1 / 2) ((j + k : ℤ) * log q) + c' * exp (-1 / 2 * log q) ^ k * F (-1 / 2) ((j + k : ℤ) * log q) by
      rw [this]; simp only [Complex.ofReal_mul, Complex.ofReal_add]; ring
    simp only [F, overlap]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((int ..).const_mul _) ((int ..).const_mul _)]
    congr with σ
    have x : exp (1 / 2 * log q) ^ k * exp (1 / 2 * (σ - (j + k : ℤ) * log q)) = exp ((σ - j * log q) / 2) := by
      rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    have y : exp (-1 / 2 * log q) ^ k * exp (-1 / 2 * (σ - (j + k : ℤ) * log q)) = exp ((σ - j * log q) / 2) * exp (-(σ - j * log q)) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [show σ - (j + k : ℤ) * log q - β = σ - j * log q - (β + k * log q) by push_cast; ring]
    linear_combination -(exp (σ / 2) * A σ * ψ (σ - j * log q - (β + k * log q))) * (c * x + c' * y)
  simp only [key, mul_sum]
  refine sum_comm.trans (sum_eq_zero fun a _ => ?_)
  have z {s} (h) := congrArg (· * G s a) (sum_coef_eq_zero (q := q) (by omega) (ne a) (s := s) h)
  have x := z (s := 1 / 2) (by norm_num)
  have y := z (s := -1 / 2) (by norm_num)
  simp only [sum_mul, zero_mul, mul_assoc] at x y
  simp only [mul_add, sum_add_distrib, mul_left_comm (coef q l _) (c : ℂ), mul_left_comm (coef q l _) (c' : ℂ), ← mul_sum, x, y, mul_zero, add_zero]

end GaussianTensorProducts.Number
