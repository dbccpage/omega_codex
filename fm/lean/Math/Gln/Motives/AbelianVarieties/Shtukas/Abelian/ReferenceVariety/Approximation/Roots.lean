import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Filter MvPolynomial Height NumberField Real Finset Module

variable {σ : Type}

section Field
variable {K : Type} [Field K] [NumberField K]

theorem logHeight_int {n : ℤ} {B : ℝ} (one : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : logHeight₁ (n : K) ≤ finrank ℚ K * log B := by
  rw [NumberField.logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero, add_zero, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
  · gcongr with v
    rw [InfinitePlace.map_intCast, ← posLog_eq_log (one.trans (le_abs_self B))]
    exact posLog_le_posLog (by linarith [norm_nonneg n]) (by simpa [Int.norm_eq_abs] using h)
  · intro v
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) v.1.map_one v.1.map_neg (FinitePlace.add_le v)

theorem logHeight_horner (a : K) (n : ℕ) (c : ℕ → K) : logHeight₁ (∑ i ∈ range (n + 1), c i * a ^ i) ≤
    n * logHeight₁ a + ∑ i ∈ range (n + 1), (logHeight₁ (c i) + totalWeight K * log 2) := by
  induction n generalizing c with
  | zero => simpa using (by positivity : 0 ≤ totalWeight K * log 2)
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ' _ (n + 1)]
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
    grw [logHeight₁_add_le, logHeight₁_mul_le, ih]
    push_cast
    linarith

theorem logHeight_root {R : Type} [CommRing R] {P : Polynomial R} (m : P.Monic) {f : R →+* K} {a : K} (h : P.eval₂ f a = 0) :
    logHeight₁ a ≤ ∑ i ∈ range P.natDegree, (logHeight₁ (f (P.coeff i)) + totalWeight K * log 2) := by
  rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, m.coeff_natDegree, map_one, one_mul] at h
  generalize P.natDegree = n at h ⊢
  obtain _ | n := n
  · simp at h
  have := logHeight_horner a n fun i => f (P.coeff i)
  rw [eq_neg_of_add_eq_zero_left h, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this
  linarith

end Field

theorem logHeight_aeval (f : MvPolynomial σ ℚ) : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (B : ℝ) (t : σ → ℤ),
    2 ≤ B → (∀ i, |(t i : ℝ)| ≤ B) → logHeight₁ (aeval (fun i => (t i : K)) f) ≤ C * (finrank ℚ K * log B) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have d : (1 : ℝ) ≤ a.den := mod_cast a.pos
    have n := abs_nonneg (a.num : ℝ)
    have one : 1 ≤ |(a.num : ℝ)| + a.den := by linarith
    have := log_nonneg one
    refine ⟨2 * log (|(a.num : ℝ)| + a.den) / log 2, fun K _ _ B t two _ => ?_⟩
    rw [aeval_C, eq_ratCast, Rat.cast_def, div_eq_mul_inv, ← Int.cast_natCast (R := K)]
    grw [logHeight₁_mul_le, logHeight₁_inv, logHeight_int one (by linarith), logHeight_int one (by simp), ← two]
    exact le_of_eq (by field_simp; ring)
  | add f g a b =>
    obtain ⟨C, a⟩ := a
    obtain ⟨C', b⟩ := b
    refine ⟨1 + C + C', fun K _ _ B t two h => ?_⟩
    grw [map_add, logHeight₁_add_le, a K B t two h, b K B t two h, totalWeight_eq_finrank, log_le_log two_pos two]
    linarith
  | mul_X f i a =>
    obtain ⟨C, a⟩ := a
    refine ⟨C + 1, fun K _ _ B t two h => ?_⟩
    grw [map_mul, aeval_X, logHeight₁_mul_le, a K B t two h, logHeight_int (by linarith) (h i)]
    linarith

variable {P : Polynomial (MvPolynomial σ ℚ)}

open IntermediateField in
theorem height_root (m : P.Monic) : ∃ C : ℝ, ∀ (B : ℝ) (t : σ → ℤ) (a : Qbar), 2 ≤ B → (∀ i, |(t i : ℝ)| ≤ B) →
    P.eval₂ (aeval fun i => (t i : Qbar)).toRingHom a = 0 → absLogHeight₁ a ≤ C * log B := by
  choose C hC using fun i => logHeight_aeval (P.coeff i)
  refine ⟨∑ i ∈ range P.natDegree, (C i + 1), fun B t a two h r => ?_⟩
  have key (K : Type) [Field K] [NumberField K] (j : K →+* Qbar) (x : K) (e : j x = a) :
      log (mulHeight₁ x ^ (finrank ℚ K : ℝ)⁻¹) ≤ (∑ i ∈ range P.natDegree, (C i + 1)) * log B := by
    have : P.eval₂ (aeval fun i => (t i : K)).toRingHom x = 0 := j.injective <| by
      rw [Polynomial.hom_eval₂, e, map_zero, ← r]
      congr 1
      ext <;> simp
    rw [log_rpow (mulHeight₁_pos _), inv_mul_le_iff₀ (mod_cast finrank_pos), sum_mul, mul_sum]
    refine (logHeight_root m this).trans (sum_le_sum fun i _ => ?_)
    have := hC i K B t two h
    grw [totalWeight_eq_finrank, log_le_log two_pos two]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linarith
  have i : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral _
  have := adjoin.finiteDimensional i
  have : NumberField ℚ⟮a⟯ := {}
  rw [absLogHeight₁, absMulHeight₁]
  split_ifs
  exact key ℚ⟮a⟯ (algebraMap _ _) _ rfl

theorem large_root (m : P.Monic) : ∀ᶠ v in large, ∀ (t : σ → ℤ) (a : Qbar),
    P.eval₂ (aeval fun i => (t i : Qbar)).toRingHom a = 0 → v.abs a ≤ 1 := by
  filter_upwards [large_prime, (eventually_all_finset (range P.natDegree)).2 fun i _ => large_aeval (P.coeff i)] with v p c t a h
  rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, m.coeff_natDegree, map_one, one_mul] at h
  by_contra! n
  refine (congrArg v.abs (eq_neg_of_add_eq_zero_left h)).not_lt ?_
  rw [v.abs.map_neg, v.abs.map_pow]
  refine sum_induction _ (v.abs · < _) (fun x y a b => (AlgebraicPrime.isNonarchimedean p x y).trans_lt (max_lt a b))
    (by rw [map_zero]; positivity) fun i hi => ?_
  rw [v.abs.map_mul, v.abs.map_pow]
  exact (mul_le_of_le_one_left (by positivity) (c i hi (fun i => t i) (fun i => t i) fun i => ⟨AlgebraicPrime.abs_intCast_le p _, by simp⟩).1).trans_lt
    (pow_lt_pow_right₀ n (mem_range.1 hi))

theorem logSum_eval (f : MvPolynomial σ ℤ) : ∃ C : ℝ, ∀ (B : ℝ) (t : σ → ℤ), 2 ≤ B → (∀ i, |(t i : ℝ)| ≤ B) →
    Galois.logSum (eval t f).natAbs.primeFactors ≤ C * log B := by
  obtain ⟨C, h⟩ := logHeight_aeval (f.map (algebraMap ℤ ℚ))
  refine ⟨C, fun B t two b => le_trans ?_ (by simpa only [finrank_self, Nat.cast_one, one_mul] using h ℚ B t two b)⟩
  rw [aeval_map_algebraMap, show aeval (fun i => (t i : ℚ)) f = (eval t f : ℤ) from aeval_algebraMap_apply ℚ t f]
  generalize eval t f = n
  obtain rfl | z := eq_or_ne n 0
  · simp [Galois.logSum]
  have pos (p) (m : p ∈ n.natAbs.primeFactors) : (0 : ℝ) < p := mod_cast Nat.pos_of_mem_primeFactors m
  rw [Rat.logHeight₁_eq_log_max, Galois.logSum, ← log_prod fun p m => (pos p m).ne']
  refine log_le_log (prod_pos pos) ?_
  rw [← Nat.cast_prod, Nat.cast_le, Rat.num_intCast]
  exact le_max_of_le_left (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _))

end ShtukaTheory.Abelian.Reference.Approx
