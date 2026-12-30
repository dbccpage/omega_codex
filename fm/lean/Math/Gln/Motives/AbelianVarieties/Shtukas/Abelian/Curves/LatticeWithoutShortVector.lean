import Mathlib
import Gln.Motives.AbelianVarieties.HermiteLatticeReduction

noncomputable section
namespace ShtukaTheory.Abelian.Curves
open Matrix Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem absorb (C : ℝ) (k : ℕ) : ∃ K : ℕ, ∀ m : ℝ, 2 ≤ m → C * m ^ k ≤ m ^ K := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  refine ⟨n + k, fun m hm => ?_⟩
  rw [pow_add]
  gcongr
  exact h.le.trans (by gcongr)

omit [DecidableEq ι] in
theorem norm_mulVec_le {M : Matrix ι ι ℝ} {c : ℝ} (h0 : 0 ≤ c) (h : ∀ i j, |M i j| ≤ c) (a : ι → ℝ) :
    ‖M *ᵥ a‖ ≤ Fintype.card ι * c * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le_of_le _ (n := fun _ => c * ‖a‖)
    fun j _ => ?_).trans (by simp [mul_assoc])
  rw [norm_mul]
  exact mul_le_mul (h i j) (norm_le_pi_norm a j) (norm_nonneg _) h0

theorem det_mul_norm_le {M : Matrix ι ι ℝ} {c : ℝ} (h1 : 1 ≤ c) (h : ∀ i j, |M i j| ≤ c) (a : ι → ℝ) :
    |M.det| * ‖a‖ ≤ Fintype.card ι * ((Fintype.card ι).factorial * c ^ Fintype.card ι) * ‖M *ᵥ a‖ := by
  refine le_trans ?_ (norm_mulVec_le (M := M.adjugate) (by positivity) (fun i j => ?_) _)
  · rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul]; rfl
  · rw [adjugate_apply, ← nsmul_eq_mul]
    refine det_le (abv := AbsoluteValue.abs) fun k l => ?_
    simp only [updateRow_apply, Pi.single_apply, AbsoluteValue.abs_apply]
    split_ifs <;> simp [h, h1, zero_le_one.trans h1]

theorem exists_short (Δ : ℝ) (hΔ : 0 < Δ) : ∃ K : ℕ, ∀ A : Matrix ι ι ℝ, |A.det| = Δ → ∀ m : ℝ, 2 ≤ m →
    (∀ t : ι → ℤ, t ≠ 0 → 1 ≤ m * ‖A *ᵥ fun i => t i‖) →
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ ∀ i j, |(A * U.map (Int.cast : ℤ → ℝ)) i j| ≤ m ^ K := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨C, hC, H⟩ := AbelianMotives.hermite_reduction n
  obtain ⟨K, hK⟩ := absorb (C ^ n * (C * Δ)) n
  refine ⟨K, fun A hA m hm short => ?_⟩
  obtain ⟨U, ν, hU, pos, prod, le⟩ := H (A.submatrix e.symm e.symm)
    (by rw [det_submatrix_equiv_self]; exact abs_pos.1 (hA ▸ hΔ))
  rw [det_submatrix_equiv_self, hA] at prod
  have hU' : IsUnit (U.submatrix e e).det := by rwa [det_submatrix_equiv_self]
  have le' (i j : ι) : |(A * (U.submatrix e e).map (Int.cast : ℤ → ℝ)) i j| ≤ C * ν (e j) := by
    refine le_trans (le_of_eq ?_) (le (e i) (e j))
    simp [mul_apply, ← e.sum_comp]
  have low (j : Fin n) : 1 ≤ m * C * ν j := by
    obtain ⟨j, rfl⟩ := e.surjective j
    refine (short (fun i => U.submatrix e e i j) fun h => hU'.ne_zero (det_eq_zero_of_column_eq_zero j (congrFun h))).trans ?_
    rw [mul_assoc]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (by have := pos (e j); positivity)).2 fun i => le' i j
  refine ⟨_, hU', fun i j => (le' i j).trans (le_trans ?_ (hK m hm))⟩
  calc C * ν (e j) ≤ m * C * ν (e j) := by have := pos (e j); gcongr; nlinarith
    _ ≤ ∏ j, m * C * ν j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (e j))]
      exact le_mul_of_one_le_right (zero_le_one.trans (low _))
        (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => low j)
    _ = (m * C) ^ n * ∏ j, ν j := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ (m * C) ^ n * (C * Δ) := by gcongr
    _ = _ := by ring

theorem exists_round (Δ : ℝ) (hΔ : 0 < Δ) : ∃ K : ℕ, ∀ A : Matrix ι ι ℝ, |A.det| = Δ → ∀ m : ℝ, 2 ≤ m →
    (∀ t : ι → ℤ, t ≠ 0 → 1 ≤ m * ‖A *ᵥ fun i => t i‖) → ∃ U : Matrix ι ι ℤ, IsUnit U ∧
    ∀ a, ‖a‖ ≤ m ^ K * ‖A *ᵥ U.map Int.cast *ᵥ a‖ ∧ ‖A *ᵥ U.map Int.cast *ᵥ a‖ ≤ m ^ K * ‖a‖ := by
  obtain ⟨K, H⟩ := exists_short (ι := ι) Δ hΔ
  obtain ⟨K₁, h₁⟩ := absorb (Fintype.card ι) K
  obtain ⟨K₂, h₂⟩ := absorb (Fintype.card ι * (Fintype.card ι).factorial / Δ) (K * Fintype.card ι)
  refine ⟨K₁ + K₂, fun A hA m hm short => ?_⟩
  obtain ⟨U, hU, le⟩ := H A hA m hm short
  have m1 : 1 ≤ m := by linarith
  refine ⟨U, (isUnit_iff_isUnit_det _).2 hU, fun a => ?_⟩
  rw [mulVec_mulVec]
  constructor
  · have := det_mul_norm_le (one_le_pow₀ m1) le a
    rw [det_mul, abs_mul, hA, ← Int.cast_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 hU, Int.cast_one, mul_one,
      ← le_div_iff₀' hΔ, mul_div_right_comm] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_trans (le_of_eq (by ring)) ((h₂ m hm).trans (pow_le_pow_right₀ m1 (by omega)))
  · exact (norm_mulVec_le (by positivity) le a).trans
      (mul_le_mul_of_nonneg_right ((h₁ m hm).trans (pow_le_pow_right₀ m1 (by omega))) (norm_nonneg _))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
theorem exists_compare (L : (ι → ℝ) ≃ₗ[ℝ] E) : ∃ C : ℝ, 1 ≤ C ∧ ∀ a, ‖a‖ ≤ C * ‖L a‖ ∧ ‖L a‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hC, h⟩ := L.toContinuousLinearEquiv.toContinuousLinearMap.bound
  obtain ⟨D, hD, k⟩ := L.toContinuousLinearEquiv.symm.toContinuousLinearMap.bound
  refine ⟨C + D + 1, by linarith, fun a => ⟨?_, (h a).trans (by gcongr; linarith)⟩⟩
  have := k (L.toContinuousLinearEquiv a)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [DecidableEq ι] in
theorem exists_shortest [Nonempty ι] (L : (ι → ℝ) ≃ₗ[ℝ] E) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ t : ι → ℤ, t ≠ 0 → ‖L fun i => a i‖ ≤ ‖L fun i => t i‖ := by
  obtain ⟨C, hC, h⟩ := exists_compare L
  refine Tendsto.exists_within_forall_le (s := {t : ι → ℤ | t ≠ 0}) (f := fun t => ‖L fun i => t i‖) ⟨1, one_ne_zero⟩ ?_
  rw [← cocompact_eq_cofinite]
  exact tendsto_atTop_mono (fun t => (div_le_iff₀' (by linarith)).2 (h fun i => t i).1)
    ((tendsto_norm_cocompact_atTop (E := ι → ℤ)).atTop_div_const (by linarith : 0 < C))

variable (ι E) in
theorem exists_reduced : ∃ K : ℕ, ∀ (L : (ι → ℝ) ≃ₗ[ℝ] E) (ψ : Matrix ι ι ℝ), ψ.det = 1 →
    (∀ a b, (inner ℂ (L a) (L b)).im = a ⬝ᵥ ψ *ᵥ b) → ∀ m : ℝ, 2 ≤ m →
    (∀ t : ι → ℤ, t ≠ 0 → 1 ≤ m * ‖L fun i => t i‖) → ∃ U : Matrix ι ι ℤ, IsUnit U ∧
    ∀ a, ‖a‖ ≤ m ^ K * ‖L (U.map Int.cast *ᵥ a)‖ ∧ ‖L (U.map Int.cast *ᵥ a)‖ ≤ m ^ K * ‖a‖ := by
  by_cases h : ∃ (L : (ι → ℝ) ≃ₗ[ℝ] E) (ψ : Matrix ι ι ℝ), ψ.det = 1 ∧ ∀ a b, (inner ℂ (L a) (L b)).im = a ⬝ᵥ ψ *ᵥ b
  swap
  · exact ⟨0, fun L ψ a b => (h ⟨L, ψ, a, b⟩).elim⟩
  obtain ⟨L₀, ψ₀, d₀, p₀⟩ := h
  obtain ⟨C, hC, cmp⟩ := exists_compare L₀
  obtain ⟨K, H⟩ := exists_round (ι := ι) 1 one_pos
  obtain ⟨K', hK⟩ := absorb (C ^ K * C) K
  refine ⟨K', fun L ψ d p m hm short => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix ι ι ℝ, ∀ a, L a = L₀ (A *ᵥ a) :=
    ⟨LinearMap.toMatrix' (L.trans L₀.symm).toLinearMap, fun a => by simp⟩
  have e : ψ = Aᵀ * ψ₀ * A := by
    have (a b : ι → ℝ) : a ⬝ᵥ ψ *ᵥ b = a ⬝ᵥ (Aᵀ * ψ₀ * A) *ᵥ b := by
      rw [← p, hA, hA, p₀, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
    ext i j
    simpa using this (Pi.single i 1) (Pi.single j 1)
  rw [e, det_mul, det_mul, d₀, mul_one, det_transpose] at d
  obtain ⟨U, hU, k⟩ := H A (by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]) (m * C) (by nlinarith)
    fun t ht => (short t ht).trans (by rw [hA, mul_assoc]; gcongr; exact (cmp _).2)
  refine ⟨U, hU, fun a => ?_⟩
  rw [hA]
  constructor
  · grw [(k a).1, (cmp (A *ᵥ _)).1, ← hK m hm]
    exact le_of_eq (by ring)
  · grw [(cmp (A *ᵥ _)).2, (k a).2, ← hK m hm]
    exact le_of_eq (by ring)

end ShtukaTheory.Abelian.Curves
