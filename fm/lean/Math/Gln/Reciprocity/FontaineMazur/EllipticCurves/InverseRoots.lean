import Gln.Reciprocity.FontaineMazur.EllipticCurves.LocalFactors

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

noncomputable def eigenvalues : Multiset ℂ := ((factor W 𝔭).reverse.map (Int.castRingHom ℂ)).roots

variable {W 𝔭} in
theorem IsGood.reverse (h : IsGood W 𝔭) : (factor W 𝔭).reverse = X ^ 2 - C (traceAt W 𝔭) * X + C (Ideal.absNorm 𝔭.asIdeal : ℤ) := by
  have ne : (Ideal.absNorm 𝔭.asIdeal : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 𝔭.ne_bot)
  rw [h]
  generalize (Ideal.absNorm 𝔭.asIdeal : ℤ) = q at ne
  rw [Polynomial.reverse, show (1 - C (traceAt W 𝔭) * X + C q * X ^ 2 : ℤ[X]).natDegree = 2 by compute_degree!, reflect_add, reflect_sub,
    reflect_one, reflect_C_mul_X_pow, reflect_C_mul, ← pow_one X, reflect_monomial]
  simp

private theorem reverse_linear {a : ℤ} (ne : a ≠ 0) : (1 - C a * X : ℤ[X]).reverse = X - C a := by
  rw [Polynomial.reverse, show (1 - C a * X : ℤ[X]).natDegree = 1 by compute_degree!, reflect_sub, reflect_one, reflect_C_mul]
  simp

variable [W.IsElliptic]

variable {W 𝔭} in
theorem IsGood.exists_eigenvalue (h : IsGood W 𝔭) : ∃ α : ℂ, eigenvalues W 𝔭 = {α, starRingEnd ℂ α} ∧
    α + starRingEnd ℂ α = traceAt W 𝔭 ∧ Complex.normSq α = Ideal.absNorm 𝔭.asIdeal := by
  have le : (traceAt W 𝔭 : ℝ) ^ 2 ≤ 4 * Ideal.absNorm 𝔭.asIdeal := mod_cast traceAt_sq_le W 𝔭
  obtain ⟨α, sum, norm⟩ : ∃ α : ℂ, α + starRingEnd ℂ α = traceAt W 𝔭 ∧ Complex.normSq α = Ideal.absNorm 𝔭.asIdeal :=
    ⟨⟨traceAt W 𝔭 / 2, √(Ideal.absNorm 𝔭.asIdeal - traceAt W 𝔭 ^ 2 / 4)⟩, by simp [Complex.ext_iff], by
      rw [Complex.normSq_mk, Real.mul_self_sqrt (by linarith)]; ring⟩
  refine ⟨α, .trans (congrArg roots ?_) (roots_multiset_prod_X_sub_C _), sum, norm⟩
  have sum := congrArg C sum
  have product := congrArg C (Complex.mul_conj α)
  simp [h.reverse, norm] at sum product ⊢
  linear_combination X * sum - product

variable {W 𝔭} in
theorem IsGood.norm_eigenvalue (h : IsGood W 𝔭) : ∀ α ∈ eigenvalues W 𝔭, ‖α‖ = √(Ideal.absNorm 𝔭.asIdeal) := by
  obtain ⟨α, eq, -, norm⟩ := h.exists_eigenvalue
  simp [eq, Complex.norm_def, norm]

theorem eigenvalues_cases : IsGood W 𝔭 ∨ (∃ a : ℤ, |a| = 1 ∧ factor W 𝔭 = 1 - C a * X ∧ eigenvalues W 𝔭 = {(a : ℂ)}) ∨
    factor W 𝔭 = 1 ∧ eigenvalues W 𝔭 = 0 := by
  have linear (a : ℤ) (one : |a| = 1) (h : factor W 𝔭 = 1 - C a * X) : ∃ a : ℤ, |a| = 1 ∧ factor W 𝔭 = 1 - C a * X ∧ eigenvalues W 𝔭 = {(a : ℂ)} :=
    ⟨a, one, h, by rw [eigenvalues, h, reverse_linear (by grind), Polynomial.map_sub, map_X, map_C, roots_X_sub_C]; rfl⟩
  obtain h | h | h | h := factor_cases W 𝔭
  · exact .inl h
  · exact .inr (.inl (linear 1 rfl (by simp [h])))
  · exact .inr (.inl (linear (-1) rfl (by simp [h])))
  · exact .inr (.inr ⟨h, by simp [eigenvalues, h, Polynomial.reverse]⟩)

theorem map_factor : (factor W 𝔭).map (Int.castRingHom ℂ) = ((eigenvalues W 𝔭).map fun α => 1 - C α * X).prod := by
  obtain h | ⟨a, -, h⟩ | h := eigenvalues_cases W 𝔭
  · obtain ⟨α, eq, sum, norm⟩ := h.exists_eigenvalue
    have sum := congrArg C sum
    have product := congrArg C (Complex.mul_conj α)
    rw [h]
    simp [eq, norm] at sum product ⊢
    linear_combination X * sum - X ^ 2 * product
  all_goals simp [h]

theorem card_eigenvalues_le : (eigenvalues W 𝔭).card ≤ 2 := by
  obtain h | ⟨a, -, h⟩ | h := eigenvalues_cases W 𝔭
  · obtain ⟨α, eq, -⟩ := h.exists_eigenvalue
    simp [eq]
  all_goals simp [h]

theorem norm_eigenvalue_le : ∀ α ∈ eigenvalues W 𝔭, ‖α‖ ≤ √(Ideal.absNorm 𝔭.asIdeal) := by
  obtain h | ⟨a, one, h⟩ | h := eigenvalues_cases W 𝔭
  · exact fun α mem => (h.norm_eigenvalue α mem).le
  · simp [h, ← Int.cast_abs, one, Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff, 𝔭.ne_bot]
  · simp [h]

theorem conj_eigenvalues : (eigenvalues W 𝔭).map (starRingEnd ℂ) = eigenvalues W 𝔭 := by
  obtain h | ⟨a, -, h⟩ | h := eigenvalues_cases W 𝔭
  · obtain ⟨α, eq, -⟩ := h.exists_eigenvalue
    simpa [eq] using Multiset.pair_comm (starRingEnd ℂ α) α
  all_goals simp [h]

end FontaineMazurTheory.Elliptic
