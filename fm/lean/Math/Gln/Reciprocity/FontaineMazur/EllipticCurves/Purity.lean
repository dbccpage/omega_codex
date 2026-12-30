import Gln.Reciprocity.FontaineMazur.EllipticCurves.GoodReduction
import Gln.Reciprocity.FontaineMazur.EllipticCurves.InverseRoots

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {W : WeierstrassCurve K}
  {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {𝔭 : HeightOneSpectrum (𝓞 K)}

variable (W 𝔭) in
noncomputable def polynomial : ℚ[X] := (factor W 𝔭).reverse.map (Int.castRingHom ℚ)

theorem map_polynomial {L : Type} [Field L] (j : ℚ →+* L) : (polynomial W 𝔭).map j = (factor W 𝔭).reverse.map (Int.castRingHom L) := by
  rw [polynomial, Polynomial.map_map, Subsingleton.elim (j.comp _) (Int.castRingHom L)]

variable (W 𝔭) in
theorem isIntegral_polynomial (n : ℕ) : _root_.IsIntegral ℤ ((polynomial W 𝔭).coeff n) := by
  rw [polynomial, coeff_map]
  exact isIntegral_algebraMap

variable [W.IsElliptic]

variable (W ℓ) in
theorem exists_bad : ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ 𝔭, 𝔭 ∉ S ↔ IsGood W 𝔭 ∧ (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
  have away : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in Filter.cofinite, (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
    simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)}) (by simpa using NeZero.ne ℓ)
  exact ⟨(Filter.eventually_cofinite.1 ((eventually_isGood W).and away)).toFinset, by simp⟩

theorem IsGood.pure (good : IsGood W 𝔭) (e : ℚ →+* ℂ) :
    ∀ α ∈ ((polynomial W 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((1 : ℕ) : ℝ) / 2) := by
  rw [map_polynomial, Nat.cast_one, ← Real.sqrt_eq_rpow]
  exact good.norm_eigenvalue

theorem IsTateRep.polynomials (h : IsTateRep W ρ) (j : ℚ →+* PadicAlgCl ℓ) (good : IsGood W 𝔭 ∧ (ℓ : 𝓞 K) ∉ 𝔭.asIdeal)
    (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver 𝔭.asIdeal) :
    (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), cohomology ρ σ = 1) ∧
    ∀ σ : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      (cohomology ρ σ⁻¹).val.charpoly = (polynomial W 𝔭).map j := by
  obtain ⟨unramified, frobenius⟩ := h.of_isGood good.1 good.2 𝔓
  refine ⟨fun σ mem => Units.ext (by simp [cohomology_apply, unramified _ (inv_mem mem)]), fun σ hσ => ?_⟩
  rw [cohomology_apply, inv_inv, charpoly_transpose, charpoly_map, charpoly_fin_two, (frobenius σ hσ).1, (frobenius σ hσ).2, map_polynomial,
    good.1.reverse]
  simp

end FontaineMazurTheory.Elliptic
