import Gln.Reciprocity.FontaineMazur.EllipticCurves.Purity
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean
import Gln.Reciprocity.FontaineMazur.SatoTate.StatementRankTwo

open NumberField IsDedekindDomain Filter Topology

namespace FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] [NumberField K] {S T : Set (HeightOneSpectrum (𝓞 K))} {c : ℝ}

theorem hasDensity_iff : HasDensity S c ↔ SatoTate.HasNaturalMean (S.indicator 1) c := by
  classical
  rw [HasDensity, SatoTate.HasNaturalMean, ← tendsto_ofReal_iff]
  refine tendsto_congr fun X => ?_
  have finite := SatoTate.finite_primesUpTo K X
  have : {𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal ≤ X} = finite.toFinset.filter (· ∈ S) := by ext; simp [SatoTate.primesUpTo, and_comm]
  rw [finsum_mem_eq_finite_toFinset_sum _ finite, this, Set.ncard_coe_finset]
  simp [Set.indicator_apply, SatoTate.primesUpTo]

theorem HasDensity.congr (h : HasDensity S c) (same : ∀ᶠ 𝔭 in cofinite, 𝔭 ∈ S ↔ 𝔭 ∈ T) : HasDensity T c :=
  hasDensity_iff.2 ((hasDensity_iff.1 h).congr (same.mono fun _ iff => Set.indicator_eq_indicator iff rfl))

variable {W : WeierstrassCurve (𝓞 K)} (ne : W.Δ ≠ 0)
include ne

omit [NumberField K] in
theorem isElliptic_of_ne_zero : (W.baseChange K).IsElliptic := ⟨by simpa [WeierstrassCurve.baseChange] using ne⟩

theorem eventually_deviation_eq : ∀ᶠ 𝔭 in cofinite, IsGood (W.baseChange K) 𝔭 ∧
    deviation W 𝔭 = traceAt (W.baseChange K) 𝔭 / √(Ideal.absNorm 𝔭.asIdeal) := by
  filter_upwards [(Ideal.finite_factors (I := .span {W.Δ}) (by simpa using ne)).eventually_cofinite_notMem] with 𝔭 h
  refine (isGood_of_notMem (by simpa using h)).imp_right fun eq => ?_
  rw [eq, deviation]; push_cast; rfl

theorem HasDensity.deviation {I : Set ℝ} (h : HasDensity {𝔭 | traceAt (W.baseChange K) 𝔭 / √(Ideal.absNorm 𝔭.asIdeal) ∈ I} c) :
    HasDensity {𝔭 | deviation W 𝔭 ∈ I} c :=
  h.congr ((eventually_deviation_eq ne).mono fun _ eq => by simp [eq.2])

theorem IsTateRep.hasNormalisedTraces {ℓ : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}
    (h : IsTateRep (W.baseChange K) ρ) : SatoTate.HasNormalisedTraces 1 (cohomology ρ) (deviation W) := by
  have := isElliptic_of_ne_zero ne
  obtain ⟨S, hS⟩ := exists_bad ℓ (W.baseChange K)
  have finite := eventually_cofinite.1 (S.eventually_cofinite_notMem.and (eventually_deviation_eq ne))
  have good {𝔭} (out : 𝔭 ∉ finite.toFinset) := not_not.1 (mt finite.mem_toFinset.2 out)
  refine ⟨ℚ, inferInstance, inferInstance, Rat.castHom _, Rat.castHom _, finite.toFinset, polynomial (W.baseChange K), h.continuous_cohomology,
    fun 𝔭 out => h.polynomials _ ((hS 𝔭).1 (good out).1), fun 𝔭 _ => isIntegral_polynomial _ 𝔭, fun _ out => (good out).2.1.pure, fun 𝔭 out => ?_⟩
  rw [map_polynomial, (good out).2.1.reverse, (good out).2.2, pow_one, div_mul_cancel₀ _ (by simpa [Ideal.absNorm_eq_zero_iff] using 𝔭.ne_bot)]
  simp

end FontaineMazurTheory.Elliptic
