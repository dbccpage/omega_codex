import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
import Gln.Motives.AbelianVarieties.Weights.Purity.TopWeight
import Gln.Motives.AbelianVarieties.Weights.NumberField.FrobeniusReciprocity

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Abelian.Reference.Ordinary
open Polynomial Filter Weights.Statement Weights.Field

variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup GalQ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eventually_isIntegral (hA : MostPrimesBoundEveryPrime ℓ 5) (o : IsOpen (H : Set GalQ)) (W : H →* Matrix ι ι ℚ_[ℓ]) (cont : Continuous W)
    (unr : ∀ᶠ p : ℕ in atTop, ∀ (v : AlgebraicPrime) (σ : H), v.p = p → v.IsInertia σ → W σ = 1) {C θ : ℕ}
    (small : DensityOne (fun p : Nat.Primes => p.val) fun p => ∀ (v : AlgebraicPrime) (σ : H), v.p = p.val → v.IsFrob σ →
      ∃ a : ℤ, (W σ).trace = a ∧ |(a : ℝ)| ≤ C * (p.val : ℝ) ^ θ) :
    ∀ᶠ p : ℕ in atTop, ∀ (v : AlgebraicPrime) (σ : H), v.p = p → v.IsFrob σ → IsIntegral ℤ (W σ) := by
  let ρ : Representation ℚ_[ℓ] H (ι → ℚ_[ℓ]) := (Matrix.toLinAlgEquiv' (R := ℚ_[ℓ]) (n := ι)).toMonoidHom.comp W
  have hρ (σ) : ρ σ = (W σ).toLin' := rfl
  have : H.subtype.range.FiniteIndex := by rw [H.range_subtype]; exact finiteIndex_of_isOpen o
  have := Fintype.ofFinite (GalQ ⧸ H.subtype.range)
  let I := induce H.subtype_injective ρ
  have gal : IsGaloisRep I := by
    refine ⟨isContinuous_induce _ ρ o.isOpenEmbedding_subtypeVal fun x l =>
      l.continuous_of_finiteDimensional.comp (cont.matrix_mulVec continuous_const), ?_⟩
    obtain ⟨S, hS⟩ := Galois.exists_unram o
    filter_upwards [unr, Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem] with p h out hp σ hσ
    refine induce_eq_one _ ρ fun g => ?_
    obtain ⟨v, rfl, i⟩ := (AlgebraicPrime.isInertia_iff hp).1 (isInertia_conj hσ g)
    exact ⟨⟨_, hS v out _ i⟩, rfl, by rw [hρ, h v _ rfl i, Matrix.toLin'_one]; rfl⟩
  have sm : MostlySmall I θ := by
    refine ⟨θ.cast_nonneg, Fintype.card (GalQ ⧸ H.subtype.range) * C,
      densityOne_mono tendsto_primeVal small (.of_forall fun p h σ hσ => ?_)⟩
    have (g : GalQ) : SmallTrace (byZero H.subtype ρ (g⁻¹ * σ * g)) (C * (p.val : ℝ) ^ θ) := by
      by_cases m : g⁻¹ * σ * g ∈ H.subtype.range
      · obtain ⟨τ, e⟩ := m
        obtain ⟨v, hv, F⟩ := (AlgebraicPrime.isFrobenius_iff p.2).1 (isFrobenius_conj hσ g⁻¹)
        rw [inv_inv, ← e] at F
        rw [← e, byZero_apply H.subtype_injective, SmallTrace, hρ, Matrix.trace_toLin'_eq]
        exact h v τ hv F
      · exact ⟨0, by simp [byZero_of_notMem ρ m], by rw [Int.cast_zero, abs_zero]; positivity⟩
    choose a ha le using this
    refine ⟨∑ c : GalQ ⧸ H.subtype.range, a c.out, by simp only [I, trace_induce, ha, Int.cast_sum], ?_⟩
    rw [Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => le _).trans (by simp [mul_assoc]))
  obtain ⟨j, π, comm, corner⟩ := exists_corner H.subtype_injective ρ
  filter_upwards [Weights.Purity.eventually_good gal 5]
  rintro _ good v σ rfl F
  obtain ⟨Q, hQ, -⟩ := hA _ I θ gal sm _ σ (good F.1) F.isFrobenius
  refine ⟨Q, monic_of_injective (f := Int.castRingHom ℚ_[ℓ]) Int.cast_injective (hQ ▸ LinearMap.charpoly_monic _), ?_⟩
  have e (R : ℚ_[ℓ][X]) (x) : (aeval (W σ) R).toLin' x = π (aeval (I σ) R (j x)) := by
    have (m : ℕ) : π ((I σ ^ m) (j x)) = (W σ ^ m).toLin' x := by
      rw [← map_pow, ← map_pow, ← hρ, ← byZero_apply H.subtype_injective ρ]
      exact corner _ x
    simp only [aeval_eq_sum_range, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, this]
  rw [← aeval_def, ← aeval_map_algebraMap ℚ_[ℓ], algebraMap_int_eq, ← hQ]
  exact Matrix.toLin'.injective (LinearMap.ext fun x => by rw [e, LinearMap.aeval_self_charpoly]; simp)

end ShtukaTheory.Abelian.Reference.Ordinary
