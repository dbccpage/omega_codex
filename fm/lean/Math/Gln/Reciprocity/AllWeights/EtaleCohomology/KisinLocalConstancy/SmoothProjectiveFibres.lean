import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.SmoothProjectiveFamily

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of A)} {d : ℕ}

theorem exists_of_family [Algebra ℚ A] (hf : SP d f) (i : ℕ) {B B₀ : Type} [CommRing B] [CommRing B₀] {a : A →+* B} {b : A →+* B₀}
    (e : (family ℓ hf i).T a ≃ₗ[ℤ_[ℓ]] (family ℓ hf i).T b) : ∃ e' : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f a) i ≃ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f b) i,
      ∀ (γ : B →+* B) (γ₀ : B₀ →+* B₀), (family ℓ hf i).Matches e γ γ₀ → ∀ h : γ.comp a = a, ∃ h₀ : γ₀.comp b = b,
        ∀ t, e' (integralCohomologyPullback ℓ (along f γ h) i t) = integralCohomologyPullback ℓ (along f γ₀ h₀) i (e' t) :=
  ⟨e, fun _ _ h => h⟩

theorem exists_conj {X Y : Scheme.{0}} {i : ℕ} (c : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i ≃ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) :
    ∃ c' : (EtaleCohomologyTheory.W ℓ).H X i ≃ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H Y i, ∀ (u : X ⟶ X) (v : Y ⟶ Y), (∀ t, c (integralCohomologyPullback ℓ u i t) = integralCohomologyPullback ℓ v i (c t)) →
      (EtaleCohomologyTheory.W ℓ).pull v i = c'.conj ((EtaleCohomologyTheory.W ℓ).pull u i) :=
  ⟨c.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _, fun u v h => by
    rw [pull_eq, pull_eq]
    generalize integralCohomologyPullback ℓ u i = u', integralCohomologyPullback ℓ v i = v' at h
    exact baseChange_eq_conj (K := ℚ_[ℓ]) c h⟩

theorem trans_apply {R M M' N N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] {c : M ≃ₗ[R] M'} {e : M ≃ₗ[R] N} {c₀ : N ≃ₗ[R] N'}
    {u : M →ₗ[R] M} {u' : M' →ₗ[R] M'} {v : N →ₗ[R] N} {v' : N' →ₗ[R] N'} (hc : ∀ t, c (u t) = u' (c t))
    (he : ∀ t, e (u t) = v (e t)) (hc₀ : ∀ t, c₀ (v t) = v' (c₀ t)) (t : M') :
    (c.symm.trans (e.trans c₀)) (u' t) = v' ((c.symm.trans (e.trans c₀)) t) := by
  obtain ⟨s, rfl⟩ := c.surjective t
  rw [← hc]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [he, hc₀]

theorem exists_of_matches [Algebra ℚ A] {K Ω K₀ Ω₀ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field K₀] [Field Ω₀] [Algebra K₀ Ω₀]
    {a : A →+* K} {b : A →+* K₀} {f : X ⟶ Spec (.of K)} {f₁ : Y ⟶ Spec (.of A)} {g₁ : X ⟶ Y} (h₁ : SP d f₁)
    (square : IsPullback g₁ f f₁ (spectrumMap₂ a)) (i : ℕ)
    (e : (family ℓ h₁ i).T ((algebraMap K Ω).comp a) ≃ₗ[ℤ_[ℓ]] (family ℓ h₁ i).T ((algebraMap K₀ Ω₀).comp b)) :
    ∃ c : (EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap K Ω)) i ≃ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H (bc (pullback.snd f₁ (spectrumMap₂ b)) (algebraMap K₀ Ω₀)) i,
      ∀ (g : Gal(Ω/K)) (σ : Gal(Ω₀/K₀)), (family ℓ h₁ i).Matches e (g : Ω →+* Ω) (σ : Ω₀ →+* Ω₀) →
        (EtaleCohomologyTheory.W ℓ).pull (galMap (pullback.snd f₁ (spectrumMap₂ b)) (algebraMap K₀ Ω₀) (σ : Ω₀ →+* Ω₀)) i =
          c.conj ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i) := by
  obtain ⟨c, hc⟩ := exists_equiv (ℓ := ℓ) (Ω := Ω) square i
  obtain ⟨c₀, hc₀⟩ := exists_equiv (ℓ := ℓ) (Ω := Ω₀) (IsPullback.of_hasPullback f₁ (spectrumMap₂ b)) i
  obtain ⟨e', he'⟩ := exists_of_family h₁ i e
  obtain ⟨c', hc'⟩ := exists_conj (c.symm.trans (e'.trans c₀))
  refine ⟨c', fun g σ h => hc' _ _ ?_⟩
  have fix : (g : Ω →+* Ω).comp ((algebraMap K Ω).comp a) = (algebraMap K Ω).comp a := RingHom.ext fun z => g.commutes (a z)
  obtain ⟨fix₀, same⟩ := he' _ _ h fix
  exact trans_apply (hc g fix) same (hc₀ σ fix₀)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy
