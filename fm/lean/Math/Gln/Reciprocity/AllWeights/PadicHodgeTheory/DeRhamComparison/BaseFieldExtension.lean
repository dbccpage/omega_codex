import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Correspondence
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number

open ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy

variable {ℓ : ℕ} [Fact ℓ.Prime] {k F Ω Ω' : Type} [Field k] [Field F] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra F Ω']
  {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ}

theorem along_square {a : k →+* Ω} {a' : k →+* Ω'} {s : Ω →+* Ω'} (h : s.comp a = a') {σ : Ω →+* Ω} (hσ : σ.comp a = a)
    {g : Ω' →+* Ω'} (hg : g.comp a' = a') (comm : s.comp σ = g.comp s) :
    along f s h ≫ along f σ hσ = along f g hg ≫ along f s h := by
  have h₁ : (s.comp σ).comp a = a' := by rw [RingHom.comp_assoc, hσ, h]
  have h₂ : (g.comp s).comp a = a' := comm ▸ h₁
  rw [← along_comp hσ h h₁, ← along_comp h hg h₂]
  revert h₁
  rw [comm]
  exact fun _ => rfl

theorem trans_apply₂ {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] {e : M →ₗ[R] N} (bij : Function.Bijective e) {c : N ≃ₗ[R] P} {u : M →ₗ[R] M} {v : N →ₗ[R] N} {w : P →ₗ[R] P}
    (he : e ∘ₗ u = v ∘ₗ e) (hc : ∀ t, c (v t) = w (c t)) (t : M) :
    ((LinearEquiv.ofBijective e bij).trans c) (u t) = w (((LinearEquiv.ofBijective e bij).trans c) t) :=
  (congrArg c (LinearMap.congr_fun he t)).trans (hc _)

variable [CharZero k] [IsAlgClosed Ω] [IsAlgClosed Ω']

theorem corresponds (hf : SP d f) (i : ℕ) {a : k →+* F} {s : Ω →+* Ω'} (h : s.comp (algebraMap k Ω) = (algebraMap F Ω').comp a) :
    Corresponds ℓ f (pullback.snd f (spectrumMap₂ a)) i fun (σ : Gal(Ω/k)) (g : Gal(Ω'/F)) => ∀ x, s (σ x) = g (s x) := by
  obtain ⟨c, hc⟩ := exists_equiv (ℓ := ℓ) (Ω := Ω') (IsPullback.of_hasPullback f (spectrumMap₂ a)) i
  have bij := bijective_closed (ℓ := ℓ) hf s h i
  obtain ⟨c', hc'⟩ := exists_conj ((LinearEquiv.ofBijective _ bij).trans c)
  refine ⟨c', fun σ g comm => hc' _ _ ?_⟩
  have fix : (g : Ω' →+* Ω').comp ((algebraMap F Ω').comp a) = (algebraMap F Ω').comp a := RingHom.ext fun z => g.commutes (a z)
  refine trans_apply₂ bij ?_ (hc g fix)
  rw [← integralCohomologyPullback_comp, ← integralCohomologyPullback_comp, galMap_eq_along (comp_algebraMap σ),
    along_square h (comp_algebraMap σ) fix (RingHom.ext comm)]

theorem exists_baseChange [CharZero Ω'] (hf : IsVariety d f) {i r : ℕ} {ρ : Gal(Ω/k) →* GL (Fin r) (PadicAlgCl ℓ)}
    (hρ : IsCohomology f i ρ) (a : k →+* F) (s : Ω →+* Ω') (h : ∀ x, s (algebraMap k Ω x) = algebraMap F Ω' (a x)) :
    ∃ (Y : Scheme.{0}) (f' : Y ⟶ Spec (.of F)) (ρ' : Gal(Ω'/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsVariety d f' ∧ IsCohomology f' i ρ' ∧
      ∀ (σ : Gal(Ω/k)) (g : Gal(Ω'/F)), (∀ x, s (σ x) = g (s x)) → ρ σ = ρ' g :=
  have ⟨ρ', coh, same⟩ := (corresponds (ℓ := ℓ) hf.sp i (a := a) (s := s) (RingHom.ext h)).exists_isCohomology hρ
  ⟨_, pullback.snd f (spectrumMap₂ a), ρ', hf.baseChange (IsPullback.of_hasPullback _ _), coh, same⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Number
