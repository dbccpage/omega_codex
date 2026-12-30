import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GoodReductionSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory NumberField IsDedekindDomain ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

namespace Inertia

theorem spm_comp_spm₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) : specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) :=
  (Spec.map_comp _ _).symm

theorem fix {ℓ : ℕ} [Fact ℓ.Prime] {R₀ R K : Type} [CommRing R₀] [CommRing R] [Field K] [Algebra R K] [Trait R K] (hℓ : IsUnit (ℓ : R)) (φ : R₀ →+* R)
    (γ : R →+* R) (σ : K →+* K) (h₀ : γ.comp φ = φ) (h₁ : (IsLocalRing.residue R).comp γ = IsLocalRing.residue R)
    (h₂ : σ.comp (algebraMap R K) = (algebraMap R K).comp γ) {X₀ X X' : Scheme.{0}} {f₀ : X₀ ⟶ Sp R₀} {f : X ⟶ Sp R} {f' : X' ⟶ Sp K} {a : X ⟶ X₀} {a' : X' ⟶ X₀}
    (h : IsPullback a f f₀ (specMapOfRingHom₂ φ)) (h' : IsPullback a' f' f₀ (specMapOfRingHom₂ ((algebraMap R K).comp φ))) {d : ℕ} (G : ∀ n, Good (ZMod (ℓ ^ (n + 1))) d f)
    (τ : X' ⟶ X') (t₁ : τ ≫ a' = a') (t₂ : τ ≫ f' = f' ≫ specMapOfRingHom₂ σ) (i : ℕ) : integralCohomologyPullback ℓ τ i = .id := by
  obtain ⟨c, c₁, c₂⟩ : ∃ c : X ⟶ X, c ≫ a = a ∧ c ≫ f = f ≫ specMapOfRingHom₂ γ :=
    ⟨h.lift a (f ≫ specMapOfRingHom₂ γ) (by rw [Category.assoc, spm_comp_spm₄, h₀, h.w]), h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  obtain ⟨e, e₁, e₂⟩ : ∃ e : X' ⟶ X, e ≫ a = a' ∧ e ≫ f = f' ≫ specMapOfRingHom₂ (algebraMap R K) :=
    ⟨h.lift a' (f' ≫ specMapOfRingHom₂ _) (by rw [Category.assoc, spm_comp_spm₄, h'.w]), h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  subst e₁
  have he : IsPullback e f' f (specMapOfRingHom₂ (algebraMap R K)) := IsPullback.of_right (by rw [spm_comp_spm₄]; exact h') e₂ h
  have hs := IsPullback.of_hasPullback f (specMapOfRingHom₂ (IsLocalRing.residue R))
  generalize pullback.fst f (specMapOfRingHom₂ (IsLocalRing.residue R)) = s at hs
  have sc : s ≫ c = s := h.hom_ext (by rw [Category.assoc, c₁]) (by rw [Category.assoc, c₂, ← Category.assoc, hs.w, Category.assoc, spm_comp_spm₄, h₁])
  have ec : τ ≫ e = e ≫ c := h.hom_ext (by rw [Category.assoc, t₁, Category.assoc, c₁])
    (by rw [Category.assoc, e₂, ← Category.assoc, t₂, Category.assoc, Category.assoc, c₂, ← Category.assoc e, e₂, Category.assoc, spm_comp_spm₄, spm_comp_spm₄, h₂])
  have generic := integralCohomologyPullback_bijective (fun n => (isPush_u_genericFibre hℓ (G n) he).acyc) i
  have special := integralCohomologyPullback_bijective (fun n => (acycMap_specialFibre (K := K) hℓ (G n) hs).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)) i
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := generic.2 x
  have hc : integralCohomologyPullback ℓ c i y = y := special.1 (by rw [← LinearMap.comp_apply, ← integralCohomologyPullback_comp, sc])
  rw [← LinearMap.comp_apply, ← integralCohomologyPullback_comp, ec, integralCohomologyPullback_comp, LinearMap.comp_apply, hc, LinearMap.id_apply]

theorem act {k : CharactersWithLocalConditions.Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (g : Gal(CharactersWithLocalConditions.Qb/k)) (hg : g ∈ v.P.inertia Gal(CharactersWithLocalConditions.Qb/k)) :
    ∃ γ : UnitarySimilitudeShimura.ClosureValuationRing v.P →+* UnitarySimilitudeShimura.ClosureValuationRing v.P, γ.comp v.toO = v.toO ∧ (IsLocalRing.residue _).comp γ = IsLocalRing.residue _ ∧
      (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb) = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb).comp γ := by
  have hi : g.restrictScalars ℚ ∈ v.P.inertia CharactersWithLocalConditions.G := fun x => hg x
  have hd : g.restrictScalars ℚ ∈ CharactersWithLocalConditions.Dec v.P ⊓ CharactersWithLocalConditions.Gal k :=
    ⟨Ideal.inertia_le_stabilizer _ hi, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => g.commutes ⟨x, hx⟩⟩
  refine ⟨Van.Tr.gO v _ hd, Van.Tr.gO_comp_toO v _ hd, ?_, Van.Tr.comp_toQ_eq_toQ_comp_gO v _ hd⟩
  refine IsLocalization.ringHom_ext v.P.primeCompl (RingHom.ext fun x => ?_)
  have hx : Van.Tr.gO v _ hd (algebraMap _ _ x) = algebraMap _ _ (g.restrictScalars ℚ • x) := Localization.localRingHom_to_map _ _ _ _ x
  simp only [RingHom.comp_apply]
  rw [hx, ← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.P _).2 (hi x)

theorem unit {k : CharactersWithLocalConditions.Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (ℓ : ℕ) (h : (ℓ : 𝓞 k) ∉ w.asIdeal) : IsUnit (ℓ : UnitarySimilitudeShimura.ClosureValuationRing v.P) := by
  simpa using (IsLocalization.map_units (UnitarySimilitudeShimura.LocalizedIntegers w) (⟨ℓ, h⟩ : w.asIdeal.primeCompl)).map v.toO

end Inertia

open Inertia in
theorem inertia : ProperBaseChangeAffine → St_Inertia := by
  rintro pbc k _ X f d i w ⟨Y, f₀, p, ⟨sm, pr⟩, hp⟩ ℓ _ r ρ ⟨b, hb⟩ hℓ P hP hPw s hs
  let v : UnitarySimilitudeShimura.Over k w := ⟨P, hP, hPw.over⟩
  obtain ⟨γ, h₀, h₁, h₂⟩ := act v s hs
  have := Van.trait_OP v.P
  have hq := IsPullback.of_hasPullback f₀ (specMapOfRingHom₂ v.toO)
  have pr' : IsProper (pullback.snd f₀ (specMapOfRingHom₂ v.toO)) := MorphismProperty.of_isPullback hq pr
  have G (n : ℕ) : Good (ZMod (ℓ ^ (n + 1))) d (pullback.snd f₀ (specMapOfRingHom₂ v.toO)) :=
    ⟨(smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hq sm, pr',
      pbc _ (ℓ ^ (n + 1)) _ (by rw [Nat.cast_pow]; exact (unit v ℓ hℓ).pow _) _ pr'⟩
  have hη := (IsPullback.of_hasPullback f (specMapOfRingHom₂ (algebraMap k CharactersWithLocalConditions.Qb))).paste_horiz hp
  have hr : (algebraMap k CharactersWithLocalConditions.Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w) = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) CharactersWithLocalConditions.Qb).comp v.toO := (Van.toQ_comp v).symm
  rw [spm_comp_spm₄, hr] at hη
  have fixes : (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext s.commutes
  have key := fix (unit v ℓ hℓ) v.toO γ _ h₀ h₁ h₂ hq hη G (UnitarySimilitudeShimura.galMap f (algebraMap k CharactersWithLocalConditions.Qb) (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb))
    (by rw [← Category.assoc, galMap_fst _ _ _ fixes]) (galMap_snd _ _ _ fixes) i
  have one : (W ℓ).pull (UnitarySimilitudeShimura.galMap f (algebraMap k CharactersWithLocalConditions.Qb) (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) i = .id := by
    rw [pull_eq, key, LinearMap.baseChange_id]
    rfl
  refine Units.ext ?_
  rw [hb, one, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]

end MainClauses.ArithmeticGeometry.Proper
