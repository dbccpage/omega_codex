import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂)
noncomputable section
namespace UnitaryCusps
namespace RelativeNormalisationCover
section rings
variable {A D : Type} [CommRing A] [CommRing D]
def eqv (π : A →+* D) : letI := π.toAlgebra; integralClosure A D ≃+* icl π :=
  letI := π.toAlgebra
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
lemma eqv_alg (π : A →+* D) :
    letI := π.toAlgebra
    (eqv π).toRingHom.comp (algebraMap A (integralClosure A D)) = toIntegralClosure₂ π := rfl
lemma fin_alg (π : A →+* D) (h : (toIntegralClosure₂ π).Finite) :
    letI := π.toAlgebra
    (algebraMap A (integralClosure A D)).Finite := by
  letI := π.toAlgebra
  have e : algebraMap A (integralClosure A D) = (eqv π).symm.toRingHom.comp (toIntegralClosure₂ π) := rfl
  rw [e]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (eqv π).symm.surjective) h
end rings
variable {Xb Y : SmallScheme₂} (f : Y ⟶ Xb) [QuasiCompact f] [QuasiSeparated f]
set_option backward.isDefEq.respectTransparency false in
lemma fin_from {M : Type} (Ub : M → Xb.Opens) (ha : ∀ i, IsAffineOpen (Ub i)) (hs : ⨆ i, Ub i = ⊤)
    (hf : ∀ i, (toIntegralClosure₂ (f.app (Ub i)).hom).Finite) : IsFinite f.fromNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ hs]
  intro i
  let U : Xb.affineOpens := ⟨Ub i, ha i⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ U.1).ι (f.normalizationOpenCover.f U)
      (by simpa using congr($(f.fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have : (f.normalizationDiagramMap.app (.op U.1)).hom.Finite := fin_alg _ (hf i)
  convert! (IsFinite.SpecMap_iff _).mpr this
  rw [← cancel_mono U.2.fromSpec]
  rw [Category.assoc, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, morphismRestrict_ι,
    ← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac, Scheme.Hom.ι_fromNormalization, IsAffineOpen.isoSpec_inv_ι]
lemma sec_from {U : Xb.Opens} (hU : IsAffineOpen U) :
    ∃ ε : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) ≃+* icl (f.app U).hom,
      ε.toRingHom.comp (f.fromNormalization.app U).hom = toIntegralClosure₂ (f.app U).hom := by
  refine ⟨(f.normalizationObjIso hU).commRingCatIsoToRingEquiv.trans (eqv _), ?_⟩
  rw [f.fromNormalization_app hU]
  ext a
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.trans_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  have k : ∀ x, (f.normalizationObjIso hU).hom.hom ((f.normalizationObjIso hU).inv.hom x) = x := fun x => by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
  change ((eqv _) ((f.normalizationObjIso hU).hom.hom ((f.normalizationObjIso hU).inv.hom _))).1 = _
  rw [k]; rfl
set_option backward.isDefEq.respectTransparency false in
lemma open_to (O : Xb.Opens) (h₁ : f ⁻¹ᵁ O = ⊤) (h₂ : IsFinite (f ∣_ O)) :
    IsOpenImmersion f.toNormalization ∧
      Set.range f.toNormalization = f.fromNormalization ⁻¹' (O : Set Xb) := by
  have hF : IsIso (pullback.fst f O.ι) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [Scheme.Hom.opensRange_pullbackFst]
    simpa using h₁
  have hS : IsFinite (pullback.snd f O.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  let E := inv (pullback.fst f O.ι) ≫ (pullback.snd f O.ι).toNormalization ≫ f.normalizationPullback O.ι
  have hE : f.toNormalization = E ≫ pullback.fst f.fromNormalization O.ι := by
    simp [E]
  refine ⟨by rw [hE]; infer_instance, ?_⟩
  have hR : (pullback.fst f.fromNormalization O.ι).opensRange = f.fromNormalization ⁻¹ᵁ O.ι.opensRange :=
    Scheme.Hom.opensRange_pullbackFst ..
  rw [Scheme.Opens.opensRange_ι] at hR
  have hR' : Set.range (pullback.fst f.fromNormalization O.ι) = f.fromNormalization ⁻¹' (O : Set Xb) := by
    have := congrArg (fun W : (f.normalization).Opens => (W : Set f.normalization)) hR
    simpa using this
  have hI : IsIso E := by dsimp [E]; infer_instance
  rw [hE, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (inferInstance : Surjective E).surj, Set.image_univ]
  exact hR'
end RelativeNormalisationCover
open RelativeNormalisationCover
theorem sNorm : RelativeNormalisationCharts := by
  intro Xb Y f _ _ O M Ub h₁ h₂ ha hs hf
  obtain ⟨o₁, o₂⟩ := open_to f O h₁ h₂
  exact ⟨f.normalization, f.fromNormalization, f.toNormalization, by simp, fin_from f Ub ha hs hf, o₁, o₂,
    fun U hU => sec_from f hU⟩
end UnitaryCusps
end
