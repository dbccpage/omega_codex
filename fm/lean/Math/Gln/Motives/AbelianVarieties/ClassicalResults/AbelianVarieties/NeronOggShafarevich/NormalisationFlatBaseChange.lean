import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Normal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open TensorProduct in
theorem isIso_normalizationPullback {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f] [Flat g]
    (H : ∀ y : Y, ∃ (U : S.Opens) (V : Y.Opens) (hVU : V ≤ g ⁻¹ᵁ U), IsAffineOpen U ∧ IsAffineOpen V ∧ y ∈ V ∧
      letI := (f.app U).hom.toAlgebra
      letI := (g.appLE U V hVU).hom.toAlgebra
      Function.Bijective (TensorProduct.toIntegralClosure Γ(S, U) Γ(Y, V) Γ(X, f ⁻¹ᵁ U))) :
    IsIso (f.normalizationPullback g) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨U, V, hVU, hU, hV, hxV, hb⟩ := H (pullback.snd f.fromNormalization g x)
  let W := pullback.snd (Scheme.Hom.fromNormalization f) g ⁻¹ᵁ V
  refine ⟨W, hxV, (isIso_morphismRestrict_iff_isIso_app _ (U := W) (hV.preimage _)).mpr ?_⟩
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f.fromNormalization g) hVU le_rfl (UY := W)
    (by simp_rw [W, ← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV
    (hU.preimage f.fromNormalization).isCompact (hU.preimage f.fromNormalization).isQuasiSeparated
  rw [← @isIso_comp_left_iff _ _ _ _ _ _ _ this,
    ← isIso_comp_left_iff (pushout.congrHom f.fromNormalization.app_eq_appLE rfl).hom]
  algebraize [(f.app U).hom, (g.appLE U V hVU).hom, ((pullback.snd f g).app V).hom]
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f g) hVU le_rfl (UY := pullback.snd f g ⁻¹ᵁ V)
    (by simp_rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV (f.isCompact_preimage hU.isCompact)
    (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  let e₀ := (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout ≪≫
    (pushout.congrHom f.app_eq_appLE rfl ≪≫ @asIso _ _ _ _ _ this :)
  let e : Γ(Y, V) ⊗[Γ(S, U)] Γ(X, f ⁻¹ᵁ U) ≃ₐ[Γ(Y, V)] Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    { toRingEquiv := e₀.commRingCatIsoToRingEquiv,
      commutes' r := by
        change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e₀.hom) r =
          (pullback.snd f g).app V r
        congr 2
        simp [e₀, pushout.inr_desc_assoc, Scheme.Hom.app_eq_appLE] }
  let ψ : Γ(Y, V) ⊗[Γ(S, U)] integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, V)]
      integralClosure Γ(Y, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    e.mapIntegralClosure.toAlgHom.comp (TensorProduct.toIntegralClosure _ _ _)
  have hψ : Function.Bijective ψ := e.mapIntegralClosure.bijective.comp hb
  let φ : pushout (f.fromNormalization.app U) (g.appLE U V hVU) ⟶
      Γ((pullback.snd f g).normalization, f.normalizationPullback g ⁻¹ᵁ W) :=
    pushout.map _ _ (CommRingCat.ofHom (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))))
      (g.appLE U V hVU) (f.normalizationObjIso hU).hom (𝟙 _) (𝟙 _)
      (by simp [Scheme.Hom.fromNormalization_app _ hU]) (by simp) ≫
    (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout.inv ≫
    (RingEquiv.ofBijective ψ.toRingHom hψ).toCommRingCatIso.hom ≫
    ((pullback.snd f g).normalizationObjIso hV).inv ≫
    (pullback.snd f g).normalization.presheaf.map (eqToHom
      (by simp only [W, ← Scheme.Hom.comp_preimage, Scheme.Hom.normalizationPullback_snd])).op
  convert! show IsIso φ by dsimp only [φ]; infer_instance using 1
  ext1
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE, eqToHom_op,
      Category.assoc, IsPushout.inl_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, IsIso.Iso.inv_inv,
      Category.assoc]
    have : Mono (CommRingCat.ofHom (integralClosure Γ(Y, V)
        Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V)).val.toRingHom) :=
      ConcreteCategory.mono_of_injective _ Subtype.val_injective
    rw [← cancel_mono (CommRingCat.ofHom (Subalgebra.val _).toRingHom)]
    simp only [Category.assoc, Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.toNormalization_normalizationPullback_fst, ← CommRingCat.ofHom_comp]
    have H : pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ f ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono _ hVU
    trans (f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom
        (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom ≫ (pullback.fst f g).appLE _ _ H
    · rw [reassoc_of% Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE]
    · congr 1
      ext x
      change (pullback.fst f g).appLE _ _ H x = _
      trans (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e₀.hom) x
      · congr 2; simp [e₀, pushout.inl_desc_assoc]
      · simp [ψ, toIntegralClosure, e]; rfl
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.normalizationPullback_snd, eqToHom_op, IsPushout.inr_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, ← Scheme.Hom.app_eq_appLE,
      Scheme.Hom.fromNormalization_app _ hV, IsIso.Iso.inv_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact congr(CommRingCat.ofHom $(ψ.comp_algebraMap.symm))

theorem isPushout_sections {R R' : CommRingCat.{u}} (φ : R ⟶ R') {P P' : Scheme.{u}} {π : P ⟶ Spec R} {π' : P' ⟶ Spec R'} {b : P' ⟶ P}
    (h : IsPullback b π' π (Spec.map φ)) {U : P.Opens} (hU : IsAffineOpen U) :
    IsPushout φ ((Scheme.ΓSpecIso R).inv ≫ π.appLE ⊤ U le_top) ((Scheme.ΓSpecIso R').inv ≫ π'.appLE ⊤ (b ⁻¹ᵁ U) le_top)
      (b.appLE U (b ⁻¹ᵁ U) le_rfl) := by
  have h₁ := (isIso_pushoutSection_iff h (US := ⊤) (UT := ⊤) (UX := U) le_top le_top (UY := b ⁻¹ᵁ U) (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen h _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have h₂ : IsPushout φ (Scheme.ΓSpecIso R).inv (Scheme.ΓSpecIso R').inv ((Spec.map φ).appLE ⊤ ⊤ le_top) := by
    refine .of_vert_isIso ⟨?_⟩
    rw [Scheme.ΓSpecIso_inv_naturality]
    congr 1
  exact h₂.paste_vert h₁.flip

theorem isIso_of_integralClosure (R K R' : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing R']
    [Algebra R R'] [Module.Flat R R']
    (H : ∀ (A A' C : Type u) [CommRing A] [CommRing A'] [CommRing C] [Algebra R A] [Algebra A A'] [Algebra R' A'] [Algebra R A']
      [IsScalarTower R A A'] [IsScalarTower R R' A'] [Algebra.IsPushout R R' A A'] [Algebra A C],
      (∀ c : C, ∃ r : R, r ≠ 0 ∧ _root_.IsIntegral A (algebraMap R A r • c)) → Function.Bijective (TensorProduct.toIntegralClosure A A' C))
    {P P₀ P' X : Scheme.{u}} (π : P ⟶ Spec (.of R)) (π₀ : P₀ ⟶ Spec (.of K)) (π' : P' ⟶ Spec (.of R')) (a : P₀ ⟶ P) (b : P' ⟶ P) (j : X ⟶ P₀)
    [IsIntegralHom j] [QuasiCompact (j ≫ a)] [QuasiSeparated (j ≫ a)]
    (ha : IsPullback a π₀ π (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hb : IsPullback b π' π (Spec.map (CommRingCat.ofHom (algebraMap R R')))) : IsIso ((j ≫ a).normalizationPullback b) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat b := MorphismProperty.of_isPullback (P := @Flat) hb.flip this
  have : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hb.flip inferInstance
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) ha.flip inferInstance
  refine isIso_normalizationPullback _ _ fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (b y)) isOpen_univ
  refine ⟨U, b ⁻¹ᵁ U, le_rfl, hU, hU.preimage b, hyU, ?_⟩
  have pa := isPushout_sections _ ha hU
  have pb := isPushout_sections _ hb hU
  let : Algebra Γ(P, U) Γ(X, (j ≫ a) ⁻¹ᵁ U) := ((j ≫ a).app U).hom.toAlgebra
  let : Algebra Γ(P, U) Γ(P', b ⁻¹ᵁ U) := (b.appLE U (b ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let : Algebra Γ(P, U) Γ(P₀, a ⁻¹ᵁ U) := (a.appLE U (a ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let : Algebra R Γ(P, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ U le_top).hom.toAlgebra
  let : Algebra R' Γ(P', b ⁻¹ᵁ U) := ((Scheme.ΓSpecIso (.of R')).inv ≫ π'.appLE ⊤ (b ⁻¹ᵁ U) le_top).hom.toAlgebra
  let : Algebra K Γ(P₀, a ⁻¹ᵁ U) := ((Scheme.ΓSpecIso (.of K)).inv ≫ π₀.appLE ⊤ (a ⁻¹ᵁ U) le_top).hom.toAlgebra
  let : Algebra R Γ(P', b ⁻¹ᵁ U) := ((algebraMap Γ(P, U) Γ(P', b ⁻¹ᵁ U)).comp (algebraMap R Γ(P, U))).toAlgebra
  let : Algebra R Γ(P₀, a ⁻¹ᵁ U) := ((algebraMap Γ(P, U) Γ(P₀, a ⁻¹ᵁ U)).comp (algebraMap R Γ(P, U))).toAlgebra
  let : Algebra Γ(P₀, a ⁻¹ᵁ U) Γ(X, (j ≫ a) ⁻¹ᵁ U) := (j.app (a ⁻¹ᵁ U)).hom.toAlgebra
  have : IsScalarTower R Γ(P, U) Γ(P', b ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower R Γ(P, U) Γ(P₀, a ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' Γ(P', b ⁻¹ᵁ U) := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom pb.w.symm)
  have : IsScalarTower R K Γ(P₀, a ⁻¹ᵁ U) := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom pa.w.symm)
  have : IsScalarTower Γ(P, U) Γ(P₀, a ⁻¹ᵁ U) Γ(X, (j ≫ a) ⁻¹ᵁ U) := .of_algebraMap_eq' <| by
    have e : (j ≫ a).app U = a.appLE U (a ⁻¹ᵁ U) le_rfl ≫ j.app (a ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.app_eq_appLE]; exact Scheme.Hom.comp_app _ _ _
    exact congrArg CommRingCat.Hom.hom e
  have : Algebra.IsPushout R R' Γ(P, U) Γ(P', b ⁻¹ᵁ U) := CommRingCat.isPushout_iff_isPushout.mp pb
  have : Algebra.IsPushout R K Γ(P, U) Γ(P₀, a ⁻¹ᵁ U) := CommRingCat.isPushout_iff_isPushout.mp pa
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(P, U) (nonZeroDivisors R)) Γ(P₀, a ⁻¹ᵁ U) :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) K).mpr this.symm
  refine H Γ(P, U) Γ(P', b ⁻¹ᵁ U) Γ(X, (j ≫ a) ⁻¹ᵁ U) fun c ↦ ?_
  obtain ⟨⟨_, r, hr, rfl⟩, hc⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := Γ(P₀, a ⁻¹ᵁ U))
    (Algebra.algebraMapSubmonoid Γ(P, U) (nonZeroDivisors R)) c (j.isIntegral_app _ (hU.preimage a) c)
  exact ⟨r, nonZeroDivisors.ne_zero hr, hc⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Normal
