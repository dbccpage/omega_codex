import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModelGenericFibre
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem qs_genericFibre (A : IntegralModel₂ O K) : IsQuasiCompactSeparated A.G := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  have : QuasiCompact A.g := MorphismProperty.of_isPullback (P := @QuasiCompact) A.sq.flip inferInstance
  exact IsQuasiCompactSeparated.of_hom A.g

theorem bounded_constantComplex (X : SmallScheme₂) : Bdd (done Λ X) := ⟨0, inferInstance⟩

theorem pushPsi (A : IntegralModel₂ O K) : (A.φΨ Λ).IsPush := derivedPushArrow_push _ (bounded_constantComplex _)

theorem geZero (A : IntegralModel₂ O K) : (A.Ψ Λ).IsGE 0 := push_isGE (pushPsi A) 0

theorem psi_spec {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a) :
    (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w := by
  obtain ⟨ψ, hψ⟩ := ((pushPsi (Λ := Λ) A').bij a (A'.g ≫ a) rfl 0 0 (by simp) (A.Ψ Λ)).2
    ((DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
  exact Classical.epsilon_spec (p := fun ψ => (A'.φΨ Λ).comp ψ (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
    ⟨ψ, hψ⟩

theorem isPullback_genericFibre_and_preimage_specialFibre {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a)
    (h : a ≫ A.f = A'.f) : IsPullback A'.g d a A.g ∧ a ⁻¹' A.sp = A'.sp := by
  have := (inferInstance : Trait O K).op
  have hd : d ≫ A.fG = A'.fG := by
    rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, ← Category.assoc, w, Category.assoc, h,
      A'.sq.w]
  have big : IsPullback A'.g (d ≫ A.fG) (a ≫ A.f) (specMapOfRingHom₂ (algebraMap O K)) := by rw [hd, h]; exact A'.sq
  have sq1 : IsPullback A'.g d a A.g := IsPullback.of_bot big w.symm A.sq
  refine ⟨sq1, ?_⟩
  have e : Set.range A'.g = a ⁻¹' Set.range A.g := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨d q, by rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]⟩
    · rintro ⟨q, hq⟩
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := A.g) p q hq.symm
      refine ⟨sq1.isoPullback.inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply, sq1.isoPullback_inv_fst, hz]
  rw [IntegralModel₂.sp, IntegralModel₂.sp, Set.preimage_compl, e]

end ModelGenericFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace NearbyCycles
namespace ModelNoetherianSpace
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem noetherianSpace_of_finiteType {X : SmallScheme₂} {R : Type} [Field R] (f : X ⟶ Sp R) [LocallyOfFiniteType f] [CompactSpace X] :
    NoetherianSpace X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  infer_instance

theorem range_g (A : IntegralModel₂ O K) (p : A.M) (q : Sp K) (h : A.f p = specMapOfRingHom₂ (algebraMap O K) q) : p ∈ Set.range A.g := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.f) (g := specMapOfRingHom₂ (algebraMap O K)) p q h
  refine ⟨A.sq.isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, A.sq.isoPullback_inv_fst, hz]

theorem cover (A : IntegralModel₂ O K) : Set.range A.g ∪ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) = Set.univ := by
  have := Trait.fr (O := O) (K := K)
  refine Set.eq_univ_of_forall fun p => ?_
  by_cases hp : p ∈ Set.range A.g
  · exact Or.inl hp
  right
  rw [Scheme.Pullback.range_fst]
  rcases Trait.two (O := O) (K := K) _ (A.f p).2 with h | h
  · exfalso
    apply hp
    apply range_g A p ⟨⊥, Ideal.isPrime_bot⟩
    apply PrimeSpectrum.ext
    rw [h]
    change ⊥ = Ideal.comap (algebraMap O K) ⊥
    rw [Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]
  · refine ⟨closedPoint _, ?_⟩
    change PrimeSpectrum.comap (residue O) (closedPoint _) = _
    rw [comap_closedPoint]
    exact PrimeSpectrum.ext h.symm

theorem noeth (A : IntegralModel₂ O K) : NoetherianSpace A.M := by
  have := (inferInstance : Trait O K).op
  have : IsQuasiCompactSeparated A.G := ModelGenericFibre.qs_genericFibre A
  have : LocallyOfFiniteType A.fG := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) A.sq inferInstance
  have hG : NoetherianSpace A.G := noetherianSpace_of_finiteType A.fG
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (residue O)) residue_surjective
  have : IsClosedImmersion (pullback.fst A.f (specMapOfRingHom₂ (residue O))) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _).flip inferInstance
  have : IsQuasiCompactSeparated (pullback A.f (specMapOfRingHom₂ (residue O))) := IsQuasiCompactSeparated.of_hom (pullback.fst A.f (specMapOfRingHom₂ (residue O)))
  have : LocallyOfFiniteType (pullback.snd A.f (specMapOfRingHom₂ (residue O))) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance
  have hS := noetherianSpace_of_finiteType (pullback.snd A.f (specMapOfRingHom₂ (residue O)))
  rw [noetherianSpace_iff_opens]
  intro U
  have e : (U : Set A.M) = A.g '' (A.g ⁻¹' U) ∪ (pullback.fst A.f (specMapOfRingHom₂ (residue O))) ''
      ((pullback.fst A.f (specMapOfRingHom₂ (residue O))) ⁻¹' U) := by
    rw [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range, ← Set.inter_union_distrib_left,
      cover, Set.inter_univ]
  rw [e]
  exact ((NoetherianSpace.isCompact _).image A.g.continuous).union
    ((NoetherianSpace.isCompact _).image (pullback.fst A.f (specMapOfRingHom₂ (residue O))).continuous)

end ModelNoetherianSpace
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace NearbyCycles
namespace SpecialFibrePointLift
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def specialFibrePoint (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : Sp (ResidueField O) ⟶ pullback A.f (specMapOfRingHom₂ (residue O)) :=
  pullback.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp])

theorem specialFibrePoint_fst (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : specialFibrePoint A x ≫ pullback.fst _ _ = x.1 := pullback.lift_fst _ _ _

theorem specialFibrePoint_snd (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : specialFibrePoint A x ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

theorem specialFibre_isClosedImmersion (A : IntegralModel₂ O K) : IsClosedImmersion (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (residue O)) residue_surjective
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _).flip inferInstance

theorem specialFibre_locallyOfFiniteType (A : IntegralModel₂ O K) : LocallyOfFiniteType (pullback.snd A.f (specMapOfRingHom₂ (residue O))) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance

theorem pt_eq (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : x.pt = pullback.fst A.f (specMapOfRingHom₂ (residue O)) (specialFibrePoint A x (closedPoint _)) := by
  exact (congrArg (fun m => m (closedPoint (ResidueField O))) (specialFibrePoint_fst A x)).symm

theorem isClosed_specialFibrePoint (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : IsClosed {specialFibrePoint A x (closedPoint (ResidueField O))} := by
  have := Trait.cl' (O := O) (K := K)
  have := specialFibre_locallyOfFiniteType A
  exact (pointEquivClosedPoint (pullback.snd A.f (specMapOfRingHom₂ (residue O))) ⟨specialFibrePoint A x, specialFibrePoint_snd A x⟩).2

theorem isClosed_singleton_residuePoint (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) : IsClosed ({x.pt} : Set A.M) := by
  have := specialFibre_isClosedImmersion A
  rw [pt_eq, ← Set.image_singleton]
  exact (pullback.fst A.f (specMapOfRingHom₂ (residue O))).isClosedEmbedding.isClosedMap _ (isClosed_specialFibrePoint A x)

theorem residuePoint_pt_injective (A : IntegralModel₂ O K) : Function.Injective (SpecialFibrePoints₂.pt : A.SpecialFibrePoints₂ → A.M) := by
  have := Trait.cl' (O := O) (K := K)
  have := specialFibre_locallyOfFiniteType A
  have := specialFibre_isClosedImmersion A
  intro x₁ x₂ h
  rw [pt_eq, pt_eq] at h
  have h2 := (pullback.fst A.f (specMapOfRingHom₂ (residue O))).isClosedEmbedding.injective h
  have h3 := (pointEquivClosedPoint (pullback.snd A.f (specMapOfRingHom₂ (residue O)))).injective
    (a₁ := ⟨specialFibrePoint A x₁, specialFibrePoint_snd A x₁⟩) (a₂ := ⟨specialFibrePoint A x₂, specialFibrePoint_snd A x₂⟩) (Subtype.ext h2)
  have h4 := congrArg (fun s => s.1 ≫ pullback.fst A.f (specMapOfRingHom₂ (residue O))) h3
  simp only [specialFibrePoint_fst] at h4
  exact Subtype.ext h4


theorem exists_integralPoint_reduction_mem (hL : LiftP O K) (A : IntegralModel₂ O K) (T : Set A.M) (hT : IsLocallyClosed T) (hs : T ⊆ A.sp)
    (hn : T.Nonempty) : ∃ y : A.Pt, y.red.pt ∈ T := by
  have := Trait.cl' (O := O) (K := K)
  have := specialFibre_locallyOfFiniteType A
  have := specialFibre_isClosedImmersion A
  have hJ := LocallyOfFiniteType.jacobsonSpace (pullback.snd A.f (specMapOfRingHom₂ (residue O)))
  obtain ⟨p, hp⟩ := hn
  have hp' : p ∈ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
    rcases Set.eq_univ_iff_forall.1 (ModelNoetherianSpace.cover A) p with h | h
    · exact absurd h (hs hp)
    · exact h
  obtain ⟨q, rfl⟩ := hp'
  obtain ⟨c, hcT, hc⟩ := nonempty_inter_closedPoints ⟨q, hp⟩
    (hT.preimage (pullback.fst A.f (specMapOfRingHom₂ (residue O))).continuous)
  set s := (pointEquivClosedPoint (pullback.snd A.f (specMapOfRingHom₂ (residue O)))).symm ⟨c, hc⟩ with hsd
  have hs1 : s.1 (closedPoint (ResidueField O)) = c :=
    congrArg Subtype.val ((pointEquivClosedPoint (pullback.snd A.f (specMapOfRingHom₂ (residue O)))).apply_symm_apply ⟨c, hc⟩)
  have hx : s.1 ≫ pullback.fst A.f (specMapOfRingHom₂ (residue O)) ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [pullback.condition, ← Category.assoc, s.2, Category.id_comp]
  obtain ⟨y, hy, -⟩ := hL A ⟨s.1 ≫ pullback.fst A.f (specMapOfRingHom₂ (residue O)), by rw [Category.assoc]; exact hx⟩ ⊤ (by simp)
  refine ⟨y, ?_⟩
  rw [hy]
  change (pullback.fst A.f (specMapOfRingHom₂ (residue O))) (s.1 (closedPoint (ResidueField O))) ∈ T
  rw [hs1]
  exact hcT

end SpecialFibrePointLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace NearbyCycles
namespace SmoothNearbyCyclesCartesian
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

include hΛ in
theorem isCart_nearbyCycles_of_smooth (hl : IsUnit (l : O)) (A : IntegralModel₂ O K) ⦃V : SmallScheme₂⦄ (v : V ⟶ A.M) [IsOpenImmersion v] [Smooth (v ≫ A.f)]
    (η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M)) (hη : (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) :
    ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp η v 0).IsCartesianOfDegree := by
  have := (inferInstance : Trait O K).op
  have hi : Inv l (Sp O) := by
    have := hl.map (Scheme.ΓSpecIso (.of O)).inv.hom
    rwa [map_natCast] at this
  have hM : Inv l A.M := Inv.pull hi A.f
  have : IsQuasiCompactSeparated A.G := ModelGenericFibre.qs_genericFibre A
  have hN := ModelNoetherianSpace.noeth A
  have : QuasiCompact v :=
    ⟨fun U _ _ => (v.isOpenEmbedding.isInducing.isCompact_iff).2 (NoetherianSpace.isCompact _)⟩
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_hom v
  have sqW : IsPullback (pullback.snd v A.g) (pullback.fst v A.g) A.g v := (IsPullback.of_hasPullback v A.g).flip
  obtain ⟨φ', hb⟩ := exists_isBC sqW (A.φΨ Λ) (DerivedArrowOver.u (pullback.snd v A.g)) (DerivedArrowOver.cartesianArrow v (A.Ψ Λ)) (DerivedArrowOver.cst_isCartesianOfDegree _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := smooth_baseChange_along hM A.g v φ' (A.φΨ Λ) _ _ hb (ModelGenericFibre.bounded_constantComplex _) (ModelGenericFibre.pushPsi A)
  have sqK : IsPullback (pullback.fst v A.g) (pullback.snd v A.g ≫ A.fG) (v ≫ A.f) (specMapOfRingHom₂ (algebraMap O K)) :=
    (IsPullback.of_hasPullback v A.g).paste_vert A.sq
  have hu : (DerivedArrowOver.u (pullback.fst v A.g) : DerivedArrowOver _ 0 (done Λ _) (done Λ V)).IsPush := by
    refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap O K)) (v ≫ A.f) (DerivedArrowOver.u _) (DerivedArrowOver.u _) (DerivedArrowOver.u (pullback.snd v A.g ≫ A.fG))
      (DerivedArrowOver.u (v ≫ A.f)) ⟨sqK.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
    simp only [DerivedArrowOver.cst_comp]
  obtain ⟨e, he, hee⟩ := push_unique hφ' hu
  have hw : pullback.fst v A.g ≫ v = pullback.snd v A.g ≫ A.g := sqW.w.symm
  have key : (DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp η v 0 = e.comp (DerivedArrowOver.u v) v 0 := by
    apply (hφ'.bij v (pullback.snd v A.g ≫ A.g) hw 0 0 (by simp) (done Λ A.M)).1
    dsimp only
    rw [← DerivedArrowOver.comp_assoc φ' _ η hw (Category.comp_id v) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hb.w,
      DerivedArrowOver.comp_assoc _ _ η rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hη,
      ← DerivedArrowOver.comp_assoc φ' e (DerivedArrowOver.u v) (Category.comp_id _) (Category.id_comp v) hw (add_zero 0) (add_zero 0) (add_zero 0), hee,
      DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  rw [key]
  exact he.comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _

end SmoothNearbyCyclesCartesian
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂

theorem mdA {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : ModelBasicProperties Λ l := by
  intro O K _ _ _ _ _ hl hL
  refine ⟨fun A => ⟨ModelNoetherianSpace.noeth A, ModelGenericFibre.qs_genericFibre A, ModelGenericFibre.geZero A, ModelGenericFibre.pushPsi A,
    fun x => ⟨ModelValuativeCriterion.residuePoint_mem_specialFibre hL x, SpecialFibrePointLift.isClosed_singleton_residuePoint A x⟩, SpecialFibrePointLift.residuePoint_pt_injective A, ModelValuativeCriterion.gen_inj hL A,
    ModelValuativeCriterion.red_mem, fun T hT hs hn => SpecialFibrePointLift.exists_integralPoint_reduction_mem hL A T hT hs hn⟩,
    fun A' A a d w => ⟨ModelGenericFibre.psi_spec a d w, ModelGenericFibre.isPullback_genericFibre_and_preimage_specialFibre a d w⟩,
    fun A V v _ _ η hη => SmoothNearbyCyclesCartesian.isCart_nearbyCycles_of_smooth (k := k) hl A v η hη,
    fun A' A a _ h y x hx => ModelValuativeCriterion.valuative_criterion_model hL A' A a h y x hx⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace QuasiFiniteProperBaseChange
def incl {M Xb T S : SmallScheme₂} (m : M ⟶ Xb) (fb : Xb ⟶ T) (h : S ⟶ T) : pullback (m ≫ fb) h ⟶ pullback fb h :=
  pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
theorem incl_fst {M Xb T S : SmallScheme₂} (m : M ⟶ Xb) (fb : Xb ⟶ T) (h : S ⟶ T) :
    incl m fb h ≫ pullback.fst fb h = pullback.fst (m ≫ fb) h ≫ m := pullback.lift_fst _ _ _
theorem incl_snd {M Xb T S : SmallScheme₂} (m : M ⟶ Xb) (fb : Xb ⟶ T) (h : S ⟶ T) :
    incl m fb h ≫ pullback.snd fb h = pullback.snd (m ≫ fb) h := pullback.lift_snd _ _ _
theorem isPullback_incl {M Xb T S : SmallScheme₂} (m : M ⟶ Xb) (fb : Xb ⟶ T) (h : S ⟶ T) :
    IsPullback (incl m fb h) (pullback.fst (m ≫ fb) h) (pullback.fst fb h) m :=
  IsPullback.of_right (h₁₂ := pullback.snd fb h) (h₂₂ := fb) (v₁₃ := h)
    (by rw [incl_snd]; exact (IsPullback.of_hasPullback (m ≫ fb) h).flip) (incl_fst m fb h)
    (IsPullback.of_hasPullback fb h).flip
theorem pbc_of_locallyQuasiFinite {Λ : Type} [CommRing Λ] {M Xb S Γ T : SmallScheme₂} [IsQuasiCompactSeparated S] (m : M ⟶ Xb) (fb : Xb ⟶ T) (f : M ⟶ T)
    (hm : m ≫ fb = f) [LocallyQuasiFinite m] [IsProper fb] (hfb : UniversalPushforwardBaseChange Λ fb) (h : S ⟶ T) (c₁ : Γ ⟶ M) (c₂ : Γ ⟶ S)
    (w : c₁ ≫ f = c₂ ≫ h) (hc : IsClosedImmersion (pullback.lift c₁ c₂ w)) (hp : IsProper c₂) : UniversalPushforwardBaseChange Λ c₂ := by
  subst hm
  have : LocallyQuasiFinite (incl m fb h) :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) (isPullback_incl m fb h).flip inferInstance
  have w' : (c₁ ≫ m) ≫ fb = c₂ ≫ h := by rw [Category.assoc]; exact w
  have e : pullback.lift c₁ c₂ w ≫ incl m fb h = pullback.lift (c₁ ≫ m) c₂ w' := by
    apply pullback.hom_ext
    · rw [Category.assoc, incl_fst, pullback.lift_fst, pullback.lift_fst_assoc]
    · rw [Category.assoc, incl_snd, pullback.lift_snd, pullback.lift_snd]
  have hq : UniversalPushforwardBaseChange Λ (pullback.snd fb h) := hfb.bc (IsPullback.of_hasPullback fb h)
  have h2 : pullback.lift (c₁ ≫ m) c₂ w' ≫ pullback.snd fb h = c₂ := pullback.lift_snd _ _ _
  have : LocallyQuasiFinite (pullback.lift (c₁ ≫ m) c₂ w') := by rw [← e]; infer_instance
  have : IsProper (pullback.lift (c₁ ≫ m) c₂ w' ≫ pullback.snd fb h) := by rw [h2]; exact hp
  have : IsProper (pullback.lift (c₁ ≫ m) c₂ w') := IsProper.of_comp _ (pullback.snd fb h)
  have : IsFinite (pullback.lift (c₁ ≫ m) c₂ w') := IsFinite.of_isProper_of_locallyQuasiFinite _
  have hc := (universalPushforwardBaseChange_integral (Λ := Λ) (pullback.lift (c₁ ≫ m) c₂ w')).comp hq
  rwa [h2] at hc
end QuasiFiniteProperBaseChange
theorem properBaseChange_of_quasiProjective {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (A : IntegralModel₂ O K) (hA : A.QP) : A.HasProperBaseChange Λ := by
  obtain ⟨Xb, fb, m, hfb, hm, hq⟩ := hA
  intro S Γ _ h c₁ c₂ w hc hp
  have := hfb.isProper
  have hP : UniversalPushforwardBaseChange Λ fb := properBaseChange_of_isProj (n := l ^ k) (by rw [Nat.cast_pow]; exact hl.pow k) hfb
  exact QuasiFiniteProperBaseChange.pbc_of_locallyQuasiFinite m fb A.f hm hP h c₁ c₂ w hc hp
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
theorem properBaseChange_modification {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    (A : IntegralModel₂ O K) (μ : ModelModification Λ A) (hA : A.HasProperBaseChange Λ) : μ.B.HasProperBaseChange Λ := by
  intro S Γ _ h c₁ c₂ w hc hp
  have wι : (c₁ ≫ μ.a) ≫ A.f = c₂ ≫ h := by rw [Category.assoc, μ.ov]; exact w
  let ι : Γ ⟶ pullback A.f h := pullback.lift (c₁ ≫ μ.a) c₂ wι
  have hιs : ι ≫ pullback.snd A.f h = c₂ := pullback.lift_snd _ _ _
  have hιf : ι ≫ pullback.fst A.f h = c₁ ≫ μ.a := pullback.lift_fst _ _ _
  have : IsProper (ι ≫ pullback.snd A.f h) := by rw [hιs]; exact hp
  have : IsProper ι := IsProper.of_comp ι (pullback.snd A.f h)
  have hpr : IsProper (ι.imageι ≫ pullback.snd A.f h) := by
    suffices UniversallyClosed (ι.imageι ≫ pullback.snd A.f h) from ⟨⟩
    have : UniversallyClosed (ι.toImage ≫ ι.imageι ≫ pullback.snd A.f h) := by
      rw [Scheme.Hom.toImage_imageι_assoc]; infer_instance
    exact .of_comp_surjective ι.toImage _
  let v : ι.image ⟶ A.M := ι.imageι ≫ pullback.fst A.f h
  let q : ι.image ⟶ S := ι.imageι ≫ pullback.snd A.f h
  have wv : v ≫ A.f = q ≫ h := by simp only [v, q, Category.assoc, pullback.condition]
  have hΓ' : UniversalPushforwardBaseChange Λ q := by
    have e : pullback.lift v q wv = ι.imageι := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
      · rw [pullback.lift_snd]
    refine hA h v q wv ?_ hpr
    rw [e]; infer_instance
  have hpb : UniversalPushforwardBaseChange Λ (pullback.snd μ.a v) := μ.pbc.bc (IsPullback.of_hasPullback μ.a v)
  have wj : c₁ ≫ μ.a = ι.toImage ≫ v := by
    simp only [v, Scheme.Hom.toImage_imageι_assoc, hιf]
  let j : Γ ⟶ pullback μ.a v := pullback.lift c₁ ι.toImage wj
  have hj : j ≫ pullback.snd μ.a v ≫ q = c₂ := by
    simp only [j, q, pullback.lift_snd_assoc, Scheme.Hom.toImage_imageι_assoc, hιs]
  have wg : pullback.fst μ.a v ≫ μ.B.f = (pullback.snd μ.a v ≫ q) ≫ h := by
    rw [← μ.ov, ← Category.assoc, pullback.condition, Category.assoc, wv]
    exact (Category.assoc _ _ _).symm
  let g : pullback μ.a v ⟶ pullback μ.B.f h := pullback.lift (pullback.fst μ.a v) (pullback.snd μ.a v ≫ q) wg
  have ejg : j ≫ g = pullback.lift c₁ c₂ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hj]
  have : IsSeparated v := by dsimp only [v]; infer_instance
  have : IsSeparated (g ≫ pullback.fst μ.B.f h) := by rw [pullback.lift_fst]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g (pullback.fst μ.B.f h)
  have : IsClosedImmersion (j ≫ g) := by rw [ejg]; exact hc
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j g
  have : IsProper (pullback.snd μ.a v) := inferInstance
  have hc₂ := (universalPushforwardBaseChange_integral (Λ := Λ) j).comp (hpb.comp hΓ')
  rwa [hj] at hc₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open IntegralModel₂
namespace ModificationPointsBijective
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem gen_g {A : IntegralModel₂ O K} (y : A.Pt) : y.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := A.sq.lift_fst _ _ _
theorem mono_g (A : IntegralModel₂ O K) : Mono A.g := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  infer_instance
theorem modification_points_bijective {Λ : Type} [CommRing Λ]
    (hv : ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) [IsProper a] (h : a ≫ A.f = A'.f) (y : A.Pt) (x : Sp K ⟶ A'.G),
      x ≫ A'.g ≫ a = y.gen ≫ A.g → ∃! z : A'.Pt, z.gen = x ∧ z.map a h = y) (A : IntegralModel₂ O K) (μ : ModelModification Λ A) :
    Function.Bijective (fun y : μ.B.Pt => y.map μ.a μ.ov) := by
  have := mono_g A
  constructor
  · intro z₁ z₂ hz
    have hz' : z₁.map μ.a μ.ov = z₂.map μ.a μ.ov := hz
    have e : ∀ z : μ.B.Pt, (z.gen ≫ μ.d) ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ (z.map μ.a μ.ov).1 := by
      intro z; rw [Category.assoc, μ.w, ← Category.assoc, gen_g, Category.assoc]; rfl
    have hg : z₁.gen = z₂.gen := by
      have h1 := e z₁
      rw [hz', ← e z₂] at h1
      exact (cancel_mono μ.d).1 ((cancel_mono A.g).1 h1)
    obtain ⟨z, -, hu⟩ := hv μ.B A μ.a μ.ov (z₂.map μ.a μ.ov) z₂.gen
      (by rw [← Category.assoc, gen_g, gen_g, Category.assoc]; rfl)
    exact (hu z₁ ⟨hg, hz'⟩).trans (hu z₂ ⟨rfl, rfl⟩).symm
  · intro y
    obtain ⟨z, ⟨-, hz⟩, -⟩ := hv μ.B A μ.a μ.ov y (y.gen ≫ inv μ.d)
      (by rw [← μ.w, Category.assoc, IsIso.inv_hom_id_assoc])
    exact ⟨z, hz⟩
end ModificationPointsBijective
theorem mdB {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (a : ModelBasicProperties Λ l) : MdB Λ l := by
  intro O K _ _ _ _ _ hl hL
  obtain ⟨h1, h2, -, h4⟩ := a O K hl hL
  refine ⟨fun A hA => properBaseChange_of_quasiProjective hl A hA, fun A μ => ⟨properBaseChange_modification A μ, ModificationPointsBijective.modification_points_bijective h4 A μ, ?_⟩⟩
  have hc := (h2 μ.B A μ.a μ.d μ.w).1
  have hB := (h1 μ.B).2.2.2.1
  have hA := (h1 A).2.2.2.1
  have hu : ((DerivedArrowOver.u (Λ := Λ) μ.d).comp (A.φΨ Λ) (μ.B.g ≫ μ.a) 0 μ.w).IsPush :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)).comp hA _ _
  rw [← hc] at hu
  exact DerivedArrowOver.IsPush.of_comp _ _ hu hB
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModelSeparatedProperDense
open IntegralModel₂ MiddleDegreeVanishing
theorem sepOf {X Y : SmallScheme₂} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from f]
  infer_instance
theorem properOf {Z P Y B : SmallScheme₂} (ι : Z ⟶ P) [IsClosedImmersion ι] (q : P ⟶ Y) [IsSeparated q]
    [LocallyOfFiniteType q] (bm : B ⟶ P) [UniversallyClosed (bm ≫ q)] (hr : Set.range ι ⊆ Set.range bm) :
    IsProper (ι ≫ q) := by
  have : Surjective (pullback.fst ι bm) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := hr ⟨x, rfl⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨z, hz⟩
  have : UniversallyClosed (pullback.fst ι bm ≫ ι ≫ q) := by
    rw [pullback.condition_assoc]; infer_instance
  have : UniversallyClosed (ι ≫ q) := UniversallyClosed.of_comp_surjective (pullback.fst ι bm) _
  exact ⟨⟩
theorem denseOf {X Y Z : SmallScheme₂} (e : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] (hd : DenseRange (e ≫ j)) :
    DenseRange e := by
  refine dense_iff_inter_open.mpr fun U hU ⟨y, hy⟩ => ?_
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨x, hx⟩⟩ :=
    hd.inter_open_nonempty (j '' U) (j.isOpenEmbedding.isOpenMap U hU) ⟨j y, y, hy, rfl⟩
  refine ⟨u, hu, x, j.isOpenEmbedding.injective ?_⟩
  exact hx
theorem rangeSub {E B P : SmallScheme₂} (h : E ⟶ P) [QuasiCompact h] (k : E ⟶ B) (bm : B ⟶ P) (hk : k ≫ bm = h)
    (cl : IsClosed (Set.range bm)) : Set.range h.imageι ⊆ Set.range bm := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ closure (Set.range h.toImage) := by rw [h.toImage.denseRange.closure_range]; trivial
  refine closure_minimal ?_ cl (image_closure_subset_closure_image h.imageι.continuous ⟨x, hx, rfl⟩)
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨k y, ?_⟩
  rw [← Scheme.Hom.comp_apply, hk, ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
end ModelSeparatedProperDense
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ImageCorrespondence
open IntegralModel₂ MiddleDegreeVanishing ModelSeparatedProperDense
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem gOpen (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
omit [Trait O K] in
theorem genQc (A : IntegralModel₂ O K) : QuasiCompact A.g :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) A.sq.flip inferInstance
theorem mono_specMap_algebraMap : Mono (specMapOfRingHom₂ (algebraMap O K)) := by
  have := (inferInstance : Trait O K).op
  infer_instance
def genericFibreMap₂ {C A : IntegralModel₂ O K} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) : C.G ⟶ A.G :=
  A.sq.lift (C.g ≫ c) C.fG (by rw [Category.assoc, o]; exact C.sq.w)
omit [Trait O K] in
@[reassoc]
theorem genericFibreMap_comp_inclusion {C A : IntegralModel₂ O K} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) : genericFibreMap₂ c o ≫ A.g = C.g ≫ c :=
  IsPullback.lift_fst _ _ _ _
omit [Trait O K] in
@[reassoc]
theorem genericFibreMap_comp_structureMap {C A : IntegralModel₂ O K} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) : genericFibreMap₂ c o ≫ A.fG = C.fG :=
  IsPullback.lift_snd _ _ _ _
section
variable {A' A : IntegralModel₂ O K} {E : SmallScheme₂} (h : E ⟶ pullback A'.f A.f) (t : E ⟶ Sp K)
  (ht : h ≫ pullback.fst A'.f A.f ≫ A'.f = t ≫ specMapOfRingHom₂ (algebraMap O K))
abbrev imageStructureMap : h.image ⟶ Sp O := h.imageι ≫ pullback.fst A'.f A.f ≫ A'.f
omit [Trait O K] in
theorem qs_schemeTheoreticImage : IsQuasiCompactSeparated h.image := by
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst A'.f A.f)
  have := QuasiCompact.compactSpace_of_compactSpace h.imageι
  exact ⟨inferInstance, sepOf (imageStructureMap h)⟩
def eGen : E ⟶ pullback (imageStructureMap h) (specMapOfRingHom₂ (algebraMap O K)) :=
  pullback.lift h.toImage t (by rw [Scheme.Hom.toImage_imageι_assoc]; exact ht)
abbrev imageModel [QuasiCompact h] : IntegralModel₂ O K where
  M := h.image
  f := imageStructureMap h
  qs := qs_schemeTheoreticImage h
  lft := by infer_instance
  G := pullback (imageStructureMap h) (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := by
    refine Dense.mono ?_ h.toImage.denseRange
    rintro _ ⟨x, rfl⟩
    exact ⟨eGen h t ht x, by rw [← Scheme.Hom.comp_apply, eGen, pullback.lift_fst]⟩

variable [QuasiCompact h]
def imageFstLeg : (imageModel h t ht).M ⟶ A'.M := h.imageι ≫ pullback.fst A'.f A.f
def imageSndLeg : (imageModel h t ht).M ⟶ A.M := h.imageι ≫ pullback.snd A'.f A.f
omit [Trait O K] in
theorem imageFstLeg_comp : imageFstLeg h t ht ≫ A'.f = (imageModel h t ht).f := Category.assoc _ _ _
omit [Trait O K] in
theorem imageSndLeg_comp : imageSndLeg h t ht ≫ A.f = (imageModel h t ht).f := by
  simp only [imageSndLeg, imageModel, imageStructureMap, Category.assoc, pullback.condition]
omit [Trait O K] in
theorem imLift : pullback.lift (imageFstLeg h t ht) (imageSndLeg h t ht) ((imageFstLeg_comp h t ht).trans (imageSndLeg_comp h t ht).symm) = h.imageι :=
  pullback.hom_ext (by rw [pullback.lift_fst]; rfl) (by rw [pullback.lift_snd]; rfl)
omit [Trait O K] in
theorem imCl : IsClosedImmersion (pullback.lift (imageFstLeg h t ht) (imageSndLeg h t ht) ((imageFstLeg_comp h t ht).trans (imageSndLeg_comp h t ht).symm)) := by
  rw [imLift]; infer_instance
omit [Trait O K] in
theorem eGen_g : eGen h t ht ≫ (imageModel h t ht).g = h.toImage := pullback.lift_fst _ _ _
omit [Trait O K] in
theorem toImageModel_comp_structureMap : eGen h t ht ≫ (imageModel h t ht).fG = t := pullback.lift_snd _ _ _
theorem surjective_eGen {e₁ : E ⟶ A'.G} [IsFinite e₁] (he₁ : eGen h t ht ≫ genericFibreMap₂ _ (imageFstLeg_comp h t ht) = e₁) :
    Surjective (eGen h t ht) := by
  have := gOpen (imageModel h t ht)
  have : (imageModel h t ht).M.IsSeparated := (qs_schemeTheoreticImage h).sep
  have : (imageModel h t ht).G.IsSeparated := sepOf (imageModel h t ht).g
  have : IsFinite (eGen h t ht ≫ genericFibreMap₂ _ (imageFstLeg_comp h t ht)) := he₁ ▸ inferInstance
  have : UniversallyClosed (eGen h t ht) := UniversallyClosed.of_comp_of_isSeparated _ (genericFibreMap₂ _ (imageFstLeg_comp h t ht))
  have : IsDominant (eGen h t ht) :=
    ⟨denseOf _ (imageModel h t ht).g (by rw [eGen_g]; exact h.toImage.denseRange)⟩
  infer_instance
variable {B : SmallScheme₂} (bm : B ⟶ pullback A'.f A.f) [UniversallyClosed (bm ≫ pullback.fst A'.f A.f)]
  [UniversallyClosed (bm ≫ pullback.snd A'.f A.f)] (hr : Set.range h.imageι ⊆ Set.range bm)
  (e₁ : E ⟶ A'.G) (e₂ : E ⟶ A.G) [IsFinite e₁] [Etale e₁] [IsFinite e₂] [Etale e₂]
  (he₁ : eGen h t ht ≫ genericFibreMap₂ _ (imageFstLeg_comp h t ht) = e₁) (he₂ : eGen h t ht ≫ genericFibreMap₂ _ (imageSndLeg_comp h t ht) = e₂) (w : LocallyConstant E ℤ)
def imageWeightedCorrespondence : WeightedCorrespondence A' A where
  C := imageModel h t ht
  c₁ := imageFstLeg h t ht
  c₂ := imageSndLeg h t ht
  o₁ := imageFstLeg_comp h t ht
  o₂ := imageSndLeg_comp h t ht
  cl := imCl h t ht
  pr₁ := properOf h.imageι (pullback.fst A'.f A.f) bm hr
  pr₂ := properOf h.imageι (pullback.snd A'.f A.f) bm hr
  d₁ := genericFibreMap₂ _ (imageFstLeg_comp h t ht)
  d₂ := genericFibreMap₂ _ (imageSndLeg_comp h t ht)
  w₁ := genericFibreMap_comp_inclusion _ _
  w₂ := genericFibreMap_comp_inclusion _ _
  E := E
  e := eGen h t ht
  sur := surjective_eGen h t ht he₁
  fin₁ := he₁ ▸ inferInstance
  et₁ := he₁ ▸ inferInstance
  fin₂ := he₂ ▸ inferInstance
  et₂ := he₂ ▸ inferInstance
  w := w
end
theorem imgMain {A' A : IntegralModel₂ O K} {B E : SmallScheme₂} (a₁ : B ⟶ A'.M) (a₂ : B ⟶ A.M) [IsProper a₁] [IsProper a₂]
    (k : E ⟶ B) (e₁ : E ⟶ A'.G) (e₂ : E ⟶ A.G) [IsFinite e₁] [Etale e₁] [IsFinite e₂] [Etale e₂]
    (w : LocallyConstant E ℤ) (h₀ : a₁ ≫ A'.f = a₂ ≫ A.f) (h₁ : e₁ ≫ A'.g = k ≫ a₁) (h₂ : e₂ ≫ A.g = k ≫ a₂) :
    ∃ (γ : WeightedCorrespondence A' A) (ε : γ.E ≅ E), γ.e ≫ γ.d₁ = ε.hom ≫ e₁ ∧ γ.e ≫ γ.d₂ = ε.hom ≫ e₂ ∧
      (∀ x, γ.w x = w (ε.hom x)) ∧ ∀ z : γ.C.M, ∃ z' : B, a₁ z' = γ.c₁ z ∧ a₂ z' = γ.c₂ z := by
  have := genQc A'; have := mono_specMap_algebraMap (O := O) (K := K)
  obtain ⟨bm, hbf, hbs⟩ : ∃ bm : B ⟶ pullback A'.f A.f, bm ≫ pullback.fst _ _ = a₁ ∧ bm ≫ pullback.snd _ _ = a₂ :=
    ⟨_, pullback.lift_fst _ _ h₀, pullback.lift_snd _ _ h₀⟩
  obtain ⟨h, hk⟩ : ∃ h, k ≫ bm = h := ⟨_, rfl⟩
  have hf : h ≫ pullback.fst A'.f A.f = e₁ ≫ A'.g := by rw [← hk, Category.assoc, hbf, h₁]
  have hs : h ≫ pullback.snd A'.f A.f = e₂ ≫ A.g := by rw [← hk, Category.assoc, hbs, h₂]
  have : QuasiCompact h := by
    have : QuasiCompact (h ≫ pullback.fst A'.f A.f) := by rw [hf]; infer_instance
    exact QuasiCompact.of_comp h (pullback.fst A'.f A.f)
  have ht : h ≫ pullback.fst A'.f A.f ≫ A'.f = (e₁ ≫ A'.fG) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    simp only [Category.assoc]; rw [← A'.sq.w, reassoc_of% hf]
  have ht₂ : e₂ ≫ A.fG = e₁ ≫ A'.fG := by
    rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K))]; simp only [Category.assoc]
    rw [← A.sq.w, ← reassoc_of% hs, ← pullback.condition, reassoc_of% hf, A'.sq.w]
  have : UniversallyClosed (bm ≫ pullback.fst A'.f A.f) := by rw [hbf]; infer_instance
  have : UniversallyClosed (bm ≫ pullback.snd A'.f A.f) := by rw [hbs]; infer_instance
  have : UniversallyClosed bm := UniversallyClosed.of_comp_of_isSeparated bm (pullback.fst A'.f A.f)
  have hr := rangeSub h k bm hk bm.isClosedMap.isClosed_range
  have he₁ : eGen h _ ht ≫ genericFibreMap₂ _ (imageFstLeg_comp h _ ht) = e₁ := by
    refine A'.sq.hom_ext ?_ ?_
    · rw [Category.assoc, genericFibreMap_comp_inclusion, reassoc_of% (eGen_g h _ ht), imageFstLeg, Scheme.Hom.toImage_imageι_assoc, hf]
    · rw [Category.assoc, genericFibreMap_comp_structureMap, toImageModel_comp_structureMap]
  have he₂ : eGen h _ ht ≫ genericFibreMap₂ _ (imageSndLeg_comp h _ ht) = e₂ := by
    refine A.sq.hom_ext ?_ ?_
    · rw [Category.assoc, genericFibreMap_comp_inclusion, reassoc_of% (eGen_g h _ ht), imageSndLeg, Scheme.Hom.toImage_imageι_assoc, hs]
    · rw [Category.assoc, genericFibreMap_comp_structureMap, toImageModel_comp_structureMap, ht₂]
  refine ⟨imageWeightedCorrespondence h _ ht bm hr e₁ e₂ he₁ he₂ w, Iso.refl E, ?_, ?_, fun _ => rfl, ?_⟩
  · simpa [imageWeightedCorrespondence] using he₁
  · simpa [imageWeightedCorrespondence] using he₂
  · intro z
    obtain ⟨z', hz'⟩ := hr ⟨z, rfl⟩
    refine ⟨z', ?_, ?_⟩
    · rw [← hbf, Scheme.Hom.comp_apply]
      exact congrArg (pullback.fst A'.f A.f) hz'
    · rw [← hbs, Scheme.Hom.comp_apply]
      exact congrArg (pullback.snd A'.f A.f) hz'
end ImageCorrespondence
theorem imgEx (l : ℕ) : ImgEx l := fun _ _ _ _ _ _ _ _ _ _ _ _ _ a₁ a₂ _ _ k e₁ e₂ _ _ _ _ w => ImageCorrespondence.imgMain a₁ a₂ k e₁ e₂ w
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceGenericRelation
open IntegralModel₂ MiddleDegreeVanishing ImageCorrespondence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem dfGen {C A : IntegralModel₂ O K} {c : C.M ⟶ A.M} (o : c ≫ A.f = C.f) {d : C.G ⟶ A.G} (w : d ≫ A.g = C.g ≫ c) :
    d ≫ A.fG = C.fG := by
  have := mono_specMap_algebraMap (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, reassoc_of% w, o, C.sq.w]
theorem genMap {C A : IntegralModel₂ O K} {c : C.M ⟶ A.M} (o : c ≫ A.f = C.f) {d : C.G ⟶ A.G} (w : d ≫ A.g = C.g ≫ c)
    (z : C.Pt) : (z.map c o).gen = z.gen ≫ d := by
  refine A.sq.hom_ext ?_ ?_
  · rw [Category.assoc, w, Pt.gen, Pt.gen, IsPullback.lift_fst, IsPullback.lift_fst_assoc]
    rfl
  · rw [Category.assoc, dfGen o w, Pt.gen, Pt.gen, IsPullback.lift_snd, IsPullback.lift_snd]
omit [Trait O K] in
theorem cntSingle {α β : Type} [Finite α] (F : α → β) (b : β) :
    (∑ᶠ a : α, Finsupp.single (F a) (1 : ℤ)) b = Nat.card {a // F a = b} := by
  classical
  haveI := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finsupp.finset_sum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finsupp.single_apply]
omit [Trait O K] in
theorem cntOne {α : Type} [Finite α] : ∑ᶠ _ : α, (1 : ℤ) = Nat.card α := by
  haveI := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp

section
variable {M₁ M₂ C₀ N₁ N₂ : IntegralModel₂ O K} {c₁ : C₀.M ⟶ M₁.M} {c₂ : C₀.M ⟶ M₂.M} (o₁ : c₁ ≫ M₁.f = C₀.f)
  (o₂ : c₂ ≫ M₂.f = C₀.f) {d₁ : C₀.G ⟶ M₁.G} {d₂ : C₀.G ⟶ M₂.G} (w₁ : d₁ ≫ M₁.g = C₀.g ≫ c₁)
  (w₂ : d₂ ≫ M₂.g = C₀.g ≫ c₂) {m₁ : N₁.M ⟶ M₁.M} {m₂ : N₂.M ⟶ M₂.M} (v₁ : m₁ ≫ M₁.f = N₁.f)
  (v₂ : m₂ ≫ M₂.f = N₂.f) {dd₁ : N₁.G ⟶ M₁.G} {dd₂ : N₂.G ⟶ M₂.G} (u₁ : dd₁ ≫ M₁.g = N₁.g ≫ m₁)
  (u₂ : dd₂ ≫ M₂.g = N₂.g ≫ m₂) [IsIso dd₁] [IsIso dd₂] {E : SmallScheme₂} {f₁ : E ⟶ N₁.G} {f₂ : E ⟶ N₂.G}
  (ε : E ≅ C₀.G) (q₁ : f₁ ≫ dd₁ = ε.hom ≫ d₁) (q₂ : f₂ ≫ dd₂ = ε.hom ≫ d₂)
include o₂ w₂ v₂ u₂ q₂ in
theorem xOfPt (z : C₀.Pt) (y₂ : N₂.Pt) (hz : z.map c₂ o₂ = y₂.map m₂ v₂) : (z.gen ≫ ε.inv) ≫ f₂ = y₂.gen := by
  rw [← cancel_mono dd₂, Category.assoc, q₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← genMap o₂ w₂, hz, genMap v₂ u₂]
include o₁ w₁ v₁ u₁ q₁ in
theorem genIff (hi : Function.Injective (Pt.gen : M₁.Pt → _)) (z : C₀.Pt) (y₁ : N₁.Pt) :
    z.map c₁ o₁ = y₁.map m₁ v₁ ↔ (z.gen ≫ ε.inv) ≫ f₁ = y₁.gen := by
  rw [← hi.eq_iff, genMap o₁ w₁, genMap v₁ u₁]
  constructor
  · intro h
    rw [← cancel_mono dd₁]
    simp only [Category.assoc, q₁, Iso.inv_hom_id_assoc]
    exact h
  · intro h
    rw [← h]
    simp only [Category.assoc, q₁, Iso.inv_hom_id_assoc]
include w₂ u₂ q₂ in
theorem valHyp (y₂ : N₂.Pt) (x : Sp K ⟶ E) (hx : x ≫ f₂ = y₂.gen) :
    (x ≫ ε.hom) ≫ C₀.g ≫ c₂ = (y₂.map m₂ v₂).gen ≫ M₂.g := by
  rw [genMap v₂ u₂, Category.assoc, ← w₂, ← reassoc_of% q₂, reassoc_of% hx, Category.assoc]
include o₂ w₂ v₂ u₂ q₂ in
theorem finite_integralPoints_over (y₂ : N₂.Pt) (hC : Function.Injective (Pt.gen : C₀.Pt → _))
    (hf : {x : Sp K ⟶ E | x ≫ f₂ = y₂.gen}.Finite) : Finite {z : C₀.Pt // z.map c₂ o₂ = y₂.map m₂ v₂} := by
  haveI := hf.to_subtype
  refine Finite.of_injective (fun z => (⟨z.1.gen ≫ ε.inv, xOfPt o₂ w₂ v₂ u₂ ε q₂ z.1 y₂ z.2⟩ :
    {x : Sp K ⟶ E | x ≫ f₂ = y₂.gen})) fun z z' h => ?_
  have h' : z.1.gen ≫ ε.inv = z'.1.gen ≫ ε.inv := congrArg Subtype.val h
  exact Subtype.ext (hC (by simpa using h'))
include o₁ w₁ v₁ u₁ q₁ o₂ w₂ v₂ u₂ q₂ in
theorem coreEq (hi : Function.Injective (Pt.gen : M₁.Pt → _)) (hC : Function.Injective (Pt.gen : C₀.Pt → _))
    (hv : ∀ (y : M₂.Pt) (x : Sp K ⟶ C₀.G), x ≫ C₀.g ≫ c₂ = y.gen ≫ M₂.g → ∃! z : C₀.Pt, z.gen = x ∧ z.map c₂ o₂ = y)
    (y₁ : N₁.Pt) (y₂ : N₂.Pt) :
    Nat.card {z : {z : C₀.Pt // z.map c₂ o₂ = y₂.map m₂ v₂} // z.1.map c₁ o₁ = y₁.map m₁ v₁} =
      Nat.card {x : Sp K ⟶ E // x ≫ f₁ = y₁.gen ∧ x ≫ f₂ = y₂.gen} := by
  refine Nat.card_eq_of_bijective (fun z => ⟨z.1.1.gen ≫ ε.inv, (genIff o₁ w₁ v₁ u₁ ε q₁ hi z.1.1 y₁).1 z.2,
    xOfPt o₂ w₂ v₂ u₂ ε q₂ z.1.1 y₂ z.1.2⟩) ⟨fun z z' h => ?_, fun x => ?_⟩
  · have h' : z.1.1.gen ≫ ε.inv = z'.1.1.gen ≫ ε.inv := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (hC (by simpa using h')))
  · obtain ⟨z, ⟨hz, hz₂⟩, -⟩ := hv _ _ (valHyp w₂ v₂ u₂ ε q₂ y₂ x.1 x.2.2)
    refine ⟨⟨⟨z, hz₂⟩, (genIff o₁ w₁ v₁ u₁ ε q₁ hi z y₁).2 ?_⟩, ?_⟩
    · rw [hz]; simp only [Category.assoc, Iso.hom_inv_id_assoc]; exact x.2.1
    · exact Subtype.ext (by simp [hz])

include o₁ w₁ v₁ u₁ q₁ o₂ w₂ v₂ u₂ q₂ in
theorem relIff (hi : Function.Injective (Pt.gen : M₁.Pt → _))
    (hv : ∀ (y : M₂.Pt) (x : Sp K ⟶ C₀.G), x ≫ C₀.g ≫ c₂ = y.gen ≫ M₂.g → ∃! z : C₀.Pt, z.gen = x ∧ z.map c₂ o₂ = y)
    (y₁ : N₁.Pt) (y₂ : N₂.Pt) :
    (∃ z : C₀.Pt, z.map c₁ o₁ = y₁.map m₁ v₁ ∧ z.map c₂ o₂ = y₂.map m₂ v₂) ↔
      ∃ x : Sp K ⟶ E, x ≫ f₁ = y₁.gen ∧ x ≫ f₂ = y₂.gen := by
  constructor
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z.gen ≫ ε.inv, (genIff o₁ w₁ v₁ u₁ ε q₁ hi z y₁).1 h₁, xOfPt o₂ w₂ v₂ u₂ ε q₂ z y₂ h₂⟩
  · rintro ⟨x, h₁, h₂⟩
    obtain ⟨z, ⟨hz, hz₂⟩, -⟩ := hv _ _ (valHyp w₂ v₂ u₂ ε q₂ y₂ x h₂)
    refine ⟨z, (genIff o₁ w₁ v₁ u₁ ε q₁ hi z y₁).2 ?_, hz₂⟩
    rw [hz]; simp only [Category.assoc, Iso.hom_inv_id_assoc]; exact h₁
end
end CorrespondenceGenericRelation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceFlip
open IntegralModel₂ MiddleDegreeVanishing ImageCorrespondence CorrespondenceGenericRelation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem kh_eq_flip_hk {A' A : IntegralModel₂ O K} (G : WeightedCorrespondence A' A) : G.kh = G.flip.hk := rfl
theorem existsB {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A) :
    ∃ (B : SmallScheme₂) (a₁ : B ⟶ μ'.B.M) (a₂ : B ⟶ μ.B.M) (_ : IsProper a₁) (_ : IsProper a₂) (k : γ.C.G ⟶ B),
      a₁ ≫ μ'.B.f = a₂ ≫ μ.B.f ∧ (γ.d₁ ≫ inv μ'.d) ≫ μ'.B.g = k ≫ a₁ ∧ (γ.d₂ ≫ inv μ.d) ≫ μ.B.g = k ≫ a₂ := by
  have eqA : γ.C.g ≫ γ.c₁ = (γ.d₁ ≫ inv μ'.d ≫ μ'.B.g) ≫ μ'.a := by
    rw [Category.assoc, Category.assoc, ← μ'.w, IsIso.inv_hom_id_assoc, γ.w₁]
  let k₁ : γ.C.G ⟶ pullback γ.c₁ μ'.a := pullback.lift γ.C.g _ eqA
  have eqB : k₁ ≫ pullback.fst γ.c₁ μ'.a ≫ γ.c₂ = (γ.d₂ ≫ inv μ.d ≫ μ.B.g) ≫ μ.a := by
    rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ← μ.w, IsIso.inv_hom_id_assoc, γ.w₂]
  refine ⟨pullback (pullback.fst γ.c₁ μ'.a ≫ γ.c₂) μ.a,
    pullback.fst _ _ ≫ pullback.snd γ.c₁ μ'.a, pullback.snd _ _, inferInstance, inferInstance,
    pullback.lift k₁ _ eqB, ?_, ?_, ?_⟩
  · rw [← μ'.ov, ← μ.ov, Category.assoc, ← pullback.condition_assoc, γ.o₁, ← pullback.condition_assoc, Category.assoc,
      γ.o₂]
  · rw [pullback.lift_fst_assoc, pullback.lift_snd, Category.assoc]
  · rw [pullback.lift_snd, Category.assoc]
end CorrespondenceFlip
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing ImageCorrespondence CorrespondenceGenericRelation CorrespondenceFlip
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem exists_correspondence_on_modifications (a : ModelBasicProperties Λ l) (b : MdB Λ l) (i : ImgEx l) (p : GcPt l) : ForallTraits l fun O K _ _ _ _ =>
    ∀ (A' A : IntegralModel₂ O K) (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A), ∃ G : WeightedCorrespondence μ'.B μ.B,
    (∀ y' y, G.Rel y' y ↔ γ.Rel (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) ∧
    (∀ y, (G.hk (Finsupp.single y 1)).mapDomain (fun y => y.map μ'.a μ'.ov) = γ.hk (Finsupp.single (y.map μ.a μ.ov) 1)) ∧
    (∀ y, (G.kh (Finsupp.single y 1)).mapDomain (fun y => y.map μ.a μ.ov) = γ.kh (Finsupp.single (y.map μ'.a μ'.ov) 1)) ∧
    (∀ x, G.w x = 1) ∧ ∃ e : G.E ≅ γ.C.G, G.e ≫ G.d₁ ≫ μ'.d = e.hom ≫ γ.d₁ ∧ G.e ≫ G.d₂ ≫ μ.d = e.hom ≫ γ.d₂ := by
  intro O K _ _ _ _ _ hl hL A' A γ μ' μ
  have ha := a O K hl hL
  have gi : ∀ X : IntegralModel₂ O K, Function.Injective (Pt.gen : X.Pt → _) := fun X => (ha.1 X).2.2.2.2.2.2.1
  obtain ⟨B, a₁, a₂, _, _, k, h₀, h₁, h₂⟩ := existsB γ μ' μ
  obtain ⟨G, ε, he₁, he₂, hw, -⟩ := i O K hl hL μ'.B μ.B a₁ a₂ k (γ.d₁ ≫ inv μ'.d) (γ.d₂ ≫ inv μ.d) 1 h₀ h₁ h₂
  have q₁ : (G.e ≫ G.d₁) ≫ μ'.d = ε.hom ≫ γ.d₁ := by rw [he₁]; simp
  have q₂ : (G.e ≫ G.d₂) ≫ μ.d = ε.hom ≫ γ.d₂ := by rw [he₂]; simp
  have hw1 : ∀ x, G.w x = 1 := fun x => hw x
  have hP := p O K hl hL μ'.B μ.B G
  have hPf := p O K hl hL μ.B μ'.B G.flip
  have hv₂ : ∀ (y : A.Pt) (x : Sp K ⟶ γ.C.G), x ≫ γ.C.g ≫ γ.c₂ = y.gen ≫ A.g →
      ∃! z : γ.C.Pt, z.gen = x ∧ z.map γ.c₂ γ.o₂ = y := fun y x hx => ha.2.2.2 γ.C A γ.c₂ γ.o₂ y x hx
  have hv₁ : ∀ (y : A'.Pt) (x : Sp K ⟶ γ.C.G), x ≫ γ.C.g ≫ γ.c₁ = y.gen ≫ A'.g →
      ∃! z : γ.C.Pt, z.gen = x ∧ z.map γ.c₁ γ.o₁ = y := fun y x hx => ha.2.2.2 γ.C A' γ.c₁ γ.o₁ y x hx
  have bj' := ((b O K hl hL).2 A' μ').2.1
  have bj := ((b O K hl hL).2 A μ).2.1
  refine ⟨G, fun y' y => ?_, fun y => ?_, fun y' => ?_, hw1, ε, by simpa using q₁, by simpa using q₂⟩
  · rw [hP.2.2.2.2.1]
    exact (relIff γ.o₁ γ.o₂ γ.w₁ γ.w₂ μ'.ov μ.ov μ'.w μ.w ε q₁ q₂ (gi A') hv₂ y' y).symm
  · ext Y'
    obtain ⟨y', rfl⟩ := bj'.2 Y'
    rw [Finsupp.mapDomain_apply_of_injective bj'.1, hP.2.2.2.2.2.2 y' y]
    simp only [hw1]
    have : Finite {x : Sp K ⟶ G.E // x ≫ G.e ≫ G.d₁ = y'.gen ∧ x ≫ G.e ≫ G.d₂ = y.gen} := by
      haveI := (hP.2.2.2.2.2.1 y).1.to_subtype
      exact Finite.of_injective (fun x => (⟨x.1, x.2.2⟩ : {x : Sp K ⟶ G.E | x ≫ G.e ≫ G.d₂ = y.gen}))
        fun x x' h => Subtype.ext (Subtype.mk.inj h)
    rw [cntOne, ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
    haveI := finite_integralPoints_over γ.o₂ γ.w₂ μ.ov μ.w ε q₂ y (gi γ.C) (hP.2.2.2.2.2.1 y).1
    rw [cntSingle, coreEq γ.o₁ γ.o₂ γ.w₁ γ.w₂ μ'.ov μ.ov μ'.w μ.w ε q₁ q₂ (gi A') (gi γ.C) hv₂ y' y]
  · ext Y
    obtain ⟨y, rfl⟩ := bj.2 Y
    rw [Finsupp.mapDomain_apply_of_injective bj.1, kh_eq_flip_hk, hPf.2.2.2.2.2.2 y y']
    change ∑ᶠ x : {x : Sp K ⟶ G.E // x ≫ G.e ≫ G.d₂ = y.gen ∧ x ≫ G.e ≫ G.d₁ = y'.gen}, G.w (x.1 (closedPoint K)) = _
    simp only [hw1]
    have hfin : {x : Sp K ⟶ G.E | x ≫ G.e ≫ G.d₁ = y'.gen}.Finite := (hPf.2.2.2.2.2.1 y').1
    have : Finite {x : Sp K ⟶ G.E // x ≫ G.e ≫ G.d₂ = y.gen ∧ x ≫ G.e ≫ G.d₁ = y'.gen} := by
      haveI := hfin.to_subtype
      exact Finite.of_injective (fun x => (⟨x.1, x.2.2⟩ : {x : Sp K ⟶ G.E | x ≫ G.e ≫ G.d₁ = y'.gen}))
        fun x x' h => Subtype.ext (Subtype.mk.inj h)
    rw [cntOne, ModelCorrespondence.kh, Finsupp.linearCombination_single, one_smul]
    haveI := finite_integralPoints_over γ.o₁ γ.w₁ μ'.ov μ'.w ε q₁ y' (gi γ.C) hfin
    rw [cntSingle, coreEq γ.o₂ γ.o₁ γ.w₂ γ.w₁ μ.ov μ'.ov μ.w μ'.w ε q₂ q₁ (gi A) (gi γ.C) hv₁ y y']
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GraphCorrespondence
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem mapId {A : IntegralModel₂ O K} (y : A.Pt) (h : 𝟙 A.M ≫ A.f = A.f) : y.map (𝟙 A.M) h = y :=
  Subtype.ext (Category.comp_id _)
theorem graphFin {A' A : IntegralModel₂ O K} (p : Cov A' A) :
    IsFinite (pullback.lift p.π (𝟙 A'.M) (p.ov.trans (Category.id_comp A'.f).symm)) := by
  have : IsFinite (pullback.lift p.π (𝟙 A'.M) (p.ov.trans (Category.id_comp A'.f).symm) ≫ pullback.snd A.f A'.f) := by
    rw [pullback.lift_snd]; infer_instance
  exact IsFinite.of_comp _ (pullback.snd A.f A'.f)
def graph {A' A : IntegralModel₂ O K} (p : Cov A' A) : ModelCorrespondence A A' where
  C := A'
  c₁ := p.π
  c₂ := 𝟙 A'.M
  o₁ := p.ov
  o₂ := Category.id_comp _
  fin := graphFin p
  d₁ := p.d
  d₂ := 𝟙 A'.G
  w₁ := p.w
  w₂ := by simp
end GraphCorrespondence
variable (l : ℕ)
theorem exists_correspondence_of_cover : ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (p : Cov A' A), ∃ γ : ModelCorrespondence A A',
    (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) ∧
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) ∧
    ∃ e : γ.C.G ≅ A'.G, γ.d₁ = e.hom ≫ p.d ∧ γ.d₂ = e.hom := by
  intro O K _ _ _ _ _ _ _ A' A p
  refine ⟨GraphCorrespondence.graph p, fun y y' => ⟨?_, ?_⟩, fun y' => ?_, Iso.refl _, by simp [GraphCorrespondence.graph], by simp [GraphCorrespondence.graph]⟩
  · rintro ⟨z, h₁, h₂⟩
    have h₂' : z = y' := (GraphCorrespondence.mapId z _).symm.trans h₂
    subst h₂'
    exact h₁
  · intro h
    exact ⟨y', h, GraphCorrespondence.mapId y' _⟩
  · rw [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
    refine (finsum_eq_single _ ⟨y', GraphCorrespondence.mapId y' _⟩ fun z hz => ?_).trans rfl
    exact absurd (Subtype.ext (show z.1 = y' from (GraphCorrespondence.mapId z.1 _).symm.trans z.2)) hz
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem gcEx (a : ModelBasicProperties Λ l) (b : MdB Λ l) : GcEx Λ l := fun O K _ _ _ _ _ hl hL =>
  ⟨exists_correspondence_on_modifications Λ l a b (imgEx l) (gcPt a) O K hl hL, exists_correspondence_of_cover l O K hl hL, admissible_of_points a O K hl hL, hecke_flip_and_support a O K hl hL⟩
end NearbyCycles
end
end
