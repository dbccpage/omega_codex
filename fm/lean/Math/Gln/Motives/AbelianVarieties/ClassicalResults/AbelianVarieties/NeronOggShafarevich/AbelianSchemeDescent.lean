import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.QuasiCompactSeparatedFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianAbelianSchemeFaithfullyFlatDescent

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms

namespace Group

def origin {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] : Spec (.of R) ⟶ X.left :=
  (1 : Over.mk (𝟙 (Spec (.of R))) ⟶ X).left

theorem origin_comp {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] : origin X ≫ X.hom = 𝟙 _ :=
  Over.w (1 : Over.mk (𝟙 (Spec (.of R))) ⟶ X)

theorem origin_baseChange {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y]
    {pr : Y.left ⟶ X.left} (h : IsBaseChange f X Y pr) : Spec.map (CommRingCat.ofHom f) ≫ origin X = origin Y ≫ pr :=
  h.one_left (Over.mk (𝟙 _)) (Over.mk (𝟙 _)) (Spec.map (CommRingCat.ofHom f)) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem isBaseChange_of_origin {R K : Type} [CommRing R] [Field K] (f : R →+* K) (𝒳 : AbelianScheme R) (A : AbelianVariety K) (u : A.X.left ⟶ 𝒳.X.left)
    (hu : IsPullback u A.X.hom 𝒳.X.hom (Spec.map (CommRingCat.ofHom f))) (h : Spec.map (CommRingCat.ofHom f) ≫ origin 𝒳.X = origin A.X ≫ u) :
    IsBaseChange f 𝒳.X A.X u := by
  obtain ⟨B, b, hb, -⟩ := base_change.1 R K f 𝒳.X
  obtain ⟨φ, hφ⟩ := hb.exists_up A.X u hu.w
  have e : ∀ {T : Over (Spec (.of K))} (z : T ⟶ A.X), z.left ≫ u = (z ≫ φ).left ≫ b := fun z => by
    rw [← hφ]; exact (Category.assoc _ _ _).symm
  have h1 : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.X) ≫ φ = 1 := hb.hom_ext ((e _).symm.trans (h.symm.trans (origin_baseChange hb)))
  have : IsMonHom φ := ((law_spec K _).2.2 _ φ).2 fun t x y =>
    (to_bundle.1 K A).1.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one (to_bundle.1 K B).1 (law A.X) (law B.X) (homAsPoint φ)
      (congrArg (homAsPoint (T := Over.mk (𝟙 (Spec (.of K))))) h1) t x y
  refine ⟨hu, fun T x y x' y' hx hy => ?_⟩
  rw [e, MonObj.mul_comp]
  exact hb.mul T _ _ x' y' (hx.trans (e x)) (hy.trans (e y))

theorem fpqc (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (spA R S) := by
  obtain ⟨h₁, h₂⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R S))).2
    (by rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]; infer_instance)
  exact ⟨⟨h₂, h₁⟩, inferInstance⟩

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] {Y Z : Scheme.{0}} {w : Y ⟶ Z} {t : Y ⟶ Spec (.of S)}
  {s : Z ⟶ Spec (.of R)}

theorem smooth_of_isPullback (hw : IsPullback w t s (spA R S)) [h : Smooth t] : Smooth s :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) hw.flip (fpqc R S) h

theorem isProper_of_isPullback (hw : IsPullback w t s (spA R S)) [IsProper t] : IsProper s := by
  have h₁ := (quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat S s t w hw).2
  have h₂ : UniversallyClosed s := MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) hw.flip (fpqc R S) inferInstance
  have h₃ : LocallyOfFiniteType s := MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) hw.flip (fpqc R S) inferInstance
  exact {}

theorem isConnected_fibre (hw : IsPullback w t s (spA R S)) (h : ∀ y, _root_.IsConnected (t.base ⁻¹' {y})) (x : Spec (.of R)) :
    _root_.IsConnected (s.base ⁻¹' {x}) := by
  have : Surjective (spA R S) := (fpqc R S).1.1
  obtain ⟨y, rfl⟩ := (spA R S).surjective x
  have e := Scheme.image_preimage_eq_of_isPullback hw.flip {y}
  rw [Set.image_singleton] at e
  exact e ▸ (h y).image _ w.continuous.continuousOn
end

section
variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {Z B : Scheme.{0}} (s : Z ⟶ B)

theorem exists_lift [h : UniversallyClosed s] (a : Spec (.of K) ⟶ Z) (b : Spec (.of R) ⟶ B) (e : a ≫ s = spA R K ≫ b) :
    ∃ l : Spec (.of R) ⟶ Z, spA R K ≫ l = a ∧ l ≫ s = b := by
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨⟨l, h₁, h₂⟩⟩ := (h.1 { R := R, K := K, i₁ := a, i₂ := b, commSq := ⟨e⟩ }).exists_lift
  exact ⟨l, h₁, h₂⟩

theorem lift_ext [IsSeparated s] (l m : Spec (.of R) ⟶ Z) (e : spA R K ≫ l = spA R K ≫ m) (e' : l ≫ s = m ≫ s) : l = m :=
  congrArg CommSq.LiftStruct.l ((IsSeparated.valuativeCriterion s
    { R := R, K := K, i₁ := spA R K ≫ m, i₂ := m ≫ s, commSq := ⟨Category.assoc _ _ _⟩ }).elim ⟨l, e, e'⟩ ⟨m, rfl, rfl⟩)
end

theorem spA_comp (R S U : Type) [CommRing R] [CommRing S] [CommRing U] [Algebra R S] [Algebra S U] [Algebra R U] [IsScalarTower R S U] :
    spA S U ≫ spA R S = spA R U := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

end Group

open _root_.AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Group in
theorem group : LGroup := by
  intro R K _ _ _ _ _ _ D A A' 𝒜 q p Z s u w hq hp hu hw huw
  have h₁ : IsProper s := isProper_of_isPullback hw
  obtain ⟨e, he, hes⟩ := exists_lift (R := R) s (origin A.X ≫ u) (𝟙 _) (by
    rw [Category.assoc, hu.w, ← Category.assoc, origin_comp, Category.id_comp, Category.comp_id])
  have h₂ : origin 𝒜.X ≫ w = spA R D.R' ≫ e := by
    refine lift_ext (K := D.K') s _ _ ?_ ?_
    · rw [← Category.assoc, origin_baseChange hp, Category.assoc, ← huw, ← Category.assoc, ← origin_baseChange hq, Category.assoc, ← he,
        ← Category.assoc, ← Category.assoc, spA_comp, spA_comp]
    · rw [Category.assoc, hw.w, ← Category.assoc, origin_comp, Category.id_comp, Category.assoc, hes, Category.comp_id]
  obtain ⟨L, hL⟩ := RelativeGroupLaw.exists_one_eq_of_abelianSchemePropertyBundle_of_isPullback_of_faithfullyFlat D.R' s ⟨e, hes⟩ 𝒜.X.hom w hw
    (bundle_of 𝒜.X) (law 𝒜.X) h₂
  obtain ⟨a, b, c, -⟩ := of_bundle.2 R Z s L ⟨smooth_of_isPullback hw, h₁, isConnected_fibre hw (bundle_of 𝒜.X).connectedFibres, ⟨L⟩⟩
  let 𝒳 : AbelianScheme R := @AbelianScheme.mk R _ (Over.mk s) L.grpObjOverMk a b c
  have h₃ : @origin R _ 𝒳.X 𝒳.grp = e := (congrArg Subtype.val (L.overHomToSchemeHomOver_one (𝟙 _))).trans hL
  exact ⟨𝒳, u, isBaseChange_of_origin (algebraMap R K) 𝒳 A u hu ((congrArg (spA R K ≫ ·) h₃).trans he)⟩

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
