import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricSteps
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory NeronModelInfra GoodReductionJacobian

theorem isMonHom_of_points {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y : C} [GrpObj X] [GrpObj Y] (φ : X ⟶ Y)
    (h : ∀ (T : C) (x y : T ⟶ X), (x * y) ≫ φ = (x ≫ φ) * (y ≫ φ)) : IsMonHom φ where
  one_hom := by
    have h1 := h (𝟙_ C) 1 1
    rw [_root_.mul_one] at h1
    rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact (mul_eq_left.1 h1.symm)
  mul_hom := by
    rw [MonObj.mul_eq_mul, h, MonObj.mul_eq_mul, MonObj.comp_mul]
    simp

section
variable {R : Type} [CommRing R] {T X : Over (Spec (.of R))}
theorem toPt_injective : Function.Injective (homAsPoint : (T ⟶ X) → _) := fun _ _ h => Over.OverMorphism.ext (congrArg Subtype.val h)
theorem toPt_surjective : Function.Surjective (homAsPoint : (T ⟶ X) → _) := fun x => ⟨Over.homMk x.1 x.2, rfl⟩
variable [GrpObj X]
theorem toPt_mul (x y : T ⟶ X) : homAsPoint (x * y) = (law X).mul T.hom (homAsPoint x) (homAsPoint y) := rfl
theorem toPt_one : homAsPoint (1 : T ⟶ X) = (law X).one T.hom := rfl
theorem toPt_inv (x : T ⟶ X) : homAsPoint x⁻¹ = (law X).inv T.hom (homAsPoint x) := rfl
theorem toPt_pow (x : T ⟶ X) (n : ℕ) : homAsPoint (x ^ n) = (law X).nsmul T.hom n (homAsPoint x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, toPt_mul, ih]; rfl
end

theorem law_spec : St_law := by
  intro R _ X _
  refine ⟨fun T => ⟨⟨toPt_injective, toPt_surjective⟩, toPt_one, fun x => ⟨toPt_inv x, toPt_pow x, toPt_mul x⟩⟩, fun hc T t x y => ?_, fun Y _ φ => ⟨fun hφ T t x y => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := toPt_surjective (T := Over.mk t) x
    obtain ⟨b, rfl⟩ := toPt_surjective (T := Over.mk t) y
    exact congrArg (homAsPoint (T := Over.mk t)) (mul_comm a b)
  · obtain ⟨a, rfl⟩ := toPt_surjective (T := Over.mk t) x
    obtain ⟨b, rfl⟩ := toPt_surjective (T := Over.mk t) y
    exact congrArg (homAsPoint (T := Over.mk t)) (MonObj.mul_comp a b φ)
  · exact isMonHom_of_points φ fun T x y => toPt_injective (h T.hom (homAsPoint x) (homAsPoint y))

theorem AbelianVariety.smooth {K : Type} [Field K] (A : AbelianVariety K) : Smooth A.X.hom := @smooth_of_grpObj K _ _ A.X.hom _ A.grp _

theorem bundle_of {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] [IsProper X.hom] [Smooth X.hom] [GeometricallyIntegral X.hom] : AbelianSchemePropertyBundle R X.hom where
  smooth := inferInstance
  proper := inferInstance
  connectedFibres s := (X.hom.isIrreducible_preimage X.hom.isOpenMap isIrreducible_singleton).isConnected
  hasGroupLaw := ⟨law X⟩

theorem to_bundle : St_to_bundle := by
  refine ⟨fun K _ A => ?_, fun R _ 𝒜 => bundle_of 𝒜.X⟩
  have := A.smooth
  refine ⟨bundle_of A.X, (law_spec K A.X).2.1 (isCommMonObj_of_isProper_of_geometricallyIntegral A.X), fun φ => ?_, fun g hg s => ?_⟩
  · unfold AbelianVariety.deg RelativeGroupLaw.endDegree
    congr
  · exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq A.X.hom g s ((bundle_of A.X).connectedFibres s).nonempty

theorem law_grpObjOverMk {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) : @law R _ (Over.mk f) L.grpObjOverMk = L := by
  have h1 : @RelativeGroupLaw.mul _ _ _ _ (@law R _ (Over.mk f) L.grpObjOverMk) = @L.mul := by
    funext T t x y; exact L.overHomToSchemeHomOver_mul t _ _
  have h2 : @RelativeGroupLaw.one _ _ _ _ (@law R _ (Over.mk f) L.grpObjOverMk) = @L.one := by
    funext T t; exact L.overHomToSchemeHomOver_one t
  have h3 : @RelativeGroupLaw.inv _ _ _ _ (@law R _ (Over.mk f) L.grpObjOverMk) = @L.inv := by
    funext T t x; exact L.overHomToSchemeHomOver_inv t _
  generalize @law R _ (Over.mk f) L.grpObjOverMk = M at h1 h2 h3
  cases M; cases L
  cases h1; cases h2; cases h3
  rfl

theorem of_bundle : St_of_bundle :=
  ⟨fun _ _ _ _ L h => ⟨h.proper, h.geometricallyIntegral, law_grpObjOverMk L⟩,
    fun _ _ _ _ L h => ⟨h.proper, h.smooth, h.geometricallyIntegral_of_commRing, law_grpObjOverMk L⟩⟩

theorem dimension : St_dimension := by
  intro K _ A
  have := A.smooth
  have : Nonempty A.X.left := ⟨((bundle_of A.X).connectedFibres (IsLocalRing.closedPoint K)).nonempty.some⟩
  have key : ∀ g, SmoothOfRelativeDimension g A.X.hom → topologicalKrullDim A.X.left = g := fun g _ =>
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le A.X.hom g) (SmoothOfRelativeDimension.le_topologicalKrullDim A.X.hom g)
  obtain ⟨g, hg⟩ := (law A.X).exists_smoothOfRelativeDimension_of_smooth
  exact ⟨g, hg, key g hg, fun g' hg' => by exact_mod_cast (key g' hg').symm.trans (key g hg)⟩

end MainClauses.AbelianCuspForms
