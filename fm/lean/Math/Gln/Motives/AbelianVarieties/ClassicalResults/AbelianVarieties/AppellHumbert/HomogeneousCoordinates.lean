import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisPullback

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂.Lift
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_lift {S : CommRingCat.{0}} {Y : Scheme.{0}} (y : Spec S ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ y ⁻¹ᵁ U) :
    ∃ y' : Spec S ⟶ U, y' ≫ U.ι = y ∧ y' ≫ U.toSpecΓ = Spec.map (y.appLE U ⊤ h ≫ (Scheme.ΓSpecIso S).hom) := by
  refine ⟨(Spec S).topIso.inv ≫ y.resLE U ⊤ h, by simp, ?_⟩
  rw [Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_appLE, Spec.map_comp, SpecMap_ΓSpecIso_hom,
    Scheme.Opens.toSpecΓ_top]
  simp

theorem isCoords (h1 : StLine) {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (.of R)} {𝓛 : A.Modules} {N : ℕ}
    (P : ProjPresentation 𝓛 f N) {x : CPt A} {ε : SectionEvaluation₂ 𝓛} (hε : IsEv x 𝓛 ε) :
    VersalFamily.IsCoords (x ≫ P.toProj) fun i => ε ⊤ (P.σ i) := by
  have hcov := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R) (ProjSpace.irrelevant_le_span_X R N)
  have hx : (x ≫ P.toProj) default ∈
      (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)) := by
    rw [hcov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  set D := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) with hD
  have hy : ⊤ ≤ (x ≫ P.toProj) ⁻¹ᵁ D := fun p _ => by
    rw [Subsingleton.elim p default]; exact hi
  have hxW : In x (P.toProj ⁻¹ᵁ D) := hy
  have hres (s : Γ(𝓛, ⊤)) := hε.res ⊤ (P.toProj ⁻¹ᵁ D) le_top s hxW
  have hfr : IsFrameOn (𝓛.presheaf.map (homOfLE (le_top : P.toProj ⁻¹ᵁ D ≤ ⊤)).op (P.σ i) : Γ(𝓛, P.toProj ⁻¹ᵁ D))
      (P.toProj ⁻¹ᵁ D) := by
    intro W hW _
    have := P.frame i W hW
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hne := h1.frame_ne hfr hxW hε
  rw [hres] at hne
  obtain ⟨y', hy1, hy2⟩ := exists_lift (x ≫ P.toProj) D hy
  refine ⟨i, (Proj.awayToSection _ (MvPolynomial.X i) ≫ (x ≫ P.toProj).appLE D ⊤ hy ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom,
    ?_, hne.isUnit, fun j => ?_⟩
  · rw [VersalFamily.sp, CommRingCat.ofHom_hom, Spec.map_comp, ← hy2, Proj.awayι, Category.assoc, Category.assoc]
    rw [← Category.assoc (Scheme.Opens.toSpecΓ D)]
    change _ = y' ≫ Proj.basicOpenToSpec _ _ ≫ _
    rw [← Proj.basicOpenIsoSpec_hom _ _ (ProjSpace.X_mem_one R N i) one_pos, Iso.hom_inv_id_assoc, hy1]
  · have := congrArg (ε (P.toProj ⁻¹ᵁ D)) (P.app_ratio_smul i j)
    rw [hε.smul, hres, hres, val, dif_pos hxW] at this
    rw [Scheme.Hom.comp_appLE]
    exact this

theorem basis_fibre {g N : ℕ} {R k : Type} [CommRing R] [Field k] (X : VersalFamily.Framed g N R) {φ : R →+* k}
    (F : VersalFamily.Fibre (VersalFamily.toAbelianScheme X) φ) :
    IsSectionBasisOn F.B.X.hom (F.pull X.pol) ⊤ fun i => pullbackLocalSection F.pr (X.frame.σ i) :=
  (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero X.L X.bundle X.pol
    X.pol_isInvertible X.pol_veryAmple).2.2.1 X.frame.σ X.frame_basis k φ _ _ F.pr F.isBase.isPullback

end AbelianMotives.ClassicalResults₂.AppellHumbert₂.Lift
