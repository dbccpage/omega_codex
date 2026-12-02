import algebraic_geometry.abelian_moduli.hilbert_construction.quasicoherent.Cokernels
import algebraic_geometry.abelian_moduli.hilbert_construction.quasicoherent.Coproducts
import algebraic_geometry.abelian_moduli.hilbert_construction.quasicoherent.Kernels
import algebraic_geometry.abelian_moduli.hilbert_construction.module.QuasicoherenceLocality
import algebraic_geometry.abelian_moduli.hilbert_construction.RestrictionGeneratingSections
import algebraic_geometry.abelian_moduli.hilbert_construction.finite.TypeFromAffineSections
import algebraic_geometry.abelian_moduli.hilbert_construction.affine.QuasicoherentFiniteTypeSections
import algebraic_geometry.abelian_moduli.hilbert_construction.affine.FiniteGeneratingSections
import number_theory.padic_hodge.geometric_comparison.integral_affine.FirstThreeCoherence
import number_theory.padic_hodge.geometric_comparison.integral.FormsOpenRestriction
import number_theory.padic_hodge.geometric_comparison.smooth.IntegralSections
import number_theory.padic_hodge.geometric_comparison.RelativeSectionCoefficients
import number_theory.padic_hodge.integral_comparison.affine_open.SectionBase
import number_theory.padic_hodge.integral_comparison.affine_open.ModuleGenerators
import number_theory.padic_hodge.integral_comparison.module.FiniteTypeIso

/-! # Three Form Coherence -/

namespace OAI.NumberTheory.PadicHodge.GeometricComparison.IntegralFirst.ThreeFormCoherence.IntegralFirstThreeFormCoherence

noncomputable section

/-! The native integral first three form modules on a smooth scheme are coherent. -/

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite

variable (R : Type) [CommRing R] (X : Over (Spec (CommRingCat.of R))) [Smooth X.hom]

abbrev chartRing (U : X.left.affineOpens) : CommAlgCat R :=
  (AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.sectionAlgebras R X).obj (op U.val)

abbrev chartModel (U : X.left.affineOpens) : Over (Spec (CommRingCat.of R)) :=
  RelativeSectionCoefficients.AffineCoordinates.relativeSpecModel R (chartRing R X U)

local instance chart_open (U : X.left.affineOpens) :
    IsOpenImmersion (X := (chartModel R X U).left) (Y := X.left) U.property.fromSpec :=
  U.property.isOpenImmersion_fromSpec

local instance affine_open (U : X.left.affineOpens) : IsOpenImmersion U.property.fromSpec :=
  U.property.isOpenImmersion_fromSpec

omit [Smooth X.hom] in
theorem chart_over (U : X.left.affineOpens) : U.property.fromSpec ≫ X.hom = (chartModel R X U).hom := by
  rw [RelativeSectionCoefficients.RelativeSpecMaps.structure_eq]
  exact IntegralComparison.AffineOpen.SectionBase.overBase R X U.val U.property

def chartIso (U : X.left.affineOpens) (n : ℕ) :
    Integral.FormsModules.IntegralFormsModules.sheaf R (chartModel R X U) n ≅
      (Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.property.fromSpec :=
  Integral.FormsOpenRestriction.IntegralFormsOpenRestriction.iso (chartModel R X U) X U.property.fromSpec (chart_over R X U) n

omit [Smooth X.hom] in
theorem chart_quasicoherent (U : X.left.affineOpens) (n : ℕ) (hn : n ≤ 2) :
    ((Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.property.fromSpec).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent _).prop_of_iso (chartIso R X U n)
    (IntegralAffine.FirstThreeCoherence.IntegralAffineFirstThreeCoherence.quasicoherent R (chartRing R X U) n hn)

theorem chart_finiteType (U : X.left.affineOpens) (n : ℕ) (hn : n ≤ 2) :
    ((Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.property.fromSpec).IsFiniteType := by
  let : Algebra.Smooth R (chartRing R X U) := GeometricComparison.Smooth.IntegralSections.SmoothIntegralSections.algebra_smooth R X U.val U.property
  have hfinite : (Integral.FormsModules.IntegralFormsModules.sheaf R (chartModel R X U) n).IsFiniteType :=
    IntegralAffine.FirstThreeCoherence.IntegralAffineFirstThreeCoherence.finiteType R (chartRing R X U) n hn
  exact @IntegralComparison.Module.FiniteTypeIso.finiteType (chartModel R X U).left _ _ (chartIso R X U n) hfinite

omit [Smooth X.hom] in
theorem cover : (Opens.grothendieckTopology X.left).CoversTop (fun U : X.left.affineOpens => U.val) := by
  rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, iSup_affineOpens_eq_top X.left]

omit [Smooth X.hom] in
theorem open_quasicoherent (U : X.left.affineOpens) (n : ℕ) (hn : n ≤ 2) :
    ((Integral.FormsModules.IntegralFormsModules.sheaf R X n).over U.val).IsQuasicoherent := by
  let : IsAffine U.val.toScheme := U.property
  let := chart_quasicoherent R X U n hn
  let := IntegralComparison.AffineOpen.ModuleGenerators.quasicoherent (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val U.property
  exact AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.QuasicoherenceLocality.module_over_quasicoherent_of_affine_restriction (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val

omit [Smooth X.hom] in
theorem quasicoherent (n : ℕ) (hn : n ≤ 2) : (Integral.FormsModules.IntegralFormsModules.sheaf R X n).IsQuasicoherent :=
  @SheafOfModules.IsQuasicoherent.of_coversTop _ _ _ _ _ _ _ _ (Integral.FormsModules.IntegralFormsModules.sheaf R X n) _
    (fun U : X.left.affineOpens => U.val) (cover R X) (fun U => open_quasicoherent R X U n hn)

theorem open_generators (U : X.left.affineOpens) (n : ℕ) (hn : n ≤ 2) :
    ∃ G : ((Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.val.ι).GeneratingSections, G.IsFiniteType := by
  let := chart_quasicoherent R X U n hn
  let := chart_finiteType R X U n hn
  let M := (Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.property.fromSpec
  let : Module.Finite Γ((Spec Γ(X.left, U.val)), ⊤) Γ(M, ⊤) :=
    AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentFiniteTypeSections.affine_quasicoherent_finiteType_sections_finite M
  obtain ⟨G, hG⟩ := AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.FiniteGeneratingSections.affine_exists_finite_generatingSections
    ((Integral.FormsModules.IntegralFormsModules.sheaf R X n).restrict U.property.fromSpec)
  let : G.IsFiniteType := hG
  exact ⟨IntegralComparison.AffineOpen.ModuleGenerators.generatingSections (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val U.property G,
    IntegralComparison.AffineOpen.ModuleGenerators.generatingSections_finite (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val U.property G⟩

theorem finiteType (n : ℕ) (hn : n ≤ 2) : (Integral.FormsModules.IntegralFormsModules.sheaf R X n).IsFiniteType := by
  choose G hG using fun U => open_generators R X U n hn
  let q : (Integral.FormsModules.IntegralFormsModules.sheaf R X n).LocalGeneratorsData :=
    { I := X.left.affineOpens
      X := fun U => U.val
      coversTop := cover R X
      generators := fun U => AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictionGeneratingSections.generatingSectionsOverOfRestrict
        (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val (G U) }
  have hq : q.IsFiniteType := by
    constructor
    intro U
    let : (G U).IsFiniteType := hG U
    exact AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictionGeneratingSections.generatingSectionsOverOfRestrict_isFiniteType
      (Integral.FormsModules.IntegralFormsModules.sheaf R X n) U.val (G U)
  exact ⟨⟨q, hq⟩⟩

end

end OAI.NumberTheory.PadicHodge.GeometricComparison.IntegralFirst.ThreeFormCoherence.IntegralFirstThreeFormCoherence
