import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationPullbackLineBundle

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Real Classical

theorem cube : StCube := by
  intro g X 𝓛 h
  obtain ⟨j⟩ := RelativeGroupLaw.nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2
    ℂ X.f X.L X.comm X.bundle 𝓛 h 2
  have j' : pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ (pb (negMor X.f X.L) 𝓛).tensorPow 1 := j
  exact ⟨j' ≪≫ whiskerLeftIso _ (tensorPowOneIso _)⟩

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
