import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry
open NeronModelInfra (SchemeHomOver)
noncomputable section
namespace IwahoriModel
def UniformisedPointPresentation : Prop := ∃ s : ℚ, s ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
  (i : IwahoriModel.SG.Lev c.D) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (t : UnitaryShimuraModels.AbS.Hom p.X o.X) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F)
  (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
  (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
  (d : o.X.Lie) (Dt : dp.V →ₗ[ℂ] d.V) (ex : d.V →+ o.X.P ℂ),
  UnitaryCusps.IsNeg Z → IwahoriModel.SG.IsLevelImageBy i p o t → UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e →
  (∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v)) →
  (∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) ∈ c.D.Λ) → (∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = z) →
  (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) →
  UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ → UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d t Dt → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
  ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K u = Dt (ℓ.symm (jR u))
end IwahoriModel
