import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.TensorKernelExistenceStatement
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements
def TensorKernelExists : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (i : ℕ),
  (∀ u ∈ z.coeff.support, ∀ a b, c * (z.coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E) → ∃ K, IsKernelOfTensorOperator D c z i K
end PhiModuleTheory.TensorKernelExistenceStatement
end
end
section

open NumberField
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.TensorKernelHeckeStatement
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements
def TensorKernelHecke : Prop := ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (i : ℕ) K,
  z ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).hecke →
  (∀ a : IxU Rank.r, ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (PhiModuleTheory.LocalFactorProjections.prV F (F.Pt.t a : F.Lc.G (2 * Rank.r))) * z -
    z * ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (PhiModuleTheory.LocalFactorProjections.prV F (F.Pt.t a : F.Lc.G (2 * Rank.r))) ∈
      (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal) →
  IsKernelOfTensorOperator D c z i K → IsCommutingHeckeKernel F.Pt (D.V.q i) K
end PhiModuleTheory.TensorKernelHeckeStatement
end
end
