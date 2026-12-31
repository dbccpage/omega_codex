import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.SelfDualMeasure

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem j_measure : J_measure := fun x ψ good =>
  have pos := (HaarMeasureProducts.selfDualVolume_pos₂ (v := x.v) good.1 good.2).le
  ⟨HaarMeasureProducts.isSelfDual (v := x.v) good.1 good.2, fun j f => by
    rw [mul_one]
    exact (congrArg _ (HaarMeasureProducts.column (v := x.v) j f)).trans (HaarMeasureProducts.integral_vec (v := x.v) pos j f).symm, HaarMeasureProducts.hat_eq (v := x.v) pos⟩

end LocalLanglandsTheory
