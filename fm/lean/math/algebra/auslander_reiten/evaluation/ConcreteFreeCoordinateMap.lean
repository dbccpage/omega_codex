import algebra.auslander_reiten.evaluation.ConcreteBetaTransfer
import algebra.auslander_reiten.ext.ExternalEvaluatedFreeCoordinate
import algebra.auslander_reiten.homology.CoefficientComplexValues
import algebra.auslander_reiten.tensor.ExternalTensorScalarPure

namespace OAI

noncomputable section
namespace ArExplicit.T
open CategoryTheory
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] [CharP k 2] (q : k) (hq : 1+q ≠ 0)

theorem evaluatedFreeCoordinate_eq :
    evaluatedFreeCoordinate q hq =
      (simpleOrdinaryBarIso q).hom.f 0 ≫ (simpleCoefficientComplexIso q).hom.f 0 ≫
        ExternalBalanced.totalFreeEvaluation k (T k q) (T k q)
          (Resolution.Simple q) (Resolution.Simple q)
          (Resolution.simpleCoordinateEquiv q hq) (Resolution.simpleCoordinateEquiv q hq) := by
  rw [evaluatedFreeCoordinate, simpleNativeBarIso_hom_f]
  erw [Category.assoc, Category.assoc]

end ArExplicit.T

end

end OAI
