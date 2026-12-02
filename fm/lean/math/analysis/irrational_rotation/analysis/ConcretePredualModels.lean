import analysis.irrational_rotation.analysis.ConcretePredualComplete
import analysis.irrational_rotation.rotation.RotationHilbert
import analysis.irrational_rotation.product.ProductHilbert

namespace OAI

noncomputable section
namespace Invariant233

theorem Rotation.algebra_hasSeparablePredual (θ : ℝ) :
    HasSeparablePredual (Rotation.algebra θ) :=
  ConcretePredual.hasSeparablePredual _

theorem ProductModel.factor_hasSeparablePredual (θ : ℕ → ℝ) :
    HasSeparablePredual (ProductModel.factor θ) :=
  ConcretePredual.hasSeparablePredual _

end Invariant233

end

end OAI
