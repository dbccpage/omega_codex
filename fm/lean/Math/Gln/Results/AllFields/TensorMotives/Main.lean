import Gln.Results.AllFields.Kunneth.FubiniIntegralVarieties
import Gln.Results.AllFields.Kunneth.Formula
import Gln.Results.AllFields.TensorMotives.Basic
import Gln.Results.AllFields.TensorMotives.GradedRing
import Gln.Results.AllFields.TensorMotives.Products
import Gln.Results.AllFields.TensorMotives.Examples
import Gln.Results.AllFields.TensorMotives.ProjectiveModifications
import Gln.Results.AllFields.TensorMotives.Monoidal
import Gln.Results.AllFields.TensorMotives.MonoidalRealisations
import Gln.Results.AllFields.TensorMotives.PoincareDuals
import Gln.Results.AllFields.TensorMotives.DirectSums
import Gln.Results.AllFields.TensorMotives.SmoothProperVarieties
import Gln.Results.AllFields.TensorMotives.CharacteristicPolynomials
import Gln.Results.AllFields.TensorMotives.AutomorphicSide

set_option autoImplicit false

open CategoryTheory Limits

namespace MainClauses.ArithmeticGeometry.Chow

open _root_.MainClauses.ArithmeticGeometry.Chow.Tensor in
theorem tensorResult : TensorResult := by
  have ku := kunneth span constant_one
  refine ⟨ku, fun k E _ _ => ?_⟩
  have K : TensorMotiveProperties k E := ⟨basic k E, ring k E, products k E ku, examples k E⟩
  obtain ⟨_, _, _, _, φ, Q, P⟩ := pinned K
  obtain ⟨bilinear, _, sign⟩ := symmetry K P
  obtain ⟨finite, sum⟩ := sums K P
  have := hasBinaryBiproducts_of_finite_biproducts (Motive k E)
  have D := duals K P
  have right (M : Motive k E) : Nonempty (HasRightDual M) := by
    obtain ⟨_, _, _, -, e, -⟩ := D M
    exact ⟨@HasRightDual.mk _ _ _ M _ e⟩
  let _ : RightRigidCategory (Motive k E) := @RightRigidCategory.mk _ _ _ fun M => (right M).some
  exact ⟨_, _, _, _, _, _, φ, Q, ⟨P.id, P.comp, P.add, P.complete, finite, bilinear, ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩, (twists K P).1, P.tensor, sign, D,
    (twists K P).2, sum.1, sum.2, functors K P⟩, ⟨proper K P (charts k E) D, reciprocity K (parts K P D)⟩⟩

end MainClauses.ArithmeticGeometry.Chow
