import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

def St_Union : Prop := ∀ (K : Type) [Field K] (d : ℕ), IsVariety d (Scheme.emptyTo (Spec (.of K))) ∧
  ∀ {Y Z : Scheme.{0}} (g : Y ⟶ Spec (.of K)) (h : Z ⟶ Spec (.of K)), IsVariety d g → IsVariety d h → IsVariety d (coprod.desc g h)

end MainClauses.ArithmeticGeometry.Proper
