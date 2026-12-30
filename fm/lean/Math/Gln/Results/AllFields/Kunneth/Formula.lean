import Gln.Results.AllFields.Kunneth.Fubini
import Gln.Results.AllFields.Kunneth.CrossProductIntegrals

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct pullTotal integral cupTotal Tot.int

open Kun Tot in
theorem kunneth (span : St_span) (one : St_one) : Kunneth := by
  intro ℓ _ d e W X Y f g a b sq
  refine ⟨fun hf hg => ⟨?_, span ℓ d e W X Y f g a b sq ⟨hf.1, hf.isProper⟩ ⟨hg.1, hg.isProper⟩⟩, fun hf hg => ⟨pure sq hf hg, fun h => fubini h one sq hf hg⟩⟩
  obtain ⟨h⟩ := Leaves.hyper CharactersWithLocalConditions.Qb ℓ GradedCompositionPairing.cast_ne
  have pf := GradedCompositionPairing.isPure hf
  have pg := GradedCompositionPairing.isPure hg
  exact injective _ (fun x' => int d h f ∘ₗ (cupTotal ℓ X).flip x') (fun y' => int e h g ∘ₗ (cupTotal ℓ Y).flip y')
    (fun x' y' => int (d + e) h (a ≫ f) ∘ₗ (cupTotal ℓ W).flip (cupTotal ℓ W (pullTotal ℓ b y') (pullTotal ℓ a x'))) (perfect h hf).1 (perfect h hg).1
    fun x' y' x y => int_pair pf pg (fubini h one sq pf pg) x y x' y'

end MainClauses.ArithmeticGeometry.Chow.Tensor
