import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

theorem overs : SchemeBaseChangeLaws → St_Chg → St_Rels → St_Exc → St_Inj → OverCategoriesStatement := fun B C R exc inj k ℓ hℓ => by
  refine ⟨excisionOverField_of_steps B C R exc k ℓ, fun f d π W V hf sm md i n => ?_⟩
  have := Over.qs hf
  have : SmoothOfRelativeDimension d (pullback.snd _ _ : fibre f ⟶ Sp CharactersWithLocalConditions.Qb) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (IsPullback.of_hasPullback _ _) sm
  exact (Over.transfer C ℓ _ _ _ ((R k ℓ).preimage (f := f) π rfl V).1 i n).1 fun m =>
    inj (ZMod (ℓ ^ (m + 1))) CharactersWithLocalConditions.Qb (Nat.cast_ne_zero.2 hℓ.out.ne_zero) _ d _ _ (B.modif f d π W md) _ i

end MainClauses.ArithmeticGeometry.Mixed
