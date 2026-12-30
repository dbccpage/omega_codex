import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfFirstHypotheses
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.OfHodgeStructures
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.TraceField
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.ShimuraTaniyama
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.LocallyTrivialCharacter
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.DirectSummand
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Pigeonhole
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.HalfTwistSlopes

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Hodge

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem untwist_of_halfTwist (hF : MainClauses.AbelianCuspForms.Faltings) (h : HalfTwist ℓ) : Untwist ℓ :=
  have u8 : U8 ℓ := direct_summand_weight_one_of_baseChange (u1c ℓ)
  untwist_of_halfTwist_slopes (u4 u8) (u5 ℓ) (u6 ℓ) u8 (classicalTheorems_of_faltings hF) (halfTwist_slopes_of_halfTwist (u1b ℓ) (u5a ℓ) (u5b ℓ) (classicalTheorems_of_faltings hF) h)

theorem untwist_of_hodge (hF : MainClauses.AbelianCuspForms.Faltings) (h : ShtukaTheory.Abelian.Hodge ℓ) : Untwist ℓ :=
  u3 ℓ (direct_summand_weight_one_of_baseChange (u1c ℓ)) (classicalTheorems_of_faltings hF) h

theorem abelianVarieties_of_halfTwist (hF : MainClauses.AbelianCuspForms.Faltings) (h : HalfTwist 2)
    (hM : ∃ M : Moduli' 2, ∀ g, 0 < g → Curves.HasCurves' (M.family g)) :
    TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties₁ ⟨hF, untwist_of_halfTwist hF h, hM⟩

end AbelianMotives.ClassicalResults₂
