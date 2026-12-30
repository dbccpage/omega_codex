import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.FirstHypothesesShort
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.OfFaltings
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.EndomorphismKernel
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.BaseChange
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Main

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem classicalTheorems_of_faltings (hF : MainClauses.AbelianCuspForms.Faltings) : NumberFieldAbelianVarietyTheorems := abelian_inputs_of_faltings hF kernel rosati weilRestriction

theorem faltings_of_cited_theorems (h : NumberFieldAbelianVarietyTheorems) : MainClauses.AbelianCuspForms.Faltings := fun K _ _ A _ _ _ _ S =>
  ⟨(MainClauses.AbelianCuspForms.citedAbelianVarietyFacts_of_cited h K A).semisimple S, (MainClauses.AbelianCuspForms.citedAbelianVarietyFacts_of_cited h K A).tate S⟩

theorem Known₁.moduli_full (K : Known₁) : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves := Curves.moduli K.moduli

theorem Known₁.known' (K : Known₁) : Hodge.Known' := ⟨classicalTheorems_of_faltings K.faltings, K.untwist, K.moduli_full⟩

theorem abelianVarieties₁ (K : Known₁) : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  Hodge.abelianVarieties_of (Hodge.u1a 2) K.known'

end AbelianMotives.ClassicalResults₂
