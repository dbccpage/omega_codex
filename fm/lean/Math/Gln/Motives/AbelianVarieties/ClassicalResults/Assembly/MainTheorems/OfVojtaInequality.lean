import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfSecondHypotheses
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.GaloisOfVojtaInequality

namespace AbelianMotives.ClassicalResults₂.MainTheorems₄.OfGauss
open ShtukaTheory.Abelian

theorem known₂ (h : CanonicalLiftHeight.GaussLog) : Known₂ := ⟨PeriodTheorem.faltings, PeriodTheorem.masserWustholz, CanonicalLiftHeight.canonicalLifts_of_gauss h⟩

theorem abelianVarieties (h : CanonicalLiftHeight.GaussLog) : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion := abelianVarieties₂ (known₂ h)

theorem theoremB (h : CanonicalLiftHeight.GaussLog) : TheoremB 2 := (abelianVarieties h).1

theorem theorem1_of_transfers (h : CanonicalLiftHeight.GaussLog) (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields := theorem1_of_transfers₂ t (known₂ h)

end AbelianMotives.ClassicalResults₂.MainTheorems₄.OfGauss
