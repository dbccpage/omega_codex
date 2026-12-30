import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfVojtaInequality
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Main

namespace AbelianMotives.ClassicalResults₂.MainTheorems₄
open ShtukaTheory.Abelian

theorem known₂ : Known₂ := OfGauss.known₂ CanonicalLiftHeight.gaussLog

theorem abelianVarieties : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion := abelianVarieties₂ known₂

theorem abelian_main_theorem_ell_two : TheoremB 2 := abelianVarieties.1

theorem theorem1_of_transfers (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields := theorem1_of_transfers₂ t known₂

end AbelianMotives.ClassicalResults₂.MainTheorems₄
