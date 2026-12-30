import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Moduli
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfTransfers

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem Known₂'.known₁ (K : Known₂') : Known₁ := known₁_of versalFamilyProperties_holds siegelBaseProperties_holds SiegelFamily.siegelFamily_member_holds (Cv.curvesHead 2) HalfTwist₂.halfTwist K

theorem Known₂.known₁ (K : Known₂) : Known₁ := (K.one VersalFamily.nonempty_witness).known₁

theorem abelianVarieties₂' (K : Known₂') : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties₁ K.known₁

theorem abelianVarieties₂ (K : Known₂) : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties₁ K.known₁

theorem theorem1_of_transfers₂ (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (K : Known₂) : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields :=
  theorem1_of_transfers t K.known₁

end AbelianMotives.ClassicalResults₂
