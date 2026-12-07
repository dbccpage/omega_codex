import OaiMub_Certificate_Comparison
import OaiMub_MixedData_Main
import OaiMub_MixedSemantics_Canonical296
import OaiMub_MixedSemantics_Canonical299
import OaiMub_MixedSemantics_Canonical300
import OaiMub_MixedSemantics_Canonical301
import OaiMub_MixedSemantics_Canonical302
import OaiMub_MixedSemantics_Canonical303
import OaiMub_MixedSemantics_Canonical304
import OaiMub_MixedSemantics_Canonical305
import OaiMub_MixedSemantics_Canonical306
import OaiMub_MixedSemantics_Canonical307
import OaiMub_MixedSemantics_GroupedColumns4
import OaiMub_PairData_Main
import OaiMub_PairSemantics_Boundaries
import OaiMub_Results_Bounds

namespace OAI

namespace MUB6

theorem fourier_and_family_bound :
    (∀ H : CMatrix, IsHadamard H → ¬Equivalent H tao →
      ∀ π : Equiv.Perm Coord, g H (permuteCharge π alpha) = 0) ∧
    (∀ n : ℕ, Attainable n → n ≤ 5) := by
  constructor
  · intro H hH hTao π
    exact fourier_vanishing hH hTao π
  · exact family_size_le_five

end MUB6

end OAI
