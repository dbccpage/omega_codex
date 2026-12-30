import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.VersalFamilies.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Moduli
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.WeilPairingGalois
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Monodromy

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem nonempty_witness : Nonempty (Witness 2 3) := witness_holds 2 3 (by decide) (AppellHumbert₂.witness_appellHumbert (by decide))

theorem moduli'_two (h : ∀ W : Witness 2 3, Left W) : ∃ M : Moduli' 2, M.HasCurves :=
  moduli'_of_left 2 (by decide) (AppellHumbert₂.witness_appellHumbert (by decide)) h

end AbelianMotives.ClassicalResults₂.VersalFamily
