import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingComparison
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaEmbedding

namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂

theorem witness_appellHumbert {d : ℕ} (hd : 0 < d) : VersalFamily.AppellHumbertWeilPairing d := appellHumbert_weil_pairing_riemann_form weil_riemann polarised unif hd

theorem theta_lift : ThetaLift := thetaLift appellHumbert weil_riemann line stPull unif stFunctor stSections positive

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
