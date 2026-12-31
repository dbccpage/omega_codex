import Gln.GaussianModel.Foundations.Motives.Ramps.Flags
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag Places Filter RampLaws
variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ)

def RampLaws.unit : ℝ := if 0 < a then a else 1

@[irreducible] def rampDist (y z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => d2 (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)

@[irreducible] def rampDist₁ (y z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => dist (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)

@[irreducible] def response (m z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => pair (rampFlag v N (unit a) m) (hat v N z)

@[irreducible] def midRampPairing (y y' z : L.SubspaceFlag) : ℝ :=
  limUnder atTop fun N => pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N z)

end GaussianFoundations.Motives
