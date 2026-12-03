import Mathlib
import probability.ballisticity.walk.PreBrownianGridMartingale
import probability.ballisticity.walk.RowProductIntegral
import probability.ballisticity.stationary.EpisodeFresh
import probability.ballisticity.stationary.BadArraySampling
import probability.ballisticity.entropy.BadWindowEntropy
import probability.ballisticity.stationary.BadArrayElliptic
import probability.ballisticity.estimates.BadStageMoment
import probability.ballisticity.estimates.BadDropMoment
import probability.ballisticity.renewal.PositiveLengthMark
import probability.ballisticity.stationary.BadFiniteArray
import probability.ballisticity.stationary.ArrayClassProbability
import probability.ballisticity.stationary.StationaryProfile2
import probability.ballisticity.estimates.RapidDecayTail
import probability.ballisticity.renewal.VelocityWords

namespace OAI

section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology BigOperators
namespace DirectionalTransience

theorem directional_transience_implies_ballisticity : MainStatement := by
  intro d hd ν hν hue ℓ hℓ htrans
  exact directional_transience_implies_ballisticity_unit hd ν hue ℓ hℓ htrans

end DirectionalTransience

end

end OAI
