import Mathlib
import Probability.Ballisticity.Walk.PreBrownianGridMartingale
import Probability.Ballisticity.Walk.RowProductIntegral
import Probability.Ballisticity.Stationary.EpisodeFresh
import Probability.Ballisticity.Stationary.BadArraySampling
import Probability.Ballisticity.Entropy.BadWindowEntropy
import Probability.Ballisticity.Stationary.BadArrayElliptic
import Probability.Ballisticity.Estimates.BadStageMoment
import Probability.Ballisticity.Estimates.BadDropMoment
import Probability.Ballisticity.Renewal.PositiveLengthMark
import Probability.Ballisticity.Stationary.BadFiniteArray
import Probability.Ballisticity.Stationary.ArrayClassProbability
import Probability.Ballisticity.Stationary.StationaryProfile2
import Probability.Ballisticity.Estimates.RapidDecayTail
import Probability.Ballisticity.Renewal.VelocityWords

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
