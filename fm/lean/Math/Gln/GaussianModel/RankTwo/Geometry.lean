import Gln.GaussianModel.RankTwo.Congruence.Main
import Gln.GaussianModel.RankTwo.Lift.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Correlation
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Projections.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Main
import Gln.GaussianModel.RankTwo.SignComparison.NoOppositeForm

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Planes Arithmetic

theorem geometry {τ : Scale} {L : Lin} [World L] [Integers.Large L] [Motives.HasReadings L] (W : AllFields τ L) {Θ : Integers.Theta L} [Nonempty Θ.Over]
    (Q : Square Θ) (swaps : Q.Swaps) (same : ∀ p, Θ.primes.div p = W.primes.div p) (hard : HardSubspace₂.HardSubspaces (constants L))
    (strong : Hybrid.Strong (constants L).lin) {φ : Lattices.Form} (tight : Tight φ.a) {θ : AddChar LogLeg Circle} (phase : Continuous θ) :
    (CorrelatesWithTrace Θ fun p => φ.a p * θ p.leg.log) ∧ ¬Opposite Θ fun p => φ.a p * θ p.leg.log := by
  obtain ⟨Y, moves, degree, sites⟩ := exists_coordinate W hasMarks (Classical.arbitrary _)
  obtain ⟨t, p, Ω, _, _, S, part, ⟨R⟩⟩ := Y.exists_genericSurface_part degree (by simp [sites])
  let X : Stage := { τ, L, Ω, W, Θ, Q, Y := _, S, R, swaps, same, moves := moves.rescale p, finite := show Y.sites.Finite by simp [sites], part }
  exact ⟨Hybrid.EigenvalueCorrelation.correlates X strong X.near X.far tight phase, Same.not_opposite X hard φ phase⟩

end RankTwoForms
