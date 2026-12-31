import Gln.GaussianModel.RankTwo.GlobalSurface
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.IndependentPoints.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.LosTheorem.Main

namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations Maass Arithmetic

theorem correlates [Orthogonal] [Projections] (X : RankTwoForms.Stage) (hard : Strong (Integers.constants X.L).lin) (near : X.Near) (far : X.Far) {φ : Lattices.Form}
    (tight : Tight φ.a) {θ : AddChar LogLeg Circle} (phase : Continuous θ) : CorrelatesWithTrace X.Θ fun p => φ.a p * θ p.leg.log := by
  have diagonals := X.S.hasDiagonals X.hasMass (Points.Main.hasColength X.R X.Q X.same X.moves)
  obtain ⟨Λ, big, m, lt, t, top, gain⟩ := tight.exists_gain
  obtain ⟨C, lip⟩ := φ.lipschitz
  have type : Descent.IsType φ.f := ⟨lip.continuous.measurable, ⟨C, lip.abs_le⟩, φ.mean⟩
  obtain ⟨d, depths, ⟨far⟩⟩ := far (Descent.classes diagonals) φ t top
  obtain ⟨near⟩ := near (Descent.classes diagonals) t d _ top depths type
  have := X.Q.hasMembers X.same X.Y
  exact Data.correlates ⟨diagonals, X.same, type, φ.mean_sq, top, depths, Points.Main.hasChosen X.R X.Q X.same X.moves, near, far⟩ X.hasMass hard
    phase tight.bounded big lt gain

end RankTwoForms.Hybrid.EigenvalueCorrelation
