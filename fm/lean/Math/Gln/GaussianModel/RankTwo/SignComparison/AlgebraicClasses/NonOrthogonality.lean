import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.Main
import Gln.GaussianModel.RankTwo.Algebraicity.Main
import Gln.GaussianModel.RankTwo.GlobalSurface
import Gln.GaussianModel.RankTwo.Multipliers.Main
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.Main

namespace RankTwoForms
open Arithmetic

theorem Stage.meets (X : Stage) (hard : Maass.HardSubspace₂.HardSubspaces (GaussianFoundations.Integers.constants X.L)) (diagonals : Descent.HasDiagonals X.S) {φ b t d} (type : Descent.IsType φ) (one : ∫ Λ, φ Λ ^ 2 = 1) (depths : Arithmetic.Depths t d)
    (near : Lift.Near.HasSeries X.Q X.R t d) (far : FarSide X.R (Points.Canonical X.R) X.Q (Descent.classes diagonals) φ b t d)
    (often : ∀ ε > 0, ∃ T, Same.Frequent X.Θ T ∧ ∀ x ∈ T, |b x.1 + 2| ≤ ε) (𝔈 : Same.Algebraic X.R X.Θ) : 𝔈.Meets φ :=
  have := X.Q.hasMembers X.same X.Y
  have := Algebraicity₂.main
  Same.Fixed.meets X.same diagonals X.hasMass hard (Points.Main.hasQuadrics X.R X.Q X.same X.moves) type one depths near far often 𝔈

end RankTwoForms
