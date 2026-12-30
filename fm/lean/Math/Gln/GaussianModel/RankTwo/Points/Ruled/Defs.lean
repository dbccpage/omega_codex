import Gln.GaussianModel.RankTwo.Points.RandomPointsSample
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Defs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField
variable {Ω K : Lin} [Tensor Ω]

structure ScaledDeg (S : GenericSurface Ω) (R : Sys Ω) (d : Fin 2 → ℝ) : Prop where
  isOver : R.Over S.const ⊤
  tilt (u i) : ∀ Λ ≥ 0, (S.height i).tilt ((S.act u).sysMap R) Λ ≤ d i * u.scale i

variable [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

def Sample.Ruled (Q : Sample S f) (w : Weight Q.P) : Prop := ∀ (i : Fin 2) (m : ℕ), 0 < m → ∀ᶠ n : ℕ in atTop, ∃ R d, ScaledDeg S R d ∧ d i ≤ n / m ∧
  ∃ r, ∀ u : Member, u.g = 1 → r * u.scale i.rev ≤ u.scale i → ∃ M, Q.IsLattice w (sysOver S f ((S.act u).sysMap R)) M ∧
    (M.map red).HasCut w ((Q.member u ^ n).map red) (2 ^ n / (m + 1)) R.rank (1 / m)

end RankTwoForms.Points
