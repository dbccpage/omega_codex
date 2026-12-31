import Gln.GaussianModel.RankTwo.BaseChange.Defs

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω]

def Moves (X Y : ℕ → Sys Ω) : Prop := ∃ N A B : ℕ → Ω.Sub Unit, B ≤ N ∧ (fun n => sys (N n) (A n)) = X ∧ (fun n => sys (N n) (B n)) = Y ∧
  Tendsto (fun n => dist (B n) (N n ⊓ A n) / exc (N n) (A n)) (hyperfilter ℕ) (𝓝 0)

end RankTwoForms.Descent
