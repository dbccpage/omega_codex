import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Surf

class TrueClasses : Prop where
  le_of_true (A : Ground) {β γ : A.S.SystemClass₂} {a} : Nef γ → Nef ((a, 0) - β) → (∀ η b, Nef η → Nef ((b, 0) - η) → dot η γ ≤ dot η β) → γ ≼ β
  exists_opposite (A : Ground) {α : A.S.SystemClass₂} {ε : ℝ} : Nef α → 0 < ε → ∃ β a, α ≼ β ∧ Nef ((a, 0) - β) ∧ ∀ i, β.1 i ≤ α.1 i + ε

end RankTwoForms
