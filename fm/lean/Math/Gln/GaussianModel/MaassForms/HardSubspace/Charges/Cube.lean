import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms
import Gln.GaussianModel.Foundations.ChargedBits.Defs
import Gln.GaussianModel.Foundations.Flag.Main

namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Motives Equiv MeasureTheory

structure Cube (L : Lin) [World L] (s : Type) [Fintype s] [DecidableEq s] (C : ℝ) where
  gate : Perm (s → Bool) →* Aut L
  q : (s → ℝ) → L.SubspaceFlag
  neutral (ξ t) : Neutral (q ξ t)
  add : Flag.Additive q
  pair (ξ η) : (q ξ).pair (q η) = ∑ x, ξ x * η x
  fourth (x c) : Integrable (· ^ 4) (q (Pi.single x c)).law ∧ ∫ t, t ^ 4 ∂(q (Pi.single x c)).law ≤ C * c ^ 4
  gateSmulEq {I g ξ} : IsGate I g → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → gate g • q ξ = q ξ
  move_q {g : Perm (s → Bool)} {σ : s → s} (ξ) : (∀ x, g x = x ∘ σ) → gate g • q ξ = q (ξ ∘ σ)

end Maass.HardSubspace₂.Charges
