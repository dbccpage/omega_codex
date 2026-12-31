import Gln.GaussianModel.RankTwo.Multipliers.Tails.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Generic.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.FatPointDegree

namespace RankTwoForms
open GaussianFoundations Maass Varieties Filter Topology Tails

variable {K : Ground} (O : Origin₃ K)

def Origin₃.HasTails (B : Ball) (δ C : ℝ) : Prop := ∀ (u : ℕ → ℕ) (f : Fin 2 → _) (E b), (∀ k, (K.scaled u).Box (f k) (Pi.single k 1)) → (K.scaled u).Box E b →
  (∀ k, b k < 1) → ∃ s : Set _, s.Countable ∧ (∀ X ∈ s, (K.scaled u).Line X) ∧ ∀ T : MovingFatPoint O B u, (∀ X ∈ s, T.Line X) → ∀ (m : Fin 2 → ℕ) (x : ℝ) (i), 1 ≤ x →
    (∀ k, m k ≤ x) → (K.scaled u).upper (T.jets (E * (f 0 ^ m 0 * f 1 ^ m 1))) i (m i + δ * x) ≤ C * √x

end RankTwoForms
