import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.PureMotive

namespace ShtukaTheory.Positive.Realise
open Polynomial
variable (m : Motive)

structure IsWeil (p : ℕ) (σ : GalQ) (P : ℤ[X]) : Prop where
  pos : 0 < p
  mem : σ ∈ m.V.G
  monic : P.Monic
  kills : aeval (m.V.ρ σ) P = 0
  norm : ∀ z ∈ P.aroots ℂ, ‖z‖ = p
  trace (j : ℕ) : ∃ u : ℤ, char m (σ ^ j) = u ∧ ((P.aroots ℂ).map (· ^ j)).sum = u

end ShtukaTheory.Positive.Realise
