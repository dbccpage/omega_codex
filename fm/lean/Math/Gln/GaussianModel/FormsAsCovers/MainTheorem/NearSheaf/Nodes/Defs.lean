import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SatakePowerSums

noncomputable section

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Fibres
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph step)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] (pr : P → Pair n)

structure OnBand (η : ℝ) (W : P → ℝ) : Prop where
  div : W ∈ (whole P).Div
  nonneg : 0 ≤ W
  small : η ≤ 1 / 10
  le : ∃ c > 0, ∀ p ∈ sharp pr, 0 < W p → ∃ t, |t| ≤ η ∧ W p ≤ c * graph (pr p).det t

structure Glues (T : Sheaves P) (s : Finset (Place (Fld n))) (t : Place (Fld n) → T.Ob → ℝ) (u : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭)) u
  eq {𝔭 M} : 𝔭 ∈ s → T.LiesOn (special pr 𝔭) M → u M = t 𝔭 M

def crossed (𝔭 : Place (Fld n)) (α : Fin (frank n) → ℂ) (j : ℕ) (ρ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((√(𝔭.asIdeal.absNorm) : ℝ) : ℂ) ^ ((frank n - 1) * j) * (∑ i, α i ^ j) / frank n * ρ (t - j * step 𝔭)

end FormsAsCovers.Summit.Near
