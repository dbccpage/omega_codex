import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Defs

namespace ShtukaTheory.Positive.Setting
open Filter

def TwoAdicPartFormula {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m) : Prop :=
  ∀ c, S.X.Periodic S.K S.p c → ∀ (s : I → ℝ) (τ : ℝ), (∀ i, 0 < s i) → I.Moderate s →
  ∃ Δ : I → ℝ, (∀ i, 0 < Δ i) ∧ I.SizeLE (fun i => min (s i) 1 / Δ i) (S.K * S.a) ∧
  ∀ᶠ ω in I.nearly fun _ => W.above S.p, ∀ j : I → ℕ, (∀ i, 1 ≤ j i) →
    (∀ᶠ i in I.𝒰, W.frob (ω i) ^ j i ∈ m.V.ker (m.V.expo + 1)) →
    let s' i := (S.p : ℝ) ^ j i * s i
    let g i := W.frob (ω i) ^ j i
    (W.fibre I ω Δ).Mor (S.RescaledSpreadFlag s' τ) (S.RescaledSpreadFlag s τ) (S.flags.conj g) ∧
    (W.fibre I ω Δ).Mor (S.RescaledSpreadFlag s τ) (S.RescaledSpreadFlag s' τ) (S.flags.conj g⁻¹)

end ShtukaTheory.Positive.Setting
