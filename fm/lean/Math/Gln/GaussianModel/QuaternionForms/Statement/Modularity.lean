import Mathlib

namespace QuaternionForms
open Complex

noncomputable def frobTrace (W : WeierstrassCurve ℤ) (q : ℕ) : ℤ :=
  q - Nat.card {P : ZMod q × ZMod q // (W.map (Int.castRingHom _)).toAffine.Equation P.1 P.2}

def Modularity : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ (N : ℕ) (w : ℂ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = w * Λ (2 - s)) ∧ ∀ s : ℂ, 3 / 2 < s.re → Λ s = (N : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * E.LSeries s

end QuaternionForms
