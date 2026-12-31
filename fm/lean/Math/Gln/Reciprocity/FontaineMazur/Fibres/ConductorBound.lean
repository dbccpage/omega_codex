import Gln.Reciprocity.FontaineMazur.Cover.Defs

noncomputable section

open Real Set

namespace FontaineMazurTheory.Fibres

variable {K : Type}

open Classical in
def sheetIndicator₂ (κ : K) (f : ℝ → ℝ) (x : Pt K) : ℝ := if x.sheet = κ then f x.u else 0

def HasConductor [Group K] [SheetGroup K] (Q : Cover.Form K) (C γ : ℝ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃A : ℝ⦄, Weil.IsTest f → (∀ u, f u ∈ Icc 0 1) → (∀ u, 1 / 2 ≤ |u| → f u = 0) → 2 ≤ A →
    (∀ u v, |f u - f v| ≤ A * |u - v|) → -(C * (γ + log A)) ≤ Q (sheetIndicator₂ 1 f) 1

end FontaineMazurTheory.Fibres
