import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs
import Gln.ZilberPink.Khovanskii.IndexedPointStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

noncomputable section

def realToOpenInterval (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def yT (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def zT (t u : ℝ) : ℂ := realToOpenInterval t + (3 / 4 + yT u) * Complex.I
def zOf {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := zT (x (e₁ n)) (x (e₂ n))

def J5 : Prop :=
  (∃ K : KhovanskiiBound.Cls 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (KhovanskiiBound.Fn ι), K.ok S L ∧ ∀ n,
        (fun x => (zOf e₁ e₂ x n).re) ∈ KhovanskiiBound.W L ∧ (fun x => (zOf e₁ e₂ x n).im) ∈ KhovanskiiBound.W L ∧
        (fun x => (ZilberPinkModularCurves.modularJComplex₂ (zOf e₁ e₂ x n)).re) ∈ KhovanskiiBound.W L ^ 4 ∧
        (fun x => (ZilberPinkModularCurves.modularJComplex₂ (zOf e₁ e₂ x n)).im) ∈ KhovanskiiBound.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => zT p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => zT p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => zT p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end ModularCurvesEffective.K
