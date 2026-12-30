import Mathlib

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff ENNReal ComplexConjugate

namespace FontaineMazurTheory.Weil

def deg (D : ℝ → ℝ) : ℝ := ∫ u, D u

def wt (D : ℝ → ℝ) : ℝ := ∫ u, exp u * D u

def transform (D : ℝ → ℝ) (s : ℂ) : ℂ := ∫ u : ℝ, D u * Complex.exp (s * u)

def reflect (D : ℝ → ℝ) (u : ℝ) : ℝ := exp (-u) * D (-u)

def fold (p : ℕ) (D : ℝ → ℝ) (u : ℝ) : ℝ := ∑' i : ℤ, D (u + i * log p)

def block (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator 1

structure IsTest (D : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ D
  hasCompactSupport : HasCompactSupport D

structure HasBreaks (s : Finset ℝ) (D : ℝ → ℝ) : Prop where
  eq : ∀ u v, (∀ t ∈ s, (u ≤ t ↔ v ≤ t)) → D u = D v
  left : ∀ u, (∀ t ∈ s, u ≤ t) → D u = 0
  right : ∀ u, (∀ t ∈ s, t < u) → D u = 0

def IsStep (D : ℝ → ℝ) : Prop := ∃ s, HasBreaks s D

def VariationLE (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ V : ℝ → ℝ, (∀ u, V u ∈ Icc 0 C) ∧ ∀ u v, u ≤ v → |f v - f u| ≤ V v - V u

def envelope (u : ℝ) : ℝ := exp (-u / 2 - |u|)

structure RegularBy (C : ℝ) (D : ℝ → ℝ) : Prop where
  abs_le : ∀ u, |D u| ≤ C * envelope u
  variation : VariationLE C fun u => exp (u / 2) * D u

def Regular (D : ℝ → ℝ) : Prop := ∃ C, RegularBy C D

structure IsSmooth (D : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ D
  decay : ∀ k, ∃ C, ∀ u, |iteratedDeriv k D u| ≤ C * envelope u

def primeTerm (p : ℕ) (D : ℝ → ℝ) (u : ℝ) : ℝ := exp u * log p *
  ∑' i : ℕ, (D (u + (i + 1) * log p) + D (u - (i + 1) * log p) / (p : ℝ) ^ (i + 1))

def finiteTerm (D : ℝ → ℝ) (u : ℝ) : ℝ :=
  exp u * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (D (u + log n) + D (u - log n) / n)

def archTerm (D : ℝ → ℝ) (u : ℝ) : ℝ := exp u * ((log (4 * π) + eulerMascheroniConstant) * D u +
  ∫ t in Ioi 0, (D (u + t) + exp (-t) * (D (u - t) - 2 * D u)) / (1 - exp (-2 * t)))

def pairing (D : ℝ → ℝ) (u : ℝ) : ℝ := finiteTerm D u + archTerm D u

def form (D E : ℝ → ℝ) : ℝ := ∫ u, pairing D u * E u

def primeForm (p : ℕ) (D E : ℝ → ℝ) : ℝ := ∫ u, primeTerm p D u * E u

def archForm (D E : ℝ → ℝ) : ℝ := ∫ u, archTerm D u * E u

def criticalZeros (f : ℂ → ℂ) : Measure ℝ :=
  .sum fun t : ℝ => (analyticOrderNatAt f (1 / 2 + t * Complex.I) : ℝ≥0∞) • .dirac t

def zeros : Measure ℝ := criticalZeros riemannZeta

def hat (D : ℝ → ℝ) (t : ℝ) : ℂ := transform D (1 / 2 + t * Complex.I)

def zeroTerm (D : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t : ℝ, (Complex.exp ((1 / 2 - t * Complex.I) * u) * hat D t).re ∂zeros

def Q (D : ℝ → ℝ) : ℝ := (∫ t, ‖hat D t‖ ^ 2 ∂zeros) / 2

def polar (D E : ℝ → ℝ) : ℝ := (∫ t, (hat D t * conj (hat E t)).re ∂zeros) / 2

def weilNorm (D : ℝ → ℝ) : ℝ := (∫ u, |D u|) + (∫ u, exp u * |D u|) + √(Q D)

structure IsNull (D : ℝ → ℝ) : Prop where
  regular : Regular D
  Q_eq : Q D = 0

structure IsBalanced (D : ℝ → ℝ) : Prop extends IsNull D where
  continuous : Continuous D
  fold_eq : ∀ u, fold 2 D u = deg D / log 2

end FontaineMazurTheory.Weil
