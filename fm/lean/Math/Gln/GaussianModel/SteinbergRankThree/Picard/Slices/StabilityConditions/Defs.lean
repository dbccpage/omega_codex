import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open Filter Real Set

class Triangles (C : Type*) where
  Tri : C → C → C → Prop
  shift : C ≃ C
  zero : C
  tri_zero (E) : Tri zero E E
  rotate {A E Q} : Tri A E Q ↔ Tri E Q (shift A)
  assoc {A B E P Q} : Tri A B P → Tri B E Q → ∃ R, Tri A E R ∧ Tri P R Q

open Triangles

variable {C ι : Type*} [Triangles C]

variable (C) in
structure Angles where
  Z : C → ℂ
  χ : ℝ → C → ℝ
  Z_add {A E Q} : Tri A E Q → Z E = Z A + Z Q
  χ_le {A E Q} : Tri A E Q → ∀ θ, χ θ E ≤ χ θ A + χ θ Q
  χ_zero (θ) : χ θ zero = 0
  χ_shift (θ E) : χ θ (shift E) = χ (θ + π) E
  convex (E) {a b c} : a ≤ b → b ≤ c → c ≤ a + π → sin (c - a) * χ b E ≤ sin (c - b) * χ a E + sin (b - a) * χ c E
  χ_atBot (E) : ∀ᶠ θ in atBot, χ θ E = 0
  χ_atTop (E) : ∀ᶠ θ in atTop, χ θ E = sin θ * (Z E).re - cos θ * (Z E).im

namespace Angles

variable (σ : Angles C) (θ : ℝ) (E : C)

def h : ℝ := σ.χ θ E + σ.χ (θ + π) E

def mass : ℝ := (∫ t, σ.h t E) / 2

def above : ℝ := ∫ t in Ioi θ, σ.h t E

def below : ℝ := ∫ t in Iio (θ - π), σ.h t E

def HasCuts : Prop := ∀ E θ, ∀ ε > 0, ∃ A Q, Tri A E Q ∧ σ.above (θ + ε) A ≤ ε ∧ σ.below (θ - ε) Q ≤ ε

end Angles

variable [Fintype ι] [DecidableEq ι] [AddAction (ι → ℤ) C]

def corner {R : Type*} [Zero R] [One R] (c : Finset ι) (k : ι) : R := if k ∈ c then 1 else 0

def multiaffineInterpolant (f : Finset ι → ℂ) (z : ι → ℂ) : ℂ := ∑ c, (∏ k, if k ∈ c then z k else 1 - z k) * f c

variable (ι C) in
structure Lines where
  base : Angles C
  cuts : base.HasCuts
  tri {A E Q : C} (a : ι → ℤ) : Tri A E Q → Tri (a +ᵥ A) (a +ᵥ E) (a +ᵥ Q)
  shift_vadd (a : ι → ℤ) (E : C) : shift (a +ᵥ E) = a +ᵥ shift E
  vadd_zero (a : ι → ℤ) : a +ᵥ (zero : C) = zero
  euler (k : ι) (E : C) : ∃ D, Tri E D E ∧ Tri ((-Pi.single k 1 : ι → ℤ) +ᵥ E) D ((Pi.single k 1 : ι → ℤ) +ᵥ E)
  beilinson (k : ι) (E : C) : ∃ A Q, Tri A E Q ∧ ∀ a : ι → ℤ, (a k = -1 → base.mass (a +ᵥ A) = 0) ∧ (a k = 0 → base.mass (a +ᵥ Q) = 0)

structure Lines.IsWide (𝓛 : Lines C ι) (v : ι → ℝ) (σ : Angles C) : Prop where
  cuts : σ.HasCuts
  Z_eq (E) : σ.Z E = multiaffineInterpolant (fun c => 𝓛.base.Z ((corner c : ι → ℤ) +ᵥ E)) fun k => v k * Complex.I
  turn {a : ι → ℤ} {β} : 10 * ∑ k, |a k| / v k < β → ∃ M, ∀ θ E,
    σ.above (θ + β) (a +ᵥ E) ≤ M * σ.above θ E ∧ σ.below (θ - β) (a +ᵥ E) ≤ M * σ.below θ E
  above_le {b : ι → ℤ} : 1 ≤ b → ∀ θ E,
    σ.above (θ + ∑ k, v k / b k) (b +ᵥ E) ≤ (∏ k, (b k + v k + 1)) * ∑ c, 𝓛.base.above θ ((corner c : ι → ℤ) +ᵥ E)
  below_le {b : ι → ℤ} : 1 ≤ b → ∀ θ E,
    σ.below (θ - ∑ k, v k / b k) (-b +ᵥ E) ≤ (∏ k, (b k + v k + 1)) * ∑ c, 𝓛.base.below θ ((corner c : ι → ℤ) +ᵥ E)

end SteinbergRankThree.Picard.Slices
