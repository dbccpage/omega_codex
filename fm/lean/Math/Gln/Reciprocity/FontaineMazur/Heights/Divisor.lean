import Mathlib

noncomputable section
namespace FontaineMazurTheory.Heights

def deg (a : ℝ → ℝ) : ℝ := ∫ μ in Set.Ioi 0, a μ / μ

def wt (a : ℝ → ℝ) : ℝ := ∫ μ in Set.Ioi 0, a μ

def tent (u : ℝ) : ℝ := max 0 (1 - 4 * |Int.fract (u / 2) - 1 / 2|)

def gap (r μ : ℝ) : ℝ := if 0 < μ then μ * tent (r / μ) else 0

structure IsDivisor (C : ℝ) (a : ℝ → ℝ) : Prop where
  measurable : Measurable a
  nonneg : ∀ μ, 0 ≤ a μ
  le : ∀ μ > 0, a μ ≤ C * μ
  support : ∀ μ, a μ ≠ 0 → μ ∈ Set.Ioc 0 C

def IsNull (ν : ℝ → ℝ) : Prop := ∃ (σ : ℝ → ℝ) (lo hi : ℝ), 0 < lo ∧ Continuous σ ∧ (∀ r, 0 ≤ σ r) ∧
  (∀ r, σ r ≠ 0 → r ∈ Set.Icc lo hi) ∧ ∀ μ, ν μ = ∫ r, σ r * gap r μ

structure IsCount (n lo hi : ℝ) (a : ℝ → ℕ) : Prop where
  measurable : Measurable a
  le : ∀ μ, (a μ : ℝ) ≤ n
  support : ∀ μ, a μ ≠ 0 → μ ∈ Set.Ioc lo hi

end FontaineMazurTheory.Heights
