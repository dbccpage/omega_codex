import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Cover.SingleIndex
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

variable {W : HeightedPlaceSystem} (X : Colours W)

def dAt {Ω : Type} (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) : ℝ := dist₁ ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)

structure Marks {Ω : Type} (R ε H : ℝ) (C : ℝ → X.Γ → W.Flag Ω) : Prop where
  simple : ∃ N : Subgroup GalQ, (∀ u, X.Simple N (C u)) ∧ Real.log N.index ≤ R
  cap (u z) : C u z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)
  height (u z) : W.height (C u z) ≤ .ofReal H
  close (u u' γ γ' σ) : |u - u'| ≤ R⁻¹ → dist γ γ' ≤ R⁻¹ → dist₁ (C u (γ, σ)) (C u' (γ', σ)) ≤ ε

def Graphs (K : ℕ) : Prop := ∀ η > (0 : ℝ), ∀ U ∈ 𝓝 (1 : X.Γ), ∃ ε > 0, ∀ᶠ R : ℝ in atTop,
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (C : ℝ → X.Γ → W.Flag Ω) (x x' s : ℝ) (j : ℕ), Marks X R ε 0 C →
  x ∈ Icc (R ^ (4 * K)) (Real.exp R) → x' ∈ Icc (R ^ (4 * K)) (Real.exp R) → 0 < s → 1 ≤ j → j ≤ R →
  ∀ A, MeasurableSet A → .ofReal η ≤ windowLaw W x' A → ∃ ω ∈ A, ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ U,
    dAt ω (s / R ^ K) (X.graph x s C ν γ) (X.graph x s C ((W.char ω : ℝ) ^ j * ν) (γ * X.lab ω ^ j)) ≤ η

def Periodic (K p : ℕ) (c : W.Place → X.G) : Prop := ∀ η > (0 : ℝ), ∀ U ∈ 𝓝 (1 : X.Γ), ∃ ε > 0, ∀ᶠ x : ℝ in atTop,
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (C : ℝ → X.Γ → W.Flag Ω) (s : ℝ), Marks X x ε 0 C → 0 < s →
  ∀ A, MeasurableSet A → .ofReal η ≤ W.above p A → ∃ ω ∈ A, ∀ j : ℕ, 1 ≤ j → ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ U,
    dAt ω (s / x ^ K) (X.horizontal x (ν * s) C γ) (X.horizontal x ((p : ℝ) ^ j * ν * s) C (γ * (c ω, W.frob ω) ^ j)) ≤ η

def Local (K p : ℕ) : Prop := ∀ η > (0 : ℝ), ∀ U ∈ 𝓝 (1 : X.Γ), ∃ ε₁ > 0, ∀ κ > (0 : ℝ), ∃ ε > 0, ∀ᶠ R : ℝ in atTop,
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (C : ℝ → X.Γ → W.Flag Ω) (x s Δ : ℝ), Marks X R ε (ε * Δ) C →
  x ∈ Icc (R ^ (4 * K)) (Real.exp R) → 0 < s → Δ ∈ Icc (s * R ^ K / x) (s / R ^ K) →
  ∀ A, MeasurableSet A → .ofReal κ ≤ W.above p A → ∃ ω ∈ A, ∀ e : Equiv.Perm Ω,
    (∀ u z, dAt ω Δ (C u z) (W.move e (C u z)) ≤ ε₁) →
    ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ U, dAt ω Δ (X.graph x s C ν γ) (W.move e (X.graph x s C ν γ)) ≤ η

def Wild (K p : ℕ) : Prop := ∃ ε₀ > 0, ∀ j : ℕ, 1 ≤ j → ∀ η > (0 : ℝ), ∀ U ∈ 𝓝 (1 : X.Γ), ∃ ε > 0, ∀ᶠ R : ℝ in atTop,
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (C : ℝ → X.Γ → W.Flag Ω) (x s : ℝ), Marks X R ε 0 C →
  x ∈ Icc (R ^ (4 * K)) (Real.exp R) → s ∈ Icc 1 R →
  ∀ A, MeasurableSet A → W.above p Aᶜ ≤ .ofReal ε → ∃ ω ∈ A, ∃ c : X.G, ε₀ ≤ dist c 1 ∧ ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ U,
    dAt ω (1 / R ^ K) (X.graph x s C ν γ) (X.graph x s C ((p : ℝ) ^ j * ν) (γ * (c, W.frob ω ^ j))) ≤ η

structure Holds (K : ℕ) : Prop where
  graphs : Graphs X K
  prime {p : ℕ} : p.Prime → p ∉ X.S → Wild X K p ∨ Local X K p ∧ ∃ c, Measurable c ∧ Periodic X K p c

end ShtukaTheory.Positive.Cover.SingleIndex
