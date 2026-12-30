import Gln.GaussianModel.SteinbergForms.AbelianVarieties.IntegralModels

noncomputable section
namespace SteinbergForms.Legs
open Abelian MvPowerSeries Filter

variable {V W ι κ α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ]

def IsOver (K : Finset Qbar) (F : V → MvPowerSeries ι Qbar) : Prop := ∀ d, coeff d (F 0) ∈ Subfield.closure (K : Set Qbar)

def IsDivisible (P : QPlace) (Λ : Submodule ℤ V) (k : ℝ) (F : V → MvPowerSeries ι Qbar) : Prop :=
  ∀ a, Λ.mkQ a ∈ tame Λ P.p → P.v (constantCoeff (F a)) ≤ P.v P.p ^ k

variable (V ι α) in
structure Problem where
  A : Torus V ι
  [algebraic : A.Algebraic]
  Λ : Submodule ℤ V
  [lattice : Λ.IsLattice ℚ]
  H : Matrix ι ι ℂ
  ample : A.Ample Λ H
  frame : Matrix ι ι Qbar
  injective : frame.mulVec.Injective
  weight : ι → ℝ
  weight_pos (i) : 0 < weight i
  site : α → V
  order : α → ℝ

namespace Problem
attribute [instance] algebraic lattice
variable (P : QPlace) (x : Problem V ι α) (n : ℕ)

abbrev Θ : Submodule Qbar (V → MvPowerSeries ι Qbar) := x.A.Θ x.Λ (n • x.H)

def dim : ℝ := n ^ Fintype.card ι * x.A.vol x.Λ x.H

def Vanishes (ν : ℝ) (f : MvPowerSeries ι Qbar) : Prop := ∀ d : ι →₀ ℕ, Finsupp.weight x.weight d < ν → coeff d (subst (linear x.frame) f) = 0

def IsIntegralAt (a : α) (μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar) : Prop :=
  ∀ (K : Finset Qbar) (X : Abelian.Model x.A x.Λ { P with K }) (f : MvPowerSeries ι Qbar),
    (∀ d, P.v (coeff d (X.triv (n • x.H) (x.site a) * X.log.pull f)) ≤ 1) → P.v (μ f) ≤ 1

def VanishesMod (a : α) (ν k : ℝ) (F : V → MvPowerSeries ι Qbar) : Prop :=
  ∀ μ, x.IsIntegralAt P n a μ → (∀ f, x.Vanishes ν f → μ f = 0) → P.v (μ (F (x.site a))) ≤ P.v P.p ^ k

def Specialises (σ : Qbar →+* Qbar) (y : Problem W κ α) (x : Problem V ι α) (Δ δ : ℝ) (c : ℝ := 1) : Prop :=
  ∃ (K : Finset Qbar) (m m' : ℕ) (C : ℝ), 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∃ n' : ℕ, |n' - c * n| ≤ δ * (c * n) ∧ |m' * y.dim n' - m * x.dim n| ≤ δ * (m * x.dim n) ∧
    ∃ (g : (Fin m → x.Θ n) →ₛₗ[σ] Fin m' → y.Θ n') (r : ℕ) (ρ : (Fin m → x.Θ n) →ₛₗ[σ] Fin r → Qbar), r ≤ δ * (m * x.dim n) ∧
      (∃ s : Set (Fin m → x.Θ n), Submodule.span Qbar s = ⊤ ∧
        ∀ F ∈ s, (∀ k, IsOver K (F k).1) ∧ (∀ k, IsOver K (g F k).1) ∧ ∀ j, ρ F j ∈ Subfield.closure (K : Set Qbar)) ∧
      ∀ F : Fin m → x.Θ n, (∀ k, IsDivisible P x.Λ 0 (F k).1) → (∀ k, IsDivisible P y.Λ 0 (g F k).1) ∧ (∀ j, P.v (ρ F j) ≤ 1) ∧
        ∀ a, (∀ j, P.v (ρ F j) ≤ P.v P.p ^ (C * n)) →
          (∀ k, ∃ G ∈ y.Θ n', y.Vanishes (y.order a * n') (G (y.site a)) ∧ IsDivisible P y.Λ (C * n) ((g F k).1 - G)) →
          ∀ k, x.VanishesMod P n a ((1 - δ) * x.order a * n) (Δ * n) (F k).1

end Problem
end SteinbergForms.Legs
