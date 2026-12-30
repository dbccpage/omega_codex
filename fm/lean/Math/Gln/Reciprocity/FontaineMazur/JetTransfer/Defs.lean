import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Fubini
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

def cod (δ : Λ) (Y Z : G.Sub) : ℝ := 1 - val (Y ⊔ Z) + contact δ Y Z / size δ

def con (δ : Λ) (s : Finset T) (U : T → G.Sub) : ℝ :=
  open Classical in
  if h : 0 < δ then size δ * (val (s.inf fun γ => G.reduce h (U γ)) - val (s.inf U)) else 0

abbrev weight (x : RealFiltration G.Sub) (A : G.Sub) : ℝ := ⟪RealFiltration.indicator A, x⟫

def sections (J : ℝ → G.Sub) (y : RealFiltration G.Sub) : G.Sub := G.tensor.along y fun b => J (-b)

structure IsJets [Fintype T] (a u : ℝ) (J : T → ℝ → G.Sub) : Prop where
  pos : 0 < u
  antitone : ∀ γ, Antitone (J γ)
  val_inf : ∀ t : T → ℝ, (∀ γ, t γ ∈ Set.Icc 0 a) → val (univ.inf fun γ => J γ (t γ)) = 1 - u * ∑ γ, t γ

def Follows (a u ε : ℝ) (J : ℝ → G.Sub) (Γ A : G.Sub) (x : RealFiltration G.Sub) : Prop :=
  ∀ (r : ℝ≥0) (t : ℝ), r ≤ t → t + r ≤ a →
    relVal Γ (G.tensor.along (x.truncate r) fun b => J (t - b)) ≤ u * (t / 2 - weight (x.truncate r) A + ε)

def miss (δ : Λ) (Γ A X X' : G.Sub) : ℝ :=
  relVal ((G.tensor.left X ⊓ G.tensor.right A).red δ) (Γ.red δ ⊔ (G.tensor.left X').red δ) / size δ

def Generates (δ : Λ) (a u ε : ℝ) (s : Finset T) (J : T → ℝ → G.Sub) (Γ : G.Sub) (A : T → G.Sub) : Prop :=
  ∀ (f : G.Sub → ℝ) (c : T → ℝ),
    (∀ γ ∈ s, ∀ X X', X' ≤ X → f X' ≤ f X + c γ * (val X - val X') + miss δ Γ (A γ) X X') →
    f (s.inf (J · a)) ≤ f ⊤ + u * (a * ∑ γ ∈ s, c γ + ε)

variable (G) in
structure Pencil (C : Type) where
  A : ℝ → C → G.Sub
  B : ℝ → C → G.Sub
  m : ℝ → C → RealFiltration G.Sub
  degree : ℝ
  degree_pos : 0 < degree
  val_A : ∀ κ > 0, ∀ c, val (A κ c) = 1 / 2
  val_B : ∀ κ > 0, ∀ c, val (B κ c) = 1 / 2
  norm_le : ∃ M, ∀ κ > 0, ∀ c, ‖m κ c‖ ≤ M * κ
  weight_eq : ∀ κ > 0, ∀ c, weight (m κ c) (A κ c) + weight (m κ c) (B κ c) - (m κ c).mean = κ * degree

namespace Pencil

variable [Fintype T] {C ι : Type} (p : Pencil G C) (δ₀ : Λ) (l : Filter ι) (u : ι → ℝ)

def OnLine (P : ι → T → ℝ → G.Sub) (z : T → C) : Prop :=
  ∀ ⦃κ a δ ε : ℝ⦄, 0 < κ → 0 < a → 0 < δ → 0 < ε → ∀ᶠ n in l, IsJets a (u n) (P n) ∧ ∃ H : G.Sub,
    (∀ s, Generates (δ • δ₀) a (u n) ε s (P n) H fun γ => p.B κ (z γ)) ∧
    ∀ γ, Follows a (u n) ε (P n γ) H (p.B κ (z γ)) (p.m κ (z γ)) ∧
      cod (δ • δ₀) H (G.tensor.right (p.A κ (z γ))) ≤ u n * (κ * p.degree + ε)

def OnCurve (R : ι → ℝ → T → ℝ → G.Sub) (z : T → C) : Prop :=
  ∀ ⦃κ a δ ν a' δ' ε : ℝ⦄, 0 < κ → 0 < a → 0 < δ → 0 < ν → 0 < a' → 0 < δ' → 0 < ε →
    ∀ᶠ i in l, IsJets a (u i) (R i 1) ∧ ∃ Γ : G.Sub,
      (Generates (δ • δ₀) a (u i) ε univ (R i 1) Γ fun γ => p.A κ (z γ)) ∧
      (Generates (δ' • δ₀) a' (u i) ε univ (R i ν) Γ fun γ => p.A (κ * ν) (z γ)) ∧
      ∀ γ, Follows a (u i) ε (R i 1 γ) Γ (p.A κ (z γ)) (p.m κ (z γ))

structure HasValuation (B₀ : G.Sub) (c : C) (v : ℝ) : Prop where
  near : ∀ κ > 0, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ lengthMod (δ • δ₀) B₀ (p.B κ c) ≤ ε * δ
  cod_le : ∀ κ > 0, ∀ δ : ℝ, 0 < δ → δ * cod (δ • δ₀) (p.A κ c) B₀ ≤ κ * p.degree * v

end Pencil

end FontaineMazurTheory.Transfer
