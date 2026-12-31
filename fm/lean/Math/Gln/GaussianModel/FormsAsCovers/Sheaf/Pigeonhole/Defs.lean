import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Polynomial

variable {K E A β : Type} [OpField K] [OpField A] [AddCommGroup E] [Module ℚ E] [Fintype β]

variable (A) in
structure Means (R : ℕ) where
  Λ : Bool → A
  T : Bool → Finset ℕ
  disjoint : Disjoint (T true) (T false)
  subset (b) : T b ⊆ .Icc 1 R
  root (b) : (∏ t ∈ T b, (X - (t : ℤ[X]))).aeval (Λ b) = 0

structure Matching (R : ℕ) (ε : ℝ) (Z : ℕ) (d : β → A[X]) extends Means A R where
  σ : Bool → A[X]
  comm (b i k) : Commute (Λ b) ((d i).coeff k)
  onto : ∃ z : ℕ, ∀ b, 1 - ε ≤ ‖(σ b).eval (z : A)‖
  rank {z : ℕ} : z < Z → Mx.rk (.of fun b (i : Option β) => (i.elim 1 d).eval (Λ b * z) * (σ b).eval (z : A)) ≤ 1 + ε

def Narrow (Y : Pads K E) (D : Val E → ℝ) (δ : ℝ) (N : Set Y.F) : Prop :=
  ∃ σ y : Y.Lim, IsUnit σ ∧ ‖y‖ ≤ δ ∧ ∀ s ∈ N, ∃ b ∈ Y.𝒜 D, y ∣ ev (UltraPower.diag late s) * od σ - b

def Grows (Y : Pads K E) (H : Val E → ℝ) (e : ℝ → ℕ) : Prop := ∀ δ > 0, ∀ n : ℕ, ∀ᶠ N in Y.sections (n • H),
  ∃ μ ≥ 1, ∃ R : Ray K Y.F (e δ) μ δ, Narrow Y (δ • H) δ R.prod ∧ excess K ((n + 2) ^ e δ * μ) (tens N R.prod) ∅ ≤ δ

end FormsAsCovers.Sheaf
