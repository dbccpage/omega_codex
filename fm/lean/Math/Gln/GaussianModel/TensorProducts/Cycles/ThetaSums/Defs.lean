import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.TensorProducts.Windows.Defs

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit
open scoped RealInnerProductSpace Matrix

variable {n : ℕ} {ι : Type}

def thetaSum (φ : Test (Fin n) ℝ) (h : GL (Fin n) 𝔸) : ℝ := ∑' v : Fin n → ℚ, φ (h.1 *ᵥ rat v)

def Tuned (M m : ℕ) (ε : ℝ) (j : ℕ) (φ : Test (Fin n) ℝ) : Prop := ∀ ξ, Test.mirror φ ξ ≠ 0 → ∃ k : ℤ, k.natAbs = m ∧
  ∀ (l : Fin n) u, l < j → Window.IsNear ε l u → |M * ⟪real ξ, real u⟫ - if l + 1 = j then (k : ℝ) else 0| < 1

structure Confined (R : ι → ℝ) (M : ι → ℕ) (ρ : ι → ℝ) (φ : ι → Test (Fin n) ℝ) : Prop where
  level (i) : (φ i).level ∣ M i
  seminorm (k) : Bounded R fun i => (φ i).seminorm k
  tail : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i u, ρ i < ‖real u‖ → |φ i u| ≤ δ i

structure IsPeak (ρ ε : ℝ) (j : Fin n) (u : Fin n → 𝔸) : Prop where
  int : finite u ∈ lattice (Fin n) 1
  le : ‖real u‖ ≤ ρ
  high : ∀ k ≥ j, |real u k - if k = j then 1 else 0| ≤ ε
  residue : ∀ k ≥ j, (finite u k - if k = j then 1 else 0) ∈ multiples 2

structure Waves (R : ι → ℝ) (M : ι → ℕ) (ρ : ι → ℝ) (ε : ℕ → ι → ℝ) (m : Fin n → ι → ℕ) (φ : Fin n → ι → Test (Fin n) ℝ) : Prop where
  confined (j) : Confined R M ρ (φ j)
  peak : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ j i u, δ i < |φ j i u| → IsPeak (ρ i) (ε (j + 1) i / 8) j u
  major (j : Fin n) : 0 < j.1 → ∃ χ, Confined R M ρ χ ∧ ∀ i, Tuned (M i) (m j i) (ε j i) j (χ i) ∧ ∀ ξ, |Test.mirror (φ j i) ξ| ≤ Test.mirror (χ i) ξ

variable (n) in
structure Nested (R η ρ : ι → ℝ) (ε : ℕ → ι → ℝ) : Prop where
  bounded : Bounded R ρ
  one_le (i) : 1 ≤ ρ i
  pos (j i) : 0 < ε j i
  inv (j) : Bounded R fun i => (ε j i)⁻¹
  step (j i) : j < n → ρ i * ε j i ≤ η i * ε (j + 1) i
  last (i) : ρ i * ε n i ≤ η i

variable (n) in
structure FramedWhittakerWeight where
  coeff : ℂ
  g : GL (Fin n) ℝ
  k : GL (Fin n) Zhat
  m : Fin n → ℕ
  φ : Fin n → Test (Fin n) ℝ

def FramedWhittakerWeight.eval (a : FramedWhittakerWeight n) (h : GL (Fin n) 𝔸) : ℂ := a.coeff * (∏ j, thetaSum (a.φ j) ((Chain.join a.g a.k)⁻¹ * h) : ℝ)

structure FramedWhittakerWeight.From (a : FramedWhittakerWeight n) (N : ℕ) (S : Set ℕ) (B η : ℝ) (W : GL (Fin n) 𝔸 → ℂ) : Prop where
  small : IsSmall B a.g
  modulusLeAndDvd (j) : a.m j ≤ B ∧ ∃ d ∈ S, ∃ e, a.m j ∣ (2 * N * d) ^ e
  point : ∃ h, W h ≠ 0 ∧ |position h - position (Chain.join a.g a.k)| ≤ η ∧ ∀ j : Fin n, j.1 + 1 = n → finite (h⁻¹.1 j) ∈ lattice (Fin n) 1 →
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ B ∧ ∀ l, |((real (h⁻¹.1 j)).ofLp ᵥ* a.g.1) l - if l = j then (m : ℝ) else 0| ≤ η

end GaussianTensorProducts.Cycle
