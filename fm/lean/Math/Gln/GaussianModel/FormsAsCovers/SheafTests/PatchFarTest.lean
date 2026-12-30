import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorPolynomialAction
import Gln.GaussianModel.FormsAsCovers.SheafTests.Weights

noncomputable section
namespace FormsAsCovers.Tests
open MvPolynomial (X)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ}

def geom {R : Type*} [CommRing R] (k : ℕ) (u v : R) : R := ∑ l ∈ .range k, u ^ l * v ^ (k - 1 - l)

def Below (u e : P → ℝ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ p, |u p| ≤ c * e p

def weigh (g : P → Λ) (w : Weight Λ) (u : P → ℝ) : P → ℝ := fun p => w (g p) * u p

namespace Space
variable (Y : Space P)

def Weighs (g : P → Λ) (H u : P → ℝ) : Prop := ∀ w : Weight Λ, (∀ x, |w x| ≤ 1) → Y.Dominates H (weigh g w u)

structure IsLabel (e : P → ℝ) (g : P → Λ) : Prop where
  div : e ∈ Y.Div
  nonneg : 0 ≤ e
  compact : ∃ K, IsCompact K ∧ ∀ p, 0 < e p → g p ∈ K
  weighs {u} : u ∈ Y.Div → Below u e → ∃ H, Y.Weighs g H u

structure IsFrame (e : P → ℝ) (a : Fin k → P → ℝ) : Prop where
  div (i) : a i ∈ Y.Div
  nonneg (i p) : 0 ≤ a i p
  le (i p) : a i p ≤ e p
  zero (p) : ∃ i, a i p = 0
  flat (i j) : Y.ConvexOn {p | a i p < e p ∧ a j p < e p} (a i - a j)

end Space

structure Patch (Y : Space P) (k : ℕ) (Λ : Type) [PseudoMetricSpace Λ] where
  e : P → ℝ
  label : P → Λ
  a : Fin k → P → ℝ
  b : Fin k → P → ℝ
  main : P → ℝ
  two_le : 2 ≤ k
  isLabel : Y.IsLabel e label
  left : Y.IsFrame e a
  right : Y.IsFrame e b
  twice (p j) : a j p + b j p < e p → a j p + b j p < main p → ∃ i ≠ j, a i p + b i p ≤ a j p + b j p

namespace Patch
variable {Y : Space P} (π : Patch Y k Λ) (T : Sheaves P) (w : Weight Λ) (B : P → ℝ) (χ : T.Ob → ℝ)

def piece (i j : Fin k) : P → ℝ := π.e - π.a i ⊔ π.b j

def theta (i j : Fin k) : Poly P := geom k (X (π.a i)) (-X (π.b j))

def form (i j : Fin k) : Poly P :=
  X (weigh π.label w (π.a i)) * geom (k - 1) (X (π.a i)) (-X (π.b j)) - X (weigh π.label w (π.b j)) * (-X (π.b j)) ^ (k - 2)

structure Admits (c : ℝ) : Prop where
  div : B ∈ Y.Div
  nonneg : 0 ≤ B
  pos : 0 < c
  le (p) : 0 < π.e p → w (π.label p) ≠ 0 → B p ≤ c * (π.e p + π.main p)

structure IsFar (t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn B) t
  cycle {i j M} : T.LiesOn B M → T.LiesOn (π.piece i j) M → t M = T.op (π.form w i j) χ M
  main : ∃ n : ℕ, ∀ M, T.LiesOn (B - (n : ℝ) • π.e) M → t M = 0

def test : T.Ob → ℝ := Classical.epsilon (π.IsFar T w B χ)

structure Bounded (H : P → ℝ) : Prop where
  left (i) : Y.Weighs π.label H (π.a i)
  right (j) : Y.Weighs π.label H (π.b j)

end Patch
end FormsAsCovers.Tests
