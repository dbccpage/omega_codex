import Mathlib

namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Limits
open scoped ENNReal
universe u

class Length (R : Type u) [Ring R] where
  len {V : Type u} [AddCommGroup V] [Module R V] : Submodule R V → ℝ≥0∞
  len_bot {V : Type u} [AddCommGroup V] [Module R V] : len (⊥ : Submodule R V) = 0
  len_ker_add_map {V V' : Type u} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') (A : Submodule R V) :
    len (A ⊓ LinearMap.ker f) + len (A.map f) = len A

export Length (len len_bot len_ker_add_map)
attribute [simp] len_bot

def lenMod {R V : Type u} [Ring R] [Length R] [AddCommGroup V] [Module R V] (A B : Submodule R V) : ℝ≥0∞ := len (A.map B.mkQ)

variable {C : Type*} [Category C] [Preadditive C]

def IsSum {P Q : C} (b : BinaryBicone P Q) : Prop := b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 _

structure Rank (good : C → Prop) where
  rk {P Q : C} : (P ⟶ Q) → ℝ
  rk_zero {P Q : C} : good P → good Q → rk (0 : P ⟶ Q) = 0
  comp_le_left {P Q T : C} : good P → good Q → good T → ∀ (u : P ⟶ Q) (v : Q ⟶ T), rk (u ≫ v) ≤ rk u
  comp_le_right {P Q T : C} : good P → good Q → good T → ∀ (u : P ⟶ Q) (v : Q ⟶ T), rk (u ≫ v) ≤ rk v
  triangular {P P' Q Q' : C} {b : BinaryBicone P P'} {c : BinaryBicone Q Q'} : good P → good P' → good Q → good Q' → IsSum b → IsSum c →
    ∀ u : b.pt ⟶ c.pt, b.inl ≫ u ≫ c.snd = 0 → rk (b.inl ≫ u ≫ c.fst) + rk (b.inr ≫ u ≫ c.snd) ≤ rk u
  add_le {P Q : C} : good P → good Q → ∀ u v : P ⟶ Q, rk (u + v) ≤ rk u + rk v

def Rank.size {good : C → Prop} (ρ : Rank good) (P : C) : ℝ := ρ.rk (𝟙 P)

end SteinbergRankThree.Bundles.Curves
