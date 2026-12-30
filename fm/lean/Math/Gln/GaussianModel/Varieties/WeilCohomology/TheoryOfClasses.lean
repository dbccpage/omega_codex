import Mathlib

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

structure Theory (k : Type) [Field k] (C : Type*) [Category C] [CartesianMonoidalCategory C] where
  A : C → Type u
  [ring : ∀ X, CommRing (A X)]
  [algebra : ∀ X, Algebra k (A X)]
  pull {X Y : C} : (X ⟶ Y) → A Y →ₐ[k] A X
  int {X Y : C} : A (X ⊗ Y) →ₗ[k] A X
  chi {X : C} : A X →ₗ[k] k
  Δ (X : C) : A (X ⊗ X)
  pull_id {X : C} (x) : pull (𝟙 X) x = x
  pull_pull {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (z) : pull f (pull g z) = pull (f ≫ g) z
  int_mul {X Y : C} (x φ) : int (pull (fst X Y) x * φ) = x * int φ
  pull_int {X Y Z : C} (f : X ⟶ Y) (φ) : pull f (int φ) = int (pull (lift (fst X Z ≫ f) (snd ..)) φ)
  int_snd {X Y : C} (y) : int (pull (snd X Y) y) = chi y • 1
  chi_int {X Y : C} (φ : A (X ⊗ Y)) : chi (int φ) = chi φ
  int_Δ {X Y : C} (f : X ⟶ Y) (φ) : int (pull (lift (fst X Y ≫ f) (snd ..)) (Δ Y) * φ) = pull (lift (𝟙 X) f) φ
  Δ_tensor (X Y : C) : Δ (X ⊗ Y) = pull (lift (fst .. ≫ fst ..) (snd .. ≫ fst ..)) (Δ X) * pull (lift (fst .. ≫ snd ..) (snd .. ≫ snd ..)) (Δ Y)

namespace Theory
attribute [instance] ring algebra
attribute [simp] pull_id pull_pull int_mul int_snd chi_int

variable {k : Type} [Field k] {C : Type*} [Category C] [CartesianMonoidalCategory C] {W X Y : C}

def through (T : Theory k C) (E X : C) : Submodule k (T.A (X ⊗ X)) :=
  .span k {T.int (T.pull (lift (fst _ E ≫ fst ..) (snd ..)) u * T.pull (lift (fst .. ≫ snd ..) (snd ..)) v) | (u) (v)}

theorem int_mul' (T : Theory k C) (f : X ⟶ W) (x φ) : T.int (T.pull (fst X Y ≫ f) x * φ) = T.pull f x * T.int φ := by
  rw [← pull_pull, int_mul]

variable (T : Theory ℝ C)

def complex : Theory ℂ C where
  A X := TensorProduct ℝ ℂ (T.A X)
  pull f := Algebra.TensorProduct.map (.id ℂ ℂ) (T.pull f)
  int := T.int.baseChange ℂ
  chi := (Algebra.linearMap ℝ ℂ ∘ₗ T.chi).liftBaseChange ℂ
  Δ X := 1 ⊗ₜ T.Δ X
  pull_id x := by induction x <;> simp_all
  pull_pull f g x := by induction x <;> simp_all
  int_mul x φ := by
    induction x with
    | tmul => induction φ <;> simp_all [mul_add]
    | _ => simp_all [add_mul]
  pull_int f φ := by induction φ <;> simp_all [pull_int]
  int_snd y := by induction y <;> simp_all [add_smul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', mul_comm]
  chi_int φ := by induction φ <;> simp_all
  int_Δ f φ := by induction φ <;> simp_all [int_Δ, mul_add]
  Δ_tensor X Y := by simp [T.Δ_tensor]

end Theory
end GaussianVarieties.Weil
