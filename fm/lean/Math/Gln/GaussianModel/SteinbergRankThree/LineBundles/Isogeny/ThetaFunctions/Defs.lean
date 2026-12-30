import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny
open scoped UpperHalfPlane Real ComplexConjugate
variable (τ : ℍ)

def period : ℤ × ℤ →+ ℂ := .mk' (fun p => p.1 + p.2 * (τ : ℂ)) fun _ _ => by simp; ring

def periods : AddSubgroup ℂ := (period τ).range

def Apart {ι : Type*} (y : ι → ℂ) : Prop := Pairwise fun i j => y i - y j ∉ periods τ

def multiplier (d : ℤ) (c : ℂ) (p : ℤ × ℤ) (y : ℂ) : ℂ :=
  (-1) ^ (d * (p.1 + p.2 + p.1 * p.2)) * Complex.exp (π / τ.im * conj (period τ p) * (d * (y + period τ p / 2) + c))

def Automorphic {V : Type*} [SMul ℂ V] (d : ℤ) (c : ℂ) (f : ℂ → V) : Prop := ∀ p y, f (y + period τ p) = multiplier τ d c p y • f y

def Sec (d : ℤ) (c : ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ Automorphic τ d c f}
  zero_mem' := ⟨differentiable_const _, by simp [Automorphic]⟩
  add_mem' a b := ⟨a.1.add b.1, fun p y => by simp [a.2 p y, b.2 p y, mul_add]⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun p y => by simp [a.2 p y, mul_left_comm]⟩
