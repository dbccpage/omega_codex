import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Defs

namespace SteinbergRankThree.Picard
open Finset MvPolynomial

namespace Local

variable {σ : Type}

noncomputable def jet (s : ℝ) (Q : MvPolynomial σ ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials σ ℝ).constr ℝ fun m => s ^ m.degree * (m.prod fun _ k => (k.factorial : ℝ)) * Q.coeff m

def ann (Q : MvPolynomial σ ℝ) : Ideal (MvPolynomial σ ℝ) where
  carrier := {g | ∀ s h, jet s Q (h * g) = 0}
  zero_mem' := by simp
  add_mem' a b s h := by rw [mul_add, map_add, a, b, add_zero]
  smul_mem' c _ a s h := by rw [smul_eq_mul, ← mul_assoc, a]

noncomputable def along : (σ →₀ ℤ) →ₗ[ℤ] MvPolynomial σ ℝ := Finsupp.linearCombination ℤ X

noncomputable def toInt : (σ →₀ ℕ) →+ σ →₀ ℤ := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp] theorem toInt_apply (d : σ →₀ ℕ) (j) : toInt d j = d j := rfl

@[simp] theorem toInt_single (j : σ) (k : ℕ) : toInt (.single j k) = .single j k := by simp [toInt]

end Local

namespace Cox

variable {Λ S : Type} [AddCommMonoid Λ] [CommRing S] (C : Cox Λ S)

structure Net where
  line : Λ
  n : ℕ
  x : Fin n → S
  isNet : C.IsNet line x

noncomputable instance : DecidableEq C.Net := Classical.decEq _

structure Slice where
  F : Finset C.Net
  D : F → ℕ
  E : Graded (fun a : F → ℕ => C.sec (∑ j, a j • j.1.line)) D
  regular : E.Regular fun j => j.1.x
  kills : E.Kills 0 C.ϖ

noncomputable def line : (C.Net →₀ ℕ) →ₗ[ℕ] Λ := Finsupp.linearCombination ℕ Net.line

namespace Slice

variable {C} (Y : C.Slice)

def Inside (a : C.Net → ℤ) : Prop := ∀ j : Y.F, 0 ≤ a j ∧ a j ≤ Y.D j

def rank (a : C.Net → ℤ) : ℝ := Y.E.rank fun j => (a j).toNat

def Kills (d : C.Net →₀ ℕ) (s : S) : Prop := Y.E.Kills (fun j => d j) s

structure IsPoly (Q : MvPolynomial C.Net ℝ) : Prop where
  degree (j) : Q.degreeOf j ≤ if j ∈ Y.F then j.n else 0
  rank (a) : Y.Inside a → Y.rank a = eval (fun j => (a j : ℝ)) Q

end Slice

open Local in
structure Operators (Z : (C.Net →₀ ℕ) → S → Prop) (Rel : ∀ {n}, (Fin n → C.Net →₀ ℤ) → Prop) (A : Type) [CommRing A] where
  deg : (C.Net →₀ ℤ) → Set A
  ρ : (C.Net →₀ ℕ) → S → A
  mem {d s} : s ∈ C.sec (C.line d) → ρ d s ∈ deg (toInt d)
  add {d s t} : s ∈ C.sec (C.line d) → t ∈ C.sec (C.line d) → ρ d (s + t) = ρ d s + ρ d t
  mul {d e s t} : s ∈ C.sec (C.line d) → t ∈ C.sec (C.line e) → ρ (d + e) (s * t) = ρ d s * ρ e t
  zero {d s} : s ∈ C.sec (C.line d) → Z d s → ρ d s = 0
  cancel (j : C.Net) {φ} : (∀ c, ρ (.single j 1) (j.x c) * φ = 0) → φ = 0
  divide (j : C.Net) {d} {y : Fin j.n → A} : (∀ c, y c ∈ deg d) → (∀ c c', ρ (.single j 1) (j.x c) * y c' = ρ (.single j 1) (j.x c') * y c) →
    ∃ φ ∈ deg (d - .single j 1), ∀ c, ρ (.single j 1) (j.x c) * φ = y c
  count {n d} {φ : Fin n → A} : (∀ i, φ i ∈ deg (d i)) →
    (∀ 𝔭 : Ideal A, 𝔭.IsPrime → (∀ i, φ i ∈ 𝔭) → ∃ j : C.Net, ∀ c, ρ (.single j 1) (j.x c) ∈ 𝔭) → Rel d

end Cox

end SteinbergRankThree.Picard
