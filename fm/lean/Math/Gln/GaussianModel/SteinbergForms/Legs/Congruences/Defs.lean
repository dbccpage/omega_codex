import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.Defs

noncomputable section

namespace SteinbergForms.Legs
open Abelian Matrix

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι] (P : QPlace)

def IsLimit (A : Torus V ι) (Λ Λ' : Submodule ℤ V) (Γ : Matrix ι ι Qbar) : Prop :=
  ∀ k : ℕ, ∃ γ : A.Hom A, LeAt P.p (Λ.map (γ.map.restrictScalars ℤ)) Λ' ∧ ∀ i j, P.v (γ.mat i j - Γ i j) ≤ P.v P.p ^ k

namespace Problem

def diag (x : Problem V ι α) (S : Finset ι) (a b : Qbar) : Matrix ι ι Qbar := x.frame * diagonal (fun i => if i ∈ S then a else b) * x.frame⁻¹

structure Longer (S : Finset ι) (y : Problem W ι α) (x : Problem V ι α) : Prop where
  two (i j) : (i ∈ S ↔ j ∈ S) → x.weight i = x.weight j
  weight (i) : y.weight i = if i ∈ S then x.weight i / P.p else x.weight i
  order : y.order = x.order
  vol : y.A.vol y.Λ y.H = P.p ^ S.card * x.A.vol x.Λ x.H
  tame (a) : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p

structure Neighbour (S : Finset ι) (y x : Problem V ι α) : Prop extends Longer P S y x where
  A : y.A = x.A
  H : y.H = x.H
  le : y.Λ ≤ x.Λ
  site (a) : y.site a - x.site a ∈ x.Λ

structure Splits (S : Finset ι) (y x : Problem V ι α) : Prop extends Neighbour P S y x where
  frame : y.frame = x.frame
  proj : IsLimit P x.A x.Λ x.Λ (x.diag S 1 0)
  up : IsLimit P x.A x.Λ y.Λ (x.diag S P.p 1)
  down : IsLimit P x.A y.Λ x.Λ (x.diag S (P.p : Qbar)⁻¹ 1)

structure Avoids (S : Finset ι) (y x : Problem V ι α) : Prop extends Neighbour P S y x where
  long : ∀ i ∈ S, ∀ j, x.weight i ≤ x.weight j
  frame (i j) : P.v (y.frame i j - x.frame i j) ≤ P.v P.p
  lie : ∃ Γ Γ' U B : Matrix ι ι Qbar, IsLimit P x.A x.Λ y.Λ Γ ∧ IsLimit P x.A y.Λ x.Λ Γ' ∧ Γ' * Γ = 1 ∧ (∀ i j, P.v (U i j) ≤ 1) ∧ P.v U.det = 1 ∧
    Γ * U = x.frame * B ∧ (∀ i, ∀ j ∈ S, P.v (B i j) ≤ P.v P.p) ∧ P.v (B.toSquareBlockProp (· ∉ S)).det = 1

end Problem
end SteinbergForms.Legs
