import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CuspForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.DeterminantCentral
import Mathlib.Algebra.Polynomial.Bivariate

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Finset Polynomial
open Newton
open Capelli (Mat Weights HasCharacter HasParameters leftFunDerivation traceless weyl)
open Tail (rightDer shiftW Natural)
open scoped MatrixGroups Classical

variable {n k : ℕ} {κ : Type}

def minors (i : ℕ) (g : Mat n) : ℝ := ‖fun a b : Fin i → Fin n => ((Matrix.of g).submatrix a b).det‖

def harish (σ : ℝ) (g : Mat n) : ℝ := (minors (n / 2) g * minors (n - n / 2) g) ^ (2 * σ) / ∏ i ∈ range n, minors i g ^ 2

def rightEnd (e : Bool) (a b : Fin n) : Module.End ℂ (Weights n) where
  toFun := rightDer e a b
  map_add' f g := Weights.ext fun _ h => (Weights.of_apply h).trans <|
    (wirtingerDeriv_add (f.diff h) (g.diff h) e _).trans (by rw [Weights.add_apply]; congr 1 <;> symm <;> exact Weights.of_apply h)
  map_smul' c f := Weights.ext fun _ h => (Weights.of_apply h).trans <|
    (wirtinger_const_smul (f.diff h) c e _).trans (congrArg (c * ·) (by symm; exact Weights.of_apply h))

def rightF (e : Bool) : Matrix (Fin n) (Fin n) (Module.End ℂ (Weights n)) := traceless fun a b => rightEnd e b a

def rights (L : List (Bool × Fin n × Fin n)) : Module.End ℂ (Weights n) := (L.map fun q => rightF q.1 q.2.1 q.2.2).prod

structure IsCoef (σ : ℝ) (μ : Bool → Fin n → ℂ) (N : ℕ) (u : κ → Weights n) : Prop where
  char (i e) : HasParameters (rightF e) (μ e) (u i)
  bdd (L : List _) : L.length ≤ N → Thom.Bdd (invertibles n) (fun a : κ × SL(n, ℂ) => harish σ (a.2 · ·)) fun a => ⇑(shiftW a.2 (rights L (u a.1)))

def pair (a b : ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := .diagonal (Fin.cons a (Fin.cons b 1))

def unip (w : Fin (k + 1) → ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := 1 + .vecMulVec (Pi.single 0 1) (Fin.cons 0 w)

def mean (φ : (Fin (k + 1) → ℂ) → ℂ) (R l : ℝ) (u : Weights (k + 2)) : ℂ := ∫ w, φ w * u (Matrix.of.symm (unip (R • w) * pair l l⁻¹))

structure Kernels (φ : κ → (Fin (k + 1) → ℂ) → ℂ) : Prop where
  support : ∃ r, ∀ i w, φ i w ≠ 0 → ‖w‖ ≤ r
  bdd : Thom.Bdd .univ 1 φ

def Gains (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) (δ : ℝ) (N : ℕ) (D : Module.End ℂ (Weights (k + 2))) : Prop :=
  ∀ {κ : Type} {u φ} {R l : κ → ℝ}, IsCoef σ μ N u → Kernels φ → (∀ i, 1 ≤ l i ∧ l i ^ 2 ≤ R i) →
    ∃ C, ∀ i, ‖mean (φ i) (R i) (l i) (D (u i))‖ ≤ C * ((R i * l i) ^ (1 - δ) / R i ^ (2 * (k + 1)))

def block {A : Type*} [Ring A] (r : Matrix (Fin (k + 2)) (Fin (k + 2)) A) (t : A) : A := (r 0 0 - t) * (r 1 1 - 1 - t) - r 0 1 * r 1 0

def Separates (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) : Prop := ∀ j : ℤ, ∃ Q : ℂ[X][X], Q.evalEval 0 0 = 1 ∧ ∃ δ > 0, ∃ N, ∀ c : ℂ,
  Gains σ μ δ N (aeval (block (rightF (n := k + 2) false) (leftFunDerivation false 0 0 + algebraMap ℂ _ ((j + c) / 2))) (Q.eval (C c)))

def poisson : FormOperator n := ∑ i, ∑ a, mul (gC i a) * (cliff (contract (idx false (.inl i))) * cliff (contract (idx false (.inr a))))

def casimir : FormOperator n := hat poisson

def IsEuler (T T' : ℝ → FormOperator n) : Prop := ∀ W x, ∀ R > 0, HasDerivAt (T · W x) (R⁻¹ • T' R W x) R

def euler (T : ℝ → FormOperator n) (R : ℝ) : FormOperator n := if h : 0 < R ∧ ∃ T', IsEuler T T' then h.2.choose R else 0

def project (Q : ℂ[X][X]) (T : ℝ → FormOperator n) (R : ℝ) : FormOperator n := Q.sum fun j q => aeval casimir q * euler^[j] T R

def rightD (e : Bool) : Matrix (Fin n) (Fin n) (FormOperator n) := traceless fun a b => (weyl e).R b a

structure IsSource (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) (N : ℕ) (W : κ → Forms (k + 2)) : Prop where
  slides (i) : Capelli.Slides (W i)
  degree (i) : IsDegree (2 * k + 2) (W i)
  within : ∃ r, ∀ i, W i ∈ within _ r
  char (i e) : HasParameters (rightD e) (μ e) (W i)
  tame (L : List (Bool × Fin (k + 2) × Fin (k + 2))) : L.length ≤ N → (fun i => (L.map fun q => rightD q.1 q.2.1 q.2.2).prod (W i)) ∈ tame (harish σ ·.1) κ

def Falls (δ : ℝ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ L H, ∃ C, ∀ i R l x, 1 ≤ R → 1 ≤ l → l ^ 2 ≤ H * R → Natural H l x →
  ‖Tail.word l x L (X R i x)‖ ≤ C * ((R * l) ^ (-δ) / l ^ (2 * k + 3))

def steps (n : ℕ) : Set (ℝ → FormOperator n) :=
  {fun R => d₁ * S R * d₂ + (S R * d₂ - d₂ * S R) * d₁, fun R => P R * d₁, fun R => P R * d₂, fun R => d₁ * P R * d₂}

def Projects (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) : Prop := ∃ Q : ℂ[X][X], Q.evalEval 0 0 = 1 ∧ ∃ δ > 0, ∃ N,
  ∀ {κ : Type} {W : κ → Forms (k + 2)}, IsSource σ μ N W → ∀ T ∈ steps (k + 2), Falls δ fun R i => project Q T R (W i)

end FormsAsCovers.Summit.Tempered
