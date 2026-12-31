import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace KhovanskiiBound

open Filter Topology

noncomputable section

def tw : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tw k x

abbrev Fn (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (Fn ι)) : Submodule ℝ (Fn ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def coordinatePartialDeriv₃ (j : ι) (f : Fn ι) : Fn ι := fun x => fderiv ℝ f x (Pi.single j 1)

def Chain (α : ℕ) : List (Fn ι) → Prop
  | [] => True
  | φ :: L => Chain α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, coordinatePartialDeriv₃ j φ ∈ W (φ :: L) ^ α

def HasFormatAtMost (S : ℕ) (L : List (Fn ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ Chain S L

def HasInvertibleJacobian (H : ι → Fn ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def Iso (g : Fn ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def KhovanskiiPfaffianBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Fn ι)) (H : ι → Fn ι) (P : Finset (ι → ℝ)), HasFormatAtMost S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ HasInvertibleJacobian H p) → P.card ≤ tw 3 S

def PilaWilkieHabeggerPilaCount : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (Fn ι)) (g : Fn ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), HasFormatAtMost S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ Iso g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ tw (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end KhovanskiiBound
