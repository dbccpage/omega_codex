import Gln.Reciprocity.FontaineMazur.Traces.Pairing

noncomputable section

open Set CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Fine

variable {P : Points} {Θ H A B : Type}

structure Box (P : Points) (Θ : Type) where
  pt : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω], (Ω → Θ) → P.Point Ω
  relabel_pt : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) (ξ : A → Θ),
    P.relabel e (pt ξ) = pt fun x => ξ (e.symm x)
  pt_fst : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (ξ : A → Θ),
    (pt fun x : A × B => ξ x.1) = P.sum (pt ξ) 0

variable [AddCommGroup Θ]

def displace (ξ : A → Θ) (d : B → Θ) (x : A × B) : Θ := ξ x.1 + d x.2

@[simp] theorem displace_apply (ξ : A → Θ) (d : B → Θ) (x : A × B) : displace ξ d x = ξ x.1 + d x.2 := rfl

namespace Descent

def Invariant (K : Set Θ) (ξ : A → Θ) : Prop := ∀ h ∈ K, ∃ g : Equiv.Perm A, ∀ a, ξ (g a) = ξ a + h

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

def Over (s : ℝ≥0) (η : ℝ) (x : P.Point (A × B)) (a : P.Point A) (b : P.Point B) : Prop :=
  dist x (P.sum (a ∔ s • P.neg A) b) ≤ s * ‖P.neg A‖ + η

def tiny (T : ℕ) : ℝ := ((T : ℝ) ^ 1000)⁻¹

structure Balls (π : Θ →+ Θ) (Z : ℕ → Set Θ) : Prop where
  zero : ∀ b, 0 ∈ Z b
  add : ∀ {b x y}, x ∈ Z b → y ∈ Z b → x + y ∈ Z (b + 1)
  map : ∀ {b x}, x ∈ Z b → π x ∈ Z (b + 1)

end Descent

open Descent

namespace Box

variable (Y : Box P Θ) (β : P.Pairing)

structure Reads (K : Set Θ) (T : ℝ≥0) (η : ℝ) : Prop where
  norm_le : ∀ {A : Type} [Finite A] [Nonempty A] {ξ : A → Θ}, Invariant K ξ → ‖Y.pt ξ‖ ≤ T
  mass_le : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {ξ : A → Θ}, Invariant K ξ →
    ∀ d : B → Θ, |P.mass (Y.pt (displace ξ d)) - P.mass (Y.pt ξ)| ≤ η * (‖P.neg A‖ + 1)
  isOver : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {ξ : A → Θ}, Invariant K ξ →
    ∀ d : B → Θ, Over T η (Y.pt (displace ξ d)) (Y.pt ξ) 0
  isOver_top : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {ξ : A → Θ}, Invariant univ ξ →
    ∀ d : B → Θ, Over T 0 (Y.pt (displace ξ d)) (Y.pt ξ) 0

def sees [Finite A] [Nonempty A] [Finite B] [Nonempty B] (ξ : A → Θ) (d : B → Θ) : ℝ :=
  β.pair (P.sum (P.neg A) 0) (Y.pt (displace ξ d)) + P.mass (Y.pt ξ)

variable [Finite Θ]

def excess [Finite A] [Nonempty A] (ξ : A → Θ) : ℝ :=
  β.pair (P.sum (P.neg A) 0) (Y.pt (displace ξ id)) + P.mass (Y.pt id)

def Short (Z : Set Θ) (ε : ℝ) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (d : S → Θ), (∀ z, d z ∈ Z) →
    β.dis (Y.pt (displace id d)) (P.sum (Y.pt id) 0) ≤ ε

def Shears (Y' : Box P Θ) (θ : Θ → Θ) (ε : ℝ) : Prop :=
  dist ((Y.pt fun x : Θ × Θ => x.1 - θ x.2) ∔ Y'.pt Prod.snd) (P.sum (Y.pt id) (Y'.pt id)) ≤ ε

structure Tame [AddCommGroup H] [Finite H] (ι : H →+ Θ) (T : ℕ) : Prop where
  reads : Y.Reads (range ι) T (tiny T)
  excess_le : Y.excess β ι ≤ tiny T

end Box

structure Descent.Stage [Finite Θ] [AddCommGroup H] [Finite H] (β γ : P.Pairing) (Y Y' : Box P Θ)
    (ι : H →+ Θ) (π : Θ →+ Θ) (Z : Set Θ) (g T : ℕ) : Prop where
  reads : Y.Reads (range ι) g (tiny T)
  small : Y.Tame β ι T
  large : Y'.Tame β ι T
  shears : ∀ k, k + 2 * g ≤ T → Y.Shears Y' π^[k] (tiny T)
  short : Y.Short γ Z (tiny T)

end FontaineMazurTheory.Fine
