import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.Descent.Cone

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

abbrev IsComplete (σ : Stability D) : Prop := σ.Complete σ.mass

abbrev InHeart (σ : Stability D) (E : D) : Prop := σ.Between (-(π / 2)) (π / 2) E

def rank (σ : Stability D) (E : D) : ℝ := (σ.Z E).re

structure IsTest (σ : Stability D) (t : D → ℝ) (a : ℝ) : Prop where
  additive : TriAdditive t
  bound (E : D) : |t E| ≤ a * σ.mass E

structure Comparable (σ τ : Stability D) (C : ℝ) : Prop where
  le (E : D) : τ.mass E ≤ C * σ.mass E
  ge (E : D) : σ.mass E ≤ C * τ.mass E

def Steep (σ : Stability D) (δ : D → ℝ) (β : ℝ) : Prop := ∀ ⦃E⦄, σ.Between (π / 2 - β) (π / 2 + β) E → β * σ.mass E ≤ δ E

structure IsShear (σ τ : Stability D) (δ : D → ℝ) : Prop where
  re (E : D) : rank τ E = rank σ E
  im (E : D) : (τ.Z E).im = δ E
  below (E : D) : τ.below (π / 2) E ↔ σ.below (π / 2) E

structure Slopes (σ : Stability D) (δ : D → ℝ) (a b : ℝ) (E : D) : Prop where
  heart : InHeart σ E
  sub {A B : D} : IsExt A E B → InHeart σ A → InHeart σ B → a * rank σ A ≤ δ A
  quot {A B : D} : IsExt A E B → InHeart σ A → InHeart σ B → δ B ≤ b * rank σ B

def Slight (σ : Stability D) (up : D → D) (κ : ℝ) : Prop := ∀ E, ∃ f : E ⟶ up E, ConeLE σ.mass f (κ * σ.mass E)

def Natural (Φ : D ⥤ D) (ν : ∀ E, E ⟶ Φ.obj E) : Prop := ∀ ⦃A B⦄ (f : A ⟶ B), f ≫ ν B = ν A ≫ Φ.map f

variable (D) in
structure Point where
  up : D ⥤ D
  [commShift : up.CommShift ℤ]
  [triangulated : up.IsTriangulated]
  [equivalence : up.IsEquivalence]
  x (E : D) : E ⟶ up.obj E
  comm {A B : D} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  koszul (E : D) : Nonempty (cone (x (up.obj E)) ≅ cone (x E))
  shift (E : D) : Nonempty (cone (x (E⟦(-1 : ℤ)⟧)) ≅ (cone (x E))⟦(-1 : ℤ)⟧)

attribute [instance] Point.commShift Point.triangulated Point.equivalence

namespace Point
variable (L : Point D)

abbrev fib (E : D) : D := cone (L.x E)

def Kills {T : D} : ℕ → ∀ {E : D}, (T ⟶ E) → Prop
  | 0, _, e => e = 0
  | n + 1, E, e => Kills n (e ≫ L.x E)

inductive IsPow : ℕ → ∀ {A E : D}, (A ⟶ E) → Prop
  | zero {A E : D} (y : A ⟶ E) : IsIso y → IsPow 0 y
  | succ {n : ℕ} {A E : D} {y : L.up.obj A ⟶ E} : IsPow n y → IsPow (n + 1) (L.x A ≫ y)

def Descends (σ : Stability D) (M : D) (a b : ℝ) : Prop :=
  ∃ V W : D, (∀ ζ : D → ℝ, TriAdditive ζ → ζ M = ζ (L.fib V) + ζ W) ∧ σ.mass (L.fib V) ≤ a ∧ σ.mass W ≤ b

end Point

def Faint (σ : Stability D) {A B : D} (f : A ⟶ B) (η : ℝ) : Prop := ∃ (K : D) (a : A ⟶ K) (b : K ⟶ B), a ≫ b = f ∧ σ.mass K ≤ η

end FormsAsCovers.Shear
