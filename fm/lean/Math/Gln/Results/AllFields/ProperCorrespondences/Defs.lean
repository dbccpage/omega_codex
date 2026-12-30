import Gln.Results.Clauses.Motives.HomologicalMotives.Defs
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper prod pull Total pullTotal)

section

variable {X Y Z : Scheme.{0}}

def IsModification (π : Y ⟶ X) : Prop := ∃ W : X.Opens, Dense (W : Set X) ∧ Dense ((π ⁻¹ᵁ W : Y.Opens) : Set Y) ∧ IsIso (π ∣_ W)

def IsPure (d : ℕ) {R : Type} [CommRing R] (z : Z ⟶ Spec (.of R)) : Prop :=
  IsProper z ∧ ∃ U : Z.Opens, Dense (U : Set Z) ∧ SmoothOfRelativeDimension d (U.ι ≫ z)

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ]

def IsTrace {d : ℕ} (z : Z ⟶ Spec (.of κ)) (t : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d)) : Prop :=
  ∀ (Y : Scheme.{0}) (π : Y ⟶ Z), Chow.IsPure d (π ≫ z) → IsModification π → t = Chow.trace ℓ d (π ≫ z) ∘ₗ pull π (2 * d)

variable (ℓ) in
def trace (d : ℕ) (z : Z ⟶ Spec (.of κ)) : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d) := Classical.epsilon (IsTrace z)

def IsGysin (d : ℕ) (f : X ⟶ Spec (.of κ)) (b : Z ⟶ X) {i : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) : Prop :=
  ∀ (j : ℕ) (h : i + j = 2 * d) x y, trace ℓ d f (adicCupProduct _ h (G x) y) = trace ℓ d (b ≫ f) (adicCupProduct _ h x (pull b j y))

variable (ℓ) in
def gysin (d : ℕ) (f : X ⟶ Spec (.of κ)) (b : Z ⟶ X) (i : ℕ) : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i := Classical.epsilon (IsGysin d f b)

variable (h : Hyper ℓ κ)

def integral (d : ℕ) (z : Z ⟶ Spec (.of κ)) : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  Classical.epsilon fun t => ∀ x, trace ℓ d z x = t x • prod d fun _ => h.h d

def IsPush (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (b : Z ⟶ Y) {i i' : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i') : Prop :=
  ∀ (j : ℕ) (h₁ : i' + j = 2 * d) (h₂ : i + j = 2 * e) x w, integral h d y (adicCupProduct _ h₁ (G x) w) = integral h e (b ≫ y) (adicCupProduct _ h₂ x (pull b j w))

def push (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (b : Z ⟶ Y) (i i' : ℕ) : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i' := Classical.epsilon (IsPush h e d y b)

def pushTotal (e d : ℕ) (y : Y ⟶ Spec (.of κ)) (b : Z ⟶ Y) : Total ℓ Z →ₗ[ℚ_[ℓ]] Total ℓ Y :=
  toModule ℚ_[ℓ] ℕ _ fun i => if 2 * e ≤ i + 2 * d then lof ℚ_[ℓ] ℕ (H ℓ Y) _ ∘ₗ push h e d y b i (i + 2 * d - 2 * e) else 0

end

variable {k : CharactersWithLocalConditions.Fld}

structure Correspondence (d : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) where
  Z : Scheme.{0}
  g : Z ⟶ Spec (.of k)
  a : Z ⟶ X
  b : Z ⟶ X
  ha : a ≫ f = g
  hb : b ≫ f = g
  pure : IsPure d g

def Correspondence.act {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (c : Correspondence d f) : Module.End ℚ_[ℓ] (Projector.Cohomology f ℓ i) :=
  gysin ℓ d (Limits.pullback.snd f _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) i

variable (k) in
structure Variety where
  X : Scheme.{0}
  f : X ⟶ Spec (.of k)
  d : ℕ
  smooth : Proper.IsSmoothProper d f

abbrev Variety.bar (X : Variety k) : Scheme.{0} := UnitarySimilitudeShimura.bc X.f (algebraMap k CharactersWithLocalConditions.Qb)

structure Roof (X Y : Variety k) (r : ℤ) where
  Z : Scheme.{0}
  g : Z ⟶ Spec (.of k)
  a : Z ⟶ X.X
  b : Z ⟶ Y.X
  ha : a ≫ X.f = g
  hb : b ≫ Y.f = g
  e : ℕ
  pure : IsPure e g
  degree : e + r = Y.d

def Roof.act {X Y : Variety k} {r : ℤ} (c : Roof X Y r) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) : Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar :=
  pushTotal h c.e Y.d (Limits.pullback.snd Y.f _) (UnitarySimilitudeShimura.bcMap _ c.b c.hb) ∘ₗ pullTotal ℓ (UnitarySimilitudeShimura.bcMap _ c.a c.ha)

def Variety.galois (X : Variety k) (ℓ : ℕ) [Fact ℓ.Prime] (g : Gal(CharactersWithLocalConditions.Qb/k)) : Module.End ℚ_[ℓ] (Total ℓ X.bar) :=
  pullTotal ℓ (UnitarySimilitudeShimura.galMap X.f (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb))

structure Chart (X : Variety k) where
  Y : Chow.Variety k
  π : Y.X ⟶ X.X
  w : π ≫ X.f = Y.f
  dim : Y.d = X.d
  modification : IsModification π

def Chart.up {X : Variety k} (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] : Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ C.Y.bar := pullTotal ℓ (UnitarySimilitudeShimura.bcMap _ C.π C.w)

def Chart.down {X : Variety k} (C : Chart X) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) : Total ℓ C.Y.bar →ₗ[ℚ_[ℓ]] Total ℓ X.bar :=
  pushTotal h X.d X.d (Limits.pullback.snd X.f _) (UnitarySimilitudeShimura.bcMap _ C.π C.w)

def IsAlgebraic (Y Y' : Chow.Variety k) (r : ℤ) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ CharactersWithLocalConditions.Qb → Total ℓ Y.bar →ₗ[ℚ_[ℓ]] Total ℓ Y'.bar) : Prop :=
  ∃ p : Chow.Roof Y Y' r →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u ℓ h = p.sum fun c q => (q : ℚ_[ℓ]) • c.act h

end MainClauses.ArithmeticGeometry.ProperChow
