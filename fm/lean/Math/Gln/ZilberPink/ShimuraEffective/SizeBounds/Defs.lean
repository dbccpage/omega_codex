import Mathlib

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open MvPolynomial

def Big (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure IsGrowthScale (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def nx (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def lp (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def IsSmallAlgebraicNumber {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def IsSmallPolynomial {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, IsSmallAlgebraicNumber R (P.coeff m)

class FiniteCoordinates₂ (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] FiniteCoordinates₂.fin
instance (K : Type) : FiniteCoordinates₂ K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : FiniteCoordinates₂ ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : FiniteCoordinates₂ K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : FiniteCoordinates₂ K α] [b : FiniteCoordinates₂ K β] : FiniteCoordinates₂ K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : FiniteCoordinates₂ K α] : FiniteCoordinates₂ K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [FiniteCoordinates₂ K α] : FiniteCoordinates₂ K (Matrix σ τ α) := inferInstanceAs (FiniteCoordinates₂ K (σ → τ → α))
def cd (K α : Type) [FiniteCoordinates₂ K α] : ℕ := Fintype.card (FiniteCoordinates₂.ι K α)

structure FieldRelationFamily (K : Type) where
  W : Type
  r : W → K → K → Prop
def thC : FieldRelationFamily ℂ := ⟨Unit, fun _ x y => x = y⟩
def thR : FieldRelationFamily ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def complexValuationTheory : FieldRelationFamily ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : FieldRelationFamily K) {α β : Type} [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (FiniteCoordinates₂.ι K α) K) : K := eval (FiniteCoordinates₂.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, IsSmallPolynomial R P → IsSmallPolynomial R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def Dfn (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def Pol (f : α → β) : Prop := ∀ j, ∃ P, IsSmallPolynomial R P ∧ ∀ a, FiniteCoordinates₂.e (K := K) (f a) j = ev a P
def Als (b : β) : Prop := ∀ j, IsSmallAlgebraicNumber R (FiniteCoordinates₂.e (K := K) b j)
def IsRootOfSmallPolynomials (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (FiniteCoordinates₂.ι K (α × K)) K, IsSmallPolynomial R P ∧
  ev (a, FiniteCoordinates₂.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev DefinableComplex {α : Type} [FiniteCoordinates₂ ℂ α] (R : ℕ) (S : α → Prop) : Prop := Dfn thC R fun _ => S
abbrev DefinableReal {α : Type} [FiniteCoordinates₂ ℝ α] (R : ℕ) (S : α → Prop) : Prop := Dfn thR R fun _ => S
abbrev DefinableValued {α : Type} [FiniteCoordinates₂ ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := Dfn complexValuationTheory R fun O => S O.1
def HoldsAtPlacesAbove (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def InFieldWithHouseBound {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end ShimuraEffective
