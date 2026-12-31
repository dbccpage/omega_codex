import Gln.Results.AllFields.ProperMotives.Defs
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristicSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristic

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Filter NumberField ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Complete

open Resolution (IsProjective)

def St_Chow : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] (X : Scheme.{0}) (f : X ⟶ Spec (.of κ)) (e : End X), IsIntegral X → IsProper f → e ≫ f = f → IsOfFinOrder e →
  ∃ (Y : Scheme.{0}) (π : Y ⟶ X) (W : X.Opens) (δ : Y ⟶ Y), IsIntegral Y ∧ IsProjective (π ≫ f) ∧ (W : Set X).Nonempty ∧ IsIso (π ∣_ W) ∧ δ ≫ π = π ≫ e

def St_Modify : Prop := ∀ (κ : Type) [Field κ] [CharZero κ] (X : Scheme.{0}) (f : X ⟶ Spec (.of κ)) (e : End X), IsIntegral X → IsProper f → e ≫ f = f → IsOfFinOrder e →
  ∃ (d : ℕ) (Y : Scheme.{0}) (π : Y ⟶ X) (W : X.Opens) (δ : End Y), IsIntegral Y ∧ IsVariety d (π ≫ f) ∧ (W : Set X).Nonempty ∧ IsIso (π ∣_ W) ∧ IsProper π ∧ IsRelProj f π ∧
    topologicalKrullDim Y = topologicalKrullDim X ∧ δ ≫ π = π ≫ e ∧ IsOfFinOrder δ

structure Pair (k : CharactersWithLocalConditions.Fld) where
  X : Scheme.{0}
  f : X ⟶ Spec (.of k)
  e : End X
  comm : e ≫ f = f
  proper : IsProper f

variable {k : CharactersWithLocalConditions.Fld}

def Pair.IsMap (B A : Pair k) (π : B.X ⟶ A.X) : Prop := π ≫ A.f = B.f ∧ B.e ≫ π = π ≫ A.e

def Pair.Keeps (A : Pair k) (U : A.X.Opens) : Prop := (show A.X ⟶ A.X from A.e) ⁻¹ᵁ U ≤ U

def Pair.Moves (A : Pair k) (V : A.X.Opens) : Prop := ∃ (ι : Type) (_ : Finite ι) (U : ι → A.X.Opens) (s : ι → ι),
  V = ⨆ a, U a ∧ (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧ ∀ a, s a ≠ a ∧ (show A.X ⟶ A.X from A.e) ⁻¹ᵁ U a ≤ U (s a)

def Pair.Leaves (A : Pair k) (V : A.X.Opens) : Prop := ∃ N : ℕ, (show A.X ⟶ A.X from A.e ^ N) ⁻¹ᵁ V = ⊥

structure IsStable (P : ∀ A : Pair k, A.X.Opens → Prop) : Prop where
  free (A : Pair k) (V) : A.Keeps V → A.Moves V ∨ A.Leaves V → P A V
  mid (A Z : Pair k) (i : Z.X ⟶ A.X) (V' V W) : Z.IsMap A i → IsTriple i V' V W → A.Keeps V' → A.Keeps V → P A V' → P Z W → P A V
  left (A Z : Pair k) (i : Z.X ⟶ A.X) (V' V W) : Z.IsMap A i → IsTriple i V' V W → A.Keeps V' → A.Keeps V → P Z W → P A V → P A V'
  exc (A B : Pair k) (π : B.X ⟶ A.X) (V) : B.IsMap A π → IsRelProj A.f π → IsIso (π ∣_ V) → A.Keeps V → P B (π ⁻¹ᵁ V) → P A V
  base (A : Pair k) (d) : IsVariety d A.f → P A ⊤

def St_Finite : Prop := ∀ (k : CharactersWithLocalConditions.Fld) P, IsStable (k := k) P → ∀ A : Pair k, IsOfFinOrder A.e → ∀ U, A.Keeps U → P A U

def St_Periodic : Prop := ∀ (k : CharactersWithLocalConditions.Fld) P, IsStable (k := k) P → ∀ A : Pair k, IsPeriodic A.e → P A ⊤

section

variable (A : Pair k) (U : A.X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def Pair.act (g : Gal(CharactersWithLocalConditions.Qb/k)) : Mixed.fibre A.f ⟶ Mixed.fibre A.f := UnitarySimilitudeShimura.bcMap (f := A.f) (f' := A.f) (algebraMap k CharactersWithLocalConditions.Qb) A.e A.comm ≫ gal A.f g

def Pair.tower : Tower Gal(CharactersWithLocalConditions.Qb/k) ℓ where
  M n := .of ℤ_[ℓ] (RelativeEtaleCohomology₂ (fibreOpen A.f U) (EtaleCohomologyTheory.Zn ℓ n) i)
  red h := RelativeEtaleCohomology₂.map _ (EtaleCohomologyTheory.Zn.r h) i
  act g n := RelativeEtaleCohomology₂.pull (A.act g) _ _ (EtaleCohomologyTheory.Zn ℓ n) i

def Pair.space : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ] := ⟨(EtaleCohomologyTheory.W ℓ).H (Mixed.fibre A.f) i, fun g => (EtaleCohomologyTheory.W ℓ).pull (A.act g) i⟩

end

def St_Finiteness : Prop := ∀ (k : CharactersWithLocalConditions.Fld) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)), IsProper f → ∀ (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime],
  ∃ χ, Proper.Euler.Good (relTower f U ℓ) χ

def St_Free : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (A : Pair k) (V), A.Keeps V → A.Moves V ∨ A.Leaves V → ∀ (ℓ : ℕ) [Fact ℓ.Prime], Proper.Euler.Good (A.tower V ℓ) fun _ _ => 0

def St_Euler : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (A : Pair k), IsPeriodic A.e → ∃ L : List ({B : Pair k // ∃ d, IsVariety d B.f} × ℤ),
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ᶠ n in atTop, ∀ g, Proper.euler (A.space ℓ) n g = (L.map fun t => (t.2 : ℚ_[ℓ]) * Proper.euler (t.1.1.space ℓ) n g).sum

end MainClauses.ArithmeticGeometry.Complete
