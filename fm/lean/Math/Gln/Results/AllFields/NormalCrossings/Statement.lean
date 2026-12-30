import Gln.Results.Clauses.Schemes.Modifications.Steps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.Resolution

def IsSimpleNormalCrossings (d : ℕ) {Y S : Scheme.{0}} (g : Y ⟶ S) {n : ℕ} (D : Fin n → Y.IdealSheafData) : Prop :=
  ∀ I : Finset (Fin n), SmoothOfRelativeDimension (d - I.card) ((I.sup D).subschemeι ≫ g) ∧ (d < I.card → I.sup D = ⊤)

def St_NormalCrossings : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) (U : X.Opens), IsIntegral X → IsProjective f →
    (U : Set X).Nonempty → SmoothOfRelativeDimension d (U.ι ≫ f) →
    ∃ (Y : Scheme.{0}) (π : Y ⟶ X) (n : ℕ) (D : Fin n → Y.IdealSheafData), IsIntegral Y ∧ IsVariety d (π ≫ f) ∧ IsIso (π ∣_ U) ∧
      IsSimpleNormalCrossings d (π ≫ f) D ∧ ((π ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ = ⋃ i, ((D i).support : Set Y)

end MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.SchemeModifications

def IsPrincipalOpen {X : Scheme.{0}} (O : X.Opens) : Prop := ∀ x : X, ∃ (U : X.Opens) (s : Γ(X, U)), x ∈ U ∧ X.basicOpen s = U ⊓ O

def St_chart : Prop := ∀ (κ : Type) [Field κ] (A : Scheme.{0}) (a : A ⟶ Spec (.of κ)) (N : ℕ) (t : Fin N → Γ(A, ⊤)),
  (∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of κ)) (s : Fin N → Γ(T, ⊤)), ∃! b : T ⟶ A, b ≫ a = g ∧ ∀ i, b.appTop (t i) = s i) →
  IsIntegral A ∧ SmoothOfRelativeDimension N a ∧ ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of κ)) (j : A ⟶ X) (_ : IsOpenImmersion j),
    IsIntegral X ∧ IsProjective f ∧ j ≫ f = a ∧ IsPrincipalOpen j.opensRange

def St_krull : Prop := ∀ (Y : Scheme.{0}) [IsIntegral Y] [IsLocallyNoetherian Y] (O : Y.Opens) (n : ℕ) (D : Fin n → Y.IdealSheafData), IsPrincipalOpen O →
  (∀ a, ((D a).support : Set Y) ≠ Set.univ) → (O : Set Y)ᶜ ⊆ ⋃ a, ((D a).support : Set Y) →
  ∀ y ∉ O, ∃ a, ∃ C ∈ irreducibleComponents (D a).subscheme, y ∈ (D a).subschemeι '' C ∧ (D a).subschemeι '' C ⊆ (O : Set Y)ᶜ

def St_components : Prop := ∀ (κ : Type) [Field κ] (Z : Scheme.{0}) (z : Z ⟶ Spec (.of κ)) [Smooth z] [QuasiCompact z], ∀ C ∈ irreducibleComponents Z, IsOpen C

def St_family : Prop := ∀ (κ : Type) [Field κ] (Y : Scheme.{0}) (g : Y ⟶ Spec (.of κ)) (d n : ℕ) (D : Fin n → Y.IdealSheafData), IsVariety d g → IsSimpleNormalCrossings d g D →
  ∃ Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop, (∀ Z i, Q Z i → IsClosedImmersion i ∧ ∃ e, IsVariety e (i ≫ g)) ∧ Q Y (𝟙 Y) ∧
    (∀ Z i Z' i', Q Z i → Q Z' i' → ∃ Z'' i'', Q Z'' i'' ∧ Set.range i'' = Set.range i ∩ Set.range i') ∧
    ∀ (a) (V : (D a).subscheme.Opens), IsClosed (V : Set (D a).subscheme) → Q V (V.ι ≫ (D a).subschemeι)

end MainClauses.ArithmeticGeometry.SchemeModifications
