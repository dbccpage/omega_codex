import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.Mixed

section

variable {k : CharactersWithLocalConditions.Fld} (pr : Prop)

def IsAdmitted {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) : Prop := IsSeparatedOfFiniteType f ∧ (pr → IsProper f)

structure IsStable (P : ℕ → ∀ {X : Scheme.{0}}, (X ⟶ Spec (.of k)) → X.Opens → Prop) : Prop where
  bot {d X} (f : X ⟶ Spec (.of k)) : IsAdmitted pr f → P d f ⊥
  mono {d X} (f : X ⟶ Spec (.of k)) (U) : IsAdmitted pr f → P d f U → P (d + 1) f U
  mid {d X Z} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W) : IsAdmitted pr f → IsTriple i V' V W → P d f V' → P d (i ≫ f) W → P d f V
  left {d X Z} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W) : IsAdmitted pr f → IsTriple i V' V W → P d (i ≫ f) W → P (d + 1) f V → P (d + 1) f V'
  exc {d X Y} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (V) : IsAdmitted pr f → IsProper π → IsRelProj f π → IsIso (π ∣_ V) → P d (π ≫ f) (π ⁻¹ᵁ V) → P d f V
  base (Y : Variety k) {O} (j : O ⟶ Y.Y) [IsOpenImmersion j] : (pr → IsIso j) → P Y.d (j ≫ Y.g) ⊤

end

def St_Devissage : Prop := ∀ (k : CharactersWithLocalConditions.Fld) {X : Scheme.{0}} (f : X ⟶ Spec (.of k)), IsSeparatedOfFiniteType f → (∃ d : ℕ, topologicalKrullDim X ≤ d) ∧
  ∀ pr P, IsStable (k := k) pr P → IsAdmitted pr f → ∀ (d : ℕ) (U : X.Opens), topologicalKrullDim U ≤ d → P d f U

end MainClauses.ArithmeticGeometry.Mixed
