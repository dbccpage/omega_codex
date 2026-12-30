import Gln.Results.AllFields.OpenVarieties.CompactificationStatement
import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Results.AllFields.WeightFiltration.RepresentationStatements

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace IsSeparatedOfFiniteType relative)
open Purity (Data Belongs)

def character {G K : Type} [Field K] (A : OperatorSpace G K) (g : G) : K := LinearMap.trace K A.V (A.act g)

def IsCharacter {G K : Type} [Group G] [Field K] (χ : G → K) : Prop := ∃ (n : ℕ) (ρ : G →* GL (Fin n) K), ∀ g, χ g = (ρ g).val.trace

structure Piece (K : Type) [Field K] where
  Y : Scheme.{0}
  g : Y ⟶ Spec (.of K)
  e : ℕ
  b : ℕ
  m : ℕ
  variety : IsVariety e g

def Piece.Fits {K : Type} [Field K] (t : Piece K) (proper : Prop) (d i : ℕ) : Prop :=
  t.b + t.m ≤ i ∧ t.e + t.m ≤ d ∧ i + t.e ≤ d + t.b + t.m ∧ t.b ≤ 2 * t.e ∧ (proper → t.m = 0)

def IsBounded {K G : Type} [Field K] [Group G] {E : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Type} [∀ (ℓ : ℕ) [Fact ℓ.Prime], Field (E ℓ)] (proper smooth : Prop) (d : ℕ)
    (χ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℕ → G → E ℓ) (ψ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Piece K → G → E ℓ) : Prop :=
  ∃ (L L' : ℕ → List (Piece K)) (C : List (Piece K × ℤ)), (∀ i, ∀ t ∈ L i, t.Fits proper d i) ∧ (∀ i, ∀ t ∈ L' i, smooth → i ≤ t.b + 2 * t.m) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ i, IsCharacter (fun g => ((L i).map (ψ ℓ · g)).sum - χ ℓ i g) ∧ IsCharacter fun g => ((L' i).map (ψ ℓ · g)).sum - χ ℓ i g) ∧
    ∀ g, ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * χ ℓ i g = (C.map fun t => (t.2 : E ℓ) * ψ ℓ t.1 g).sum

def St_Bound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (U : X.Opens) (d : ℕ), IsSeparatedOfFiniteType f → topologicalKrullDim U ≤ d →
  IsBounded (E := fun ℓ _ => ℚ_[ℓ]) (IsProper f) (Smooth f ∧ U = ⊤) d (fun ℓ _ i => character (relative f U ℓ i))
    fun ℓ _ (t : Piece k) => character (Mixed.negTateTwist (Mixed.cohomology t.g ℓ t.b) t.m)

def St_Move : Prop := ∀ (F : Type) [Field F] (k : CharactersWithLocalConditions.Fld) (σ : k ≃+* F) (θ), Field.IsChart σ θ → ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens)
  (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), ∃ e : (cohomology f U ℓ i).V ≃ₗ[ℚ_[ℓ]] (relative (Field.toModel f σ) U ℓ i).V,
    ∀ g x, e ((cohomology f U ℓ i).act (θ g) x) = (relative (Field.toModel f σ) U ℓ i).act g (e x)

def St_BoundOver : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ψ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Piece F → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ,
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : Piece F) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Complete.IsTwistedCohomology t.g t.b t.m ρ →
    ∀ g, ψ ℓ t g = (ρ g).val.trace) ∧
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → (∃ d : ℕ, topologicalKrullDim U ≤ d) ∧ ∀ d : ℕ, topologicalKrullDim U ≤ d →
    IsBounded (E := fun ℓ _ => PadicAlgCl ℓ) (IsProper f) (Smooth f ∧ U = ⊤) d (fun ℓ _ i g => algebraMap ℚ_[ℓ] _ (character (cohomology f U ℓ i) g)) ψ

def AreDistinct {G E : Type} [Group G] [Field E] {c : ℕ} {n : Fin c → ℕ} (τ : ∀ a, G →* GL (Fin (n a)) E) : Prop := ∀ a, IsIrreducible (τ a) ∧ ∀ b, IsSubquotient (τ a) (τ b) → a = b

structure Characters (G E : Type) [Group G] [Field E] : Prop where
  decompose (T : Type) [Finite T] (r : T → ℕ) (ρ : ∀ t, G →* GL (Fin (r t)) E) : ∃ (c : ℕ) (n : Fin c → ℕ) (τ : ∀ a, G →* GL (Fin (n a)) E) (ν : T → Fin c → ℕ),
    AreDistinct τ ∧ (∀ a, ∃ t, ν t a ≠ 0) ∧ ∀ t g, (ρ t g).val.charpoly = ∏ a, (τ a g).val.charpoly ^ ν t a
  independent {c : ℕ} {n : Fin c → ℕ} (τ : ∀ a, G →* GL (Fin (n a)) E) (z : Fin c → ℤ) : AreDistinct τ → (∀ g, ∑ a, (z a : E) * (τ a g).val.trace = 0) → z = 0
  trace {c r : ℕ} {n : Fin c → ℕ} (τ : ∀ a, G →* GL (Fin (n a)) E) (ν : Fin c → ℕ) (ρ : G →* GL (Fin r) E) :
    (∀ g, (ρ g).val.charpoly = ∏ a, (τ a g).val.charpoly ^ ν a) ↔ ∀ g, (ρ g).val.trace = ∑ a, (ν a : E) * (τ a g).val.trace
  le {c r : ℕ} {n : Fin c → ℕ} (τ : ∀ a, G →* GL (Fin (n a)) E) (ν : Fin c → ℕ) (ρ : G →* GL (Fin r) E) : AreDistinct τ →
    (IsCharacter fun g => ∑ a, (ν a : E) * (τ a g).val.trace - (ρ g).val.trace) → ∃ μ ≤ ν, ∀ g, (ρ g).val.trace = ∑ a, (μ a : E) * (τ a g).val.trace
  occurs {n r : ℕ} (τ : G →* GL (Fin n) E) (ρ : G →* GL (Fin r) E) : IsIrreducible τ → (IsSubquotient τ ρ ↔ IsCharacter fun g => (ρ g).val.trace - (τ g).val.trace)
  same {n r : ℕ} (τ : G →* GL (Fin n) E) (ρ : G →* GL (Fin r) E) : IsIrreducible τ → IsIrreducible ρ → (IsSubquotient τ ρ ↔ ∀ g, (τ g).val.charpoly = (ρ g).val.charpoly)

def St_Characters : Prop := ∀ (G E : Type) [Group G] [Field E] [IsAlgClosed E] [CharZero E], Characters G E

def St_Hodge : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (t : Piece F) (ℓ r n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) (ψ D m),
  Complete.IsTwistedCohomology t.g t.b t.m ρ → IsSubquotient τ ρ → IsIrreducible τ → Field.IsGaloisSide rec (t.b + 2 * t.m) ψ D m ι τ →
  ∀ s, ∀ p ∈ D.hodge s, t.m + max 0 (t.b - t.e : ℤ) ≤ p ∧ p ≤ t.m + min (t.b : ℤ) t.e

def St_Parts : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (L : List (Piece F)),
  ∃ (c : ℕ) (n : Fin c → ℕ) (Z : ∀ a, Data F (n a)) (ν : Piece F → Fin c → ℕ), (∀ a, IsMotivicCuspForm ε rec (Z a)) ∧
    (∀ t ∈ L, ∀ a, ν t a ≠ 0 → (Z a).w = t.b + 2 * t.m ∧ ∀ s, ∀ p ∈ (Z a).D.hodge s, t.m + max 0 (t.b - t.e : ℤ) ≤ p ∧ p ≤ t.m + min (t.b : ℤ) t.e) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ), ∃ τ : ∀ a, Gal(AlgebraicClosure F/F) →* GL (Fin (n a)) (PadicAlgCl ℓ), AreDistinct τ ∧ (∀ a, Belongs rec ι (τ a) (Z a)) ∧
      ∀ t ∈ L, ∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Complete.IsTwistedCohomology t.g t.b t.m ρ ∧
        ∀ g, (ρ g).val.trace = ∑ a, (ν t a : PadicAlgCl ℓ) * (τ a g).val.trace

end MainClauses.ArithmeticGeometry.FiniteType
