import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.BlockLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

section
variable {k : Fld} {s t : ℕ} {E : Fin s → Fld} (p : Fin t → Fin s)
def IsBlockEmbedding {n' : Fin t → ℕ} {n : Fin s → ℕ} (β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n) : Prop :=
  ∃ e : ∀ i, (Σ j : {j // p j = i}, Fin (n' j)) ≃ Fin (n i), ∀ a, (β a).right = a.right ∧
    ∀ i (u : Gal k), ((β a).left i u).val = reindex (e i) (e i) (blockDiagonal' fun j : {j // p j = i} => (a.left j u).val)
variable [∀ i, NumberField (E i)] (A : ∀ i, Isob (E i))
def IsSplitting (f : ∀ j, Isob (E (p j))) (x : Fin t → ℝ) : Prop := (∀ j, AutomorphicTensorProduct.Unit (f j)) ∧ A = ∑ j, Pi.single (p j) ((f j).map (normTwist (x j)))
variable (k) in
structure Splitting (n : Fin s → ℕ) : Type where
  t : ℕ
  p : Fin t → Fin s
  f : ∀ j, Isob (E (p j))
  x : Fin t → ℝ
  isSplitting : IsSplitting p A f x
  β : ComplexLGroup k (fun j => E (p j)) (fun j => AutomorphicTensorProduct.rank (f j)) →* ComplexLGroup k E n
  isBlockEmbedding : IsBlockEmbedding p β
variable {A} [NumberField k] {n : Fin s → ℕ} (S : Splitting k A n) (l : Lift.Parameters k S.f)
structure IsParameter : Prop where
  fin : ∀ v g i (u : Gal k), (u : GQ)⁻¹ * g.1 * u ∈ Gal (E i) →
    ((S.β (normTwistFinite S.x l v g)).left i u).val.trace = characterAt (A i) ((u : GQ)⁻¹ • (ptV k v).P) ((u : GQ)⁻¹ * g.1 * u) g.2
  real : ∀ w z i (u : Gal k), (u : GQ)⁻¹ * (l.J w).right * u ∈ Gal (E i) → ((S.β (normTwistReal S.x l w z)).left i u).val.trace = characterOnNontrivialCoset (A i) (along (l.e w.1) u (E i)) z
  complex : ∀ w z i (u : Gal k), ((S.β (normTwistComplex S.x l w z)).left i u).val.trace = characterOnComplexUnits (A i) (along (l.e w) u (E i)) z
end

def Embeddings : Prop := ForFamilies fun k _ s E _ _ => ∀ n, IsBlockEmbedding (fun i => i) (MonoidHom.id (ComplexLGroup k E n)) ∧ ∀ (t : ℕ) (p : Fin t → Fin s) (n' : Fin t → ℕ),
  ((∃ β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n, IsBlockEmbedding p β) ↔ ∀ i, ∑ j with p j = i, n' j = n i) ∧
  ∀ β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n, IsBlockEmbedding p β → Function.Injective β ∧
    ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r → IsAlgebraicLGroupRep (r.comp β)

def Splittings : Prop := ForFamilies fun k _ s E _ _ => (∀ (f : ∀ i, Isob (E i)) (x : Fin s → ℝ), (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsSplitting (fun i => i) (fun i => (f i).map (normTwist (x i))) f x) ∧
  ∀ A : ∀ i, Isob (E i), (∀ n, Nonempty (Splitting k A n) ↔ ∀ i, AutomorphicTensorProduct.rank (A i) = n i) ∧
    ∀ (t : ℕ) (p : Fin t → Fin s) f x, IsSplitting p A f x → ∀ i, ∑ j with p j = i, AutomorphicTensorProduct.rank (f j) = AutomorphicTensorProduct.rank (A i)

def Lifts : Prop := ForFamilies fun k _ _ E _ _ => ∀ (A : ∀ i, Isob (E i)) n,
  (∀ (S : Splitting k A n) l, IsParameter S l ∧ ∀ (S' : Splitting k A n) l' v, ∃ a : ComplexLGroup k E n, a.right = 1 ∧ ∀ g, S'.β (normTwistFinite S'.x l' v g) = a * S.β (normTwistFinite S.x l v g) * a⁻¹) ∧
  ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsHolomorphic r → (∀ i, AutomorphicTensorProduct.rank (A i) = n i) →
    ∃ Y, AutomorphicTensorProduct.rank Y = m ∧ ∀ (S : Splitting k A n) Y', IsComplexLift S.f S.x (r.comp S.β) Y' ↔ Y' = Y

def Attached : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ _ j σ => ∀ (A : ∀ i, Isob (E i)) n,
  (∀ ρ : Admissible (PadicAlgCl ℓ) k E n, IsAttached j σ ρ A → Nonempty (Splitting k A n) ∧ ∀ S : Splitting k A n,
    ∃ ρ' : Admissible (PadicAlgCl ℓ) k _ fun b => AutomorphicTensorProduct.rank (S.f b), IsAttached (fun b => j (S.p b)) σ ρ' fun b => (S.f b).map (normTwist (S.x b))) ∧
  ∀ (S : Splitting k A n) ρ', IsAttached (fun b => j (S.p b)) σ ρ' (fun b => (S.f b).map (normTwist (S.x b))) →
    ∃ ρ₀ : Admissible (PadicAlgCl ℓ) k E n, (∀ g, toComplex σ.toRingHom (ρ₀.1 g) = S.β (toComplex σ.toRingHom (ρ'.1 g))) ∧ ∀ ρ, IsAttached j σ ρ A ↔ IsConjugate ρ₀ ρ

def ForSplit (P : ∀ {k : Fld} [NumberField k] {s ℓ : ℕ} [Fact ℓ.Prime] {E : Fin s → Fld} [∀ i, NumberField (E i)] (_ : Qb ≃ₐ[k] AlgebraicClosure k) (_ : PadicAlgCl ℓ ≃+* ℂ)
    {A : ∀ i, Isob (E i)} {n : Fin s → ℕ}, Splitting k A n → Admissible (PadicAlgCl ℓ) k E n → Prop) : Prop :=
  ForAdic fun {k} _ _ _ _ _ _ c j σ => ∀ A n (S : Splitting k A n) ρ, IsAttached j σ ρ A → P c σ S ρ

def Satake : Prop := ForSplit fun {k} _ _ _ _ _ _ _ σ _ _ S ρ => ∀ᶠ v in cofinite, (∀ g : Gal k, (g : GQ) ∈ LocalInertiaGroup k (ptV k v).P → (ρ.1 g).left = 1) ∧
  ∀ l : Lift.Parameters k S.f, ∃ a : ComplexLGroup .., a.right = 1 ∧ ∀ g, toComplex σ.toRingHom (ρ.1 (l.fin v g).right) = a * S.β (normTwistFinite S.x l v g) * a⁻¹

def Functorial : Prop := ForSplit fun c σ _ _ S ρ => ∀ m (r : _ →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r →
  (∀ Y, Corresponds c σ (composite c σ ρ r) Y ↔ IsComplexLift S.f S.x (r.comp S.β) Y) ∧
  (IsIrreducible (r.comp S.β) → ∃ w : ℤ, ∀ z, (r (S.β (central S.x z))).val = exp (-(z * w / 2)) • 1) ∧
  ∀ (w : ℤ) Y, (∀ z, (r (S.β (central S.x z))).val = exp (-(z * w / 2)) • 1) → IsComplexLift S.f S.x (r.comp S.β) Y →
    IsExact σ ((composite c σ ρ r).comp c.autCongr.toMonoidHom) Y fun _ => w

def Result : Prop := Embeddings ∧ Splittings ∧ Lifts ∧ Attached ∧ Satake ∧ Functorial

end SectionsAndComplements.Close.BlockLifts
