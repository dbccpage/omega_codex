import Gln.Results.AllFields.Lifts.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

def All (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], P ε rec F
def ForAllLGroups (P : LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)], (Fin s → ℕ) → Prop) : Prop :=
  All fun _ rec F _ _ => ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), P rec F E n

def St_lift : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun k _ F _ _ σ => ∀ n (ψ : Fam F n) (A : Isob k), Has σ ψ A →
  ∀ m (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) χ, FunctorialOperations.IsAlgebraic r → (IsLift r ψ χ ↔ ∃ Y, Has σ χ Y ∧ FunctorialOperations.IsLift r A Y)
def St_normal : Prop := LGroupGaloisRepresentations.ForFamilies fun k _ _ E _ _ => ∀ n m (r : FunctorialOperations.ComplexLGroup k E n →* GL (Fin m) ℂ) x (G : Type) [Group G] (l : G →* FunctorialOperations.ComplexLGroup k E n), FunctorialOperations.IsHolomorphic r →
  (∀ g, ∃ (u : LocalLanglandsTheory.LGroup k E n) (y : ℝ), l g = FunctorialOperations.compact u * FunctorialOperations.central x y) → IsSemisimple (r.comp l)
def St_chart : Prop := ForAllLGroups fun _ F _ _ _ E _ _ _ n => Nonempty (Chart F E n) ∧ Nonempty (∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) ∧
  ∀ (C : Chart F E n), (∀ i, C.k.relfinrank (C.K i) = Module.finrank F (E i)) ∧ (∀ x z, C.Φ (FunctorialOperations.central x z) = central x z) ∧ ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ),
    (IsHolomorphic r ↔ FunctorialOperations.IsHolomorphic (r.comp C.Φ.toMonoidHom)) ∧ (IsAlgebraicLRepresentation r ↔ LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom)) ∧
    ∀ i, (IsInducedStandard r i ↔ LGroupGaloisRepresentations.IsInducedStandard (r.comp C.Φ.toMonoidHom) i) ∧ ∀ e, e = 1 ∨ Module.finrank F (E i) = 2 → (IsAsai r i e ↔ LGroupGaloisRepresentations.IsAsai (r.comp C.Φ.toMonoidHom) i e)
def St_chartOn : Prop := ForAllLGroups fun _ F _ _ s E _ _ _ n => ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (K : Fin s → Fld) [∀ i, NumberField (K i)] (le : ∀ i, k ≤ K i) (τ : ∀ i, K i ≃+* E i)
  (comm : ∀ i (a : k), τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a)), ∃ J lies Φ right left, Nonempty {C : Chart F E n // C = ⟨k, σ, J, lies, K, le, τ, comm, Φ, right, left⟩}
def OnChart (P : ∀ {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
    (C : Chart F E n) (_ : ∀ i, Fam (E i) (n i)) {A : ∀ i, Isob (C.K i)}, BlockLifts.Splitting C.k A n → Prop) : Prop :=
  ForAllLGroups fun _ F _ _ _ E _ _ _ n => ∀ (C : Chart F E n) ψ A (S : BlockLifts.Splitting C.k A n), (∀ i, Has (C.τ i) (ψ i) (A i)) → P C ψ S
def St_fin : Prop := OnChart fun {F} _ _ _ {E} _ _ _ {n} C ψ _ S => ∀ v : Pl F,
  ((∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → (∃ l N, IsFin ψ v ι l N) ∧ ∀ l N l' N', IsFin ψ v ι l N → IsFin ψ v ι l' N' →
    ∃ a : LGroup ℂ F E n, a.right = 1 ∧ (∀ w, l' w = a * l w * a⁻¹) ∧ ∀ i t, N' i t * (a.left i t).val = (a.left i t).val * N i t) ∧
  ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ Y, LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom) → Has C.σ χ Y → AutomorphicTensorProduct.rank Y = m →
    FunctorialOperations.IsComplexLift S.f S.x ((r.comp C.Φ.toMonoidHom).comp S.β) Y → IsLiftAt r ψ χ v
def St_inf : Prop := OnChart fun {F} _ _ _ {E} _ _ _ {n} C ψ _ S =>
  ((∀ τ : F →+* ℂ, ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ) ∧
    ∀ θ : AlgebraicClosure F →+* ℂ, (∃ l, IsInf ψ θ l) ∧ ∀ l l', IsInf ψ θ l → IsInf ψ θ l' → IsConjugate l l') ∧
  ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ) χ Y, LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom) → Has C.σ χ Y → AutomorphicTensorProduct.rank Y = m →
    FunctorialOperations.IsComplexLift S.f S.x ((r.comp C.Φ.toMonoidHom).comp S.β) Y → ∀ θ, IsLiftAlong r ψ χ θ
def St_attached : Prop := ForAllLGroups fun rec F _ _ _ E _ _ _ n => ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) ρ (ψ : ∀ i, Fam (E i) (n i)),
  IsAttached ψ rec j ι ρ → ∃ (C : Chart F E n) (j' : _) (ρ' : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n) (A : _), (∀ i, Has (C.τ i) (ψ i) (A i)) ∧ LGroupGaloisRepresentations.IsAttached j' ι ρ' A ∧
    ∀ (g : CharactersWithLocalConditions.Gal C.k) γ, (∀ z, γ (C.J z) = C.J (g.1 z)) → toComplex ι.toRingHom (ρ.1 γ) = C.Φ (LGroupGaloisRepresentations.toComplex ι.toRingHom (ρ'.1 g))
def St_satake : Prop := ForAllLGroups fun rec F _ _ _ E _ _ _ n => ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) ρ (ψ : ∀ i, Fam (E i) (n i)),
  IsAttached ψ rec j ι ρ → ∀ᶠ v : Pl F in cofinite, ∀ c l N, IsOver v c → IsFin ψ v c l N →
    N = 0 ∧ (∀ w, LocalCorrespondence.LF.deg w = 0 → (ρ.1 (l w).right).left = 1) ∧ IsConjugate l fun w => toComplex ι.toRingHom (ρ.1 (l w).right)

def A_models : Prop := All Models
def A_operations : Prop := All Operations
def A_lifts : Prop := All fun _ rec F _ _ => Lifts rec F
def A_squares : Prop := All Squares
def A_asai : Prop := All TensorInductionAsaiLifts
def A_galois : Prop := All fun _ rec F _ _ => Galois rec F
def A_representations : Prop := ForAllLGroups fun _ F _ _ _ E _ _ _ n => Representations F E n
def LiftsReduction : Prop := ForAllLGroups fun rec F _ _ _ E _ _ _ n => HolomorphicFunctoriality rec F E n
def A_charts : Prop := ForAllLGroups fun _ F _ _ _ E _ _ _ n => Charts F E n
def BuzzardGeeStatement : Prop := ForAllLGroups fun rec F _ _ _ E _ _ _ n => ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ), BuzzardGee rec n j ι

theorem glue (a : A_models) (b : A_operations) (c : A_lifts) (d : A_squares) (e : A_asai) (f : A_galois) (g : A_representations) (h : LiftsReduction) (i : A_charts) (j : BuzzardGeeStatement) (k : St_chart) : Result :=
  fun x ε r L F _ _ => ⟨b x ε r L F, c x ε r L F, d x ε r L F, e x ε r L F, f x ε r L F, a x ε r L F,
    fun s E _ _ _ n => ⟨g x ε r L F s E n, h x ε r L F s E n, i x ε r L F s E n, (k x ε r L F s E n).2.1, j x ε r L F s E n⟩⟩

end SectionsAndComplements.Close.FunctorialLifts
