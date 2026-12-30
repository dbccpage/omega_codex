import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.BlockLifts.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open FunctorialOperations (IsAlgebraic HasDegree IsAdjoint)
open LGroupGaloisRepresentations (IsSquare HasSign)
open MainClauses.ArithmeticGeometry.Field (HasWeights IsPure)
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam Rep)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ InfiniteLFactorInv epsAt HasFrobeniusEigenvalues)
open AutomorphicTensorProduct (Isob)

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

structure Operations : Prop where
  sum (ι : Type) [Fintype ι] (d : ι → ℕ) (φ : ∀ i, Fam F (d i)) (u) : (∀ i, Isobaric rec (φ i) u) → One (m := ∑ i, d i) (IsSum φ) ∧ ∀ n (ψ : Fam F n), IsSum φ ψ → Isobaric rec ψ u ∧
    (∀ X v s, InverseLocalLFactor₂ X ψ v s = ∏ i, InverseLocalLFactor₂ X (φ i) v s ∧ (X.c = 1 → epsAt ε X ψ v s = ∏ i, epsAt ε X (φ i) v s)) ∧
    (u = {0} → ∀ T : ι → Multiset ℝ, (∀ i, HasPoles ε (φ i) (T i)) → HasPoles ε ψ (∑ i, T i))
  twist (n) (ψ : Fam F n) (u) (x : ℝ) : Isobaric rec ψ u → One (IsTwist x ψ) ∧ ∀ χ, IsTwist x ψ χ → IsTwist (-x) χ ψ ∧ Isobaric rec χ ((· + x) '' u) ∧ ∀ X v s, InverseLocalLFactor₂ X χ v s = InverseLocalLFactor₂ X ψ v (s + x)
  riemann (n) (ψ : Fam F n) : Isobaric rec ψ {0} → ∃! T, HasPoles ε ψ T
  dual (n) (ψ : Fam F n) (u) : Isobaric rec ψ u → One (CompletedLFunctionResults.IsDualParameterFamily ψ) ∧ ∀ χ, CompletedLFunctionResults.IsDualParameterFamily ψ χ → Isobaric rec χ (Neg.neg '' u)
  product (n n') (ψ : Fam F n) (ψ' : Fam F n') : Isobaric rec ψ .univ → Isobaric rec ψ' .univ → One (ψ.IsTensorFamily ψ') ∧ ∀ χ,
    (ψ.IsTensorFamily ψ' χ ↔ Isobaric rec χ .univ ∧ ∃ b b', HasFrobeniusEigenvalues ψ b ∧ HasFrobeniusEigenvalues ψ' b' ∧ HasFrobeniusEigenvalues χ (TransferCuspidality.tensorSatake b b')) ∧
    ∀ x x' : ℝ, ψ.IsTensorFamily ψ' χ → Isobaric rec ψ {x} → Isobaric rec ψ' {x'} → Isobaric rec χ {x + x'}

def Lifts : Prop := ∀ (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (ψ : Fam F n), IsAlgebraic r → Isobaric rec ψ .univ → One (IsLift r ψ) ∧ IsLift (.id _) ψ ψ ∧ ∀ χ,
  (IsLift r ψ χ ↔ Isobaric rec χ .univ ∧ IsWeakLift r ψ χ) ∧ (IsLift r ψ χ → (Isobaric rec ψ {0} → Isobaric rec χ {0}) ∧
    (∀ (x : ℝ) (d : ℤ), HasDegree r d → (Isobaric rec ψ {x} → Isobaric rec χ {d * x}) ∧ ∀ ψ' χ', IsTwist x ψ ψ' → (IsLift r ψ' χ' ↔ IsTwist (d * x) χ χ')) ∧
    (∀ χ', (IsLift (dual r) ψ χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ') ∧ ∀ ψ', CompletedLFunctionResults.IsDualParameterFamily ψ ψ' → (IsLift r ψ' χ' ↔ CompletedLFunctionResults.IsDualParameterFamily χ χ')) ∧
    (∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) Z, IsAlgebraic r' → (IsLift (r'.comp r) ψ Z ↔ IsLift r' χ Z)) ∧
    (∀ m' (r' : GL (Fin n) ℂ →* GL (Fin m') ℂ) χ' t Z, IsAlgebraic r' → IsLift r' ψ χ' → IsTensor r r' t → (IsLift t ψ Z ↔ χ.IsTensorFamily χ' Z)) ∧
    (∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (t : ∀ i, GL (Fin n) ℂ →* GL (Fin (d i)) ℂ) φ, (∀ i, IsAlgebraic (t i) ∧ IsLift (t i) ψ (φ i)) →
      (∀ g, (r g).val.charpoly = ∏ i, (t i g).val.charpoly) → IsSum φ χ) ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (ψ' : Fam K n) Z, ψ.Res ψ' → (IsLift r ψ' Z ↔ χ.Res Z))

def Squares : Prop := ∀ (n : ℕ) (ψ : Fam F n), Isobaric rec ψ .univ →
  (∀ (m : Bool → ℕ) (r : GL (Fin n) ℂ →* GL (Fin (m true)) ℂ) (Y : ∀ b, Fam F (m b)), 0 < n → IsAdjoint r → IsLift r ψ (Y true) →
    (∀ ψ' Z, m false = 1 → IsLift 1 ψ (Y false) → CompletedLFunctionResults.IsDualParameterFamily ψ ψ' → (ψ.IsTensorFamily ψ' Z ↔ IsSum Y Z)) ∧ ∀ T, Isobaric rec ψ {0} → HasPoles ε (Y true) T → (ψ.Cuspidal rec ↔ 0 ∉ T)) ∧
  ∀ (m : ℤˣ → ℕ) (r : ∀ e, GL (Fin n) ℂ →* GL (Fin (m e)) ℂ) (Y : ∀ e, Fam F (m e)), (∀ e, IsSquare e (r e) ∧ IsLift (r e) ψ (Y e)) → (∀ Z, ψ.IsTensorFamily ψ Z ↔ IsSum Y Z) ∧
    ∀ π : Rep F n, π.Cuspidal → π.Rec rec ψ →
      (∀ T : ℤˣ → Multiset ℝ, π.Unitary → (∀ e, HasPoles ε (Y e) (T e)) → (∀ τ, (T 1).count τ + (T (-1)).count τ = if CompletedLFunctionResults.Contra π π τ then 1 else 0) ∧ (0 ∈ T (-1) → Even n) ∧
        ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) (A : Isob k) (D : LocalLanglandsTheory.Datum) (φ : D.Z → LocalLanglandsTheory.Mat n) e, Has σ ψ A → D.IsLanglands → D.IsRep (LocalLanglandsTheory.inc k) φ → LocalLanglandsTheory.Compatible A D φ →
          (0 ∈ T e ↔ HasSign D k φ 1 e)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] ι (ρ : AdicRepresentation F ℓ n) (a : ℤ) e, Corresponds rec ι ρ ψ → ((∃ Y₀ T, Isobaric rec Y₀ {0} ∧ IsTwist (-a) Y₀ (Y e) ∧ HasPoles ε Y₀ T ∧ 0 ∈ T) ↔
        ∃ J, IsUnit J ∧ Jᵀ = (e : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = tateCharacter F ℓ a g • J)

variable {F} in
structure Commutes {ℓ n : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : AdicRepresentation F ℓ n) (ψ : Fam F n) : Prop where
  weights (e) : ∃! h, HasWeights ρ e h
  pure (w : ℤ) : IsPure ι ρ w ↔ Isobaric rec ψ {-(w : ℝ) / 2}
  tensor (n') (ρ' : AdicRepresentation F ℓ n') (ψ') : Corresponds rec ι ρ' ψ' → (∃ τ, IsTensor ρ ρ' τ) ∧ ∀ τ, IsTensor ρ ρ' τ → (∀ χ, Corresponds rec ι τ χ ↔ ψ.IsTensorFamily ψ' χ) ∧
    ∀ e h h', HasWeights ρ e h → HasWeights ρ' e h' → HasWeights τ e (h.bind fun a => h'.map (a + ·))
  contragredient : (∀ χ, Corresponds rec ι (dual ρ) χ ↔ CompletedLFunctionResults.IsDualParameterFamily ψ χ) ∧ ∀ e h, HasWeights ρ e h → HasWeights (dual ρ) e (h.map Neg.neg)
  twist (j : ℤ) : (∃ τ, Field.IsTwist ρ j τ) ∧ ∀ τ, Field.IsTwist ρ j τ → (∀ χ, Corresponds rec ι τ χ ↔ IsTwist (-j) ψ χ) ∧ ∀ e h, HasWeights ρ e h → HasWeights τ e (h.map (· + j))
  restriction (K : Type) [Field K] [NumberField K] [Algebra F K] : (∃ res : Γ K →* Γ F, IsRestriction res) ∧ ∀ res : Γ K →* Γ F, IsRestriction res →
    (∀ χ, Corresponds rec ι (ρ.comp res) χ ↔ ψ.Res χ) ∧
    ∀ e e' h, (∀ a : F, e' (algebraMap F _ a) = e (algebraMap F _ a)) → HasWeights ρ e h → HasWeights (ρ.comp res) e' h
  induction (L : Type) [Field L] [NumberField L] [Algebra L F] (res : Γ F →* Γ L) : IsRestriction res → (∃ τ : AdicRepresentation L ℓ (n * Module.finrank L F), IsInduced res ρ τ) ∧
    ∀ m (τ : AdicRepresentation L ℓ m), IsInduced res ρ τ → m = n * Module.finrank L F ∧ (∀ χ, Corresponds rec ι τ χ ↔ ψ.Ind χ) ∧
      ∀ e (e' : Emb L F → AlgebraicClosure F →+* PadicAlgCl ℓ) (h : Emb L F → Multiset ℤ), (∀ t, (∀ a : F, e' t (algebraMap F _ a) = e (t a)) ∧ HasWeights ρ (e' t) (h t)) → HasWeights τ e (∑ᶠ t, h t)
  composite (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) : IsAlgebraic r → ∃ τ : AdicRepresentation F ℓ m, (∀ g, GeneralLinearGroup.map ι.toRingHom (τ g) = r (GeneralLinearGroup.map ι.toRingHom (ρ g))) ∧
    (∀ χ, Corresponds rec ι τ χ ↔ IsLift r ψ χ) ∧ (∀ w d : ℤ, HasDegree r d → IsPure ι ρ w → IsPure ι τ (d * w)) ∧
    ∀ e (a : Fin n → ℤ) h, HasWeights ρ e (Finset.univ.val.map a) → HasWeights τ e h →
      ∀ (z : ℂˣ) g, g.val = diagonal (fun b => (z : ℂ) ^ a b) → (r g).val.trace = (h.map fun b => (z : ℂ) ^ b).sum

def Galois : Prop := ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ), AdicReciprocity rec F n ι ∧ ∀ (ρ : AdicRepresentation F ℓ n) ψ, Corresponds rec ι ρ ψ → Commutes rec ι ρ ψ

variable {F} in
structure Along {k : Fld} [NumberField k] (σ : k ≃+* F) {n : ℕ} (ψ : Fam F n) (A : Isob k) : Prop where
  sum (ι : Type) [Fintype ι] (d : ι → ℕ) (φ : ∀ i, Fam F (d i)) (B : ι → Isob k) : (∀ i, Has σ (φ i) (B i)) → (IsSum φ ψ ↔ A = ∑ i, B i) ∧ ∀ m (χ : Fam F m), IsSum φ χ → Has σ χ (∑ i, B i)
  twist (x : ℝ) (χ) : IsTwist x ψ χ ↔ Has σ χ (A.map (normTwist x))
  moved (θ : k ≃+* k) (χ) : IsMoved (σ.symm.trans (θ.symm.trans σ)) ψ χ ↔ Has σ χ (BaseChangeAndInduction.cjI θ A)
  frobenius (b) : HasFrobeniusEigenvalues ψ b ↔ ∀ᶠ v in cofinite, b v = AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v)
  poles (T) : AutomorphicTensorProduct.Unit A → (HasPoles ε ψ T ↔ T = MainClauses.ArithmeticGeometry.poles A)
  lift (m) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (χ) : IsAlgebraic r → (IsLift r ψ χ ↔ ∃ Y, Has σ χ Y ∧ FunctorialOperations.IsLift r A Y)
  galois (ℓ) [Fact ℓ.Prime] (ι) (ρ : AdicRepresentation F ℓ n) (θ i) : IsTransport σ θ → (Corresponds rec ι ρ ψ ↔ FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A)

def Models : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) n (ψ : Fam F n) A, Has σ ψ A → Along ε rec σ ψ A

section
variable {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)

structure Representations : Prop where
  algebraic (m) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) : (IsAlgebraicLRepresentation r ↔ IsHolomorphic r) ∧ (IsHolomorphic r → (∃ T : GL (Fin m) ℂ, ∀ a ∈ compact F E n, (T⁻¹ * r a * T).val ∈ unitaryGroup (Fin m) ℂ) ∧
    (IsIrreducible r → ∀ x, ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1))
  trick (m) (r₀ : compact F E n →* unitaryGroup (Fin m) ℂ) : (Continuous fun a : {a : Dual ℂ F E n × Γ F // ⟨a.1, a.2⟩ ∈ compact F E n} => r₀ ⟨_, a.2⟩) →
    ∃! r : LGroup ℂ F E n →* GL (Fin m) ℂ, IsHolomorphic r ∧ ∀ a : compact F E n, (r a).val = r₀ a
  induced (i) : (∃ r : LGroup ℂ F E n →* GL (Fin (n i * Module.finrank F (E i))) ℂ, IsInducedStandard r i) ∧
    ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsInducedStandard r i → m = n i * Module.finrank F (E i) ∧ IsAlgebraicLRepresentation r
  asai (i e) : e = 1 ∨ Module.finrank F (E i) = 2 → (∃ r : LGroup ℂ F E n →* GL (Fin (n i ^ Module.finrank F (E i))) ℂ, IsAsai r i e) ∧
    ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsAsai r i e → m = n i ^ Module.finrank F (E i) ∧ IsAlgebraicLRepresentation r ∧ ∀ x z, (r (central x z)).val = exp (z * (Module.finrank F (E i) * x i : ℝ)) • 1

variable {E n} in
structure Parameters (ψ : ∀ i, Fam (E i) (n i)) : Prop where
  fin (v : Pl F) : (∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → (∃ l N, IsFin ψ v ι l N) ∧ ∀ l N l' N', IsFin ψ v ι l N → IsFin ψ v ι l' N' →
    ∃ a : LGroup ℂ F E n, a.right = 1 ∧ (∀ w, l' w = a * l w * a⁻¹) ∧ ∀ i t, N' i t * (a.left i t).val = (a.left i t).val * N i t
  inf : (∀ τ : F →+* ℂ, ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ) ∧
    ∀ θ : AlgebraicClosure F →+* ℂ, (∃ l, IsInf ψ θ l) ∧ ∀ l l', IsInf ψ θ l → IsInf ψ θ l' → IsConjugate l l'

def HolomorphicFunctoriality : Prop := ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Parameters F ψ ∧ ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → One (IsFunctorialLift r ψ) ∧ ∀ χ,
  (IsFunctorialLift r ψ χ ↔ Isobaric rec χ .univ ∧ ∀ᶠ v in cofinite, IsLiftAt r ψ χ v) ∧ (∀ i, IsInducedStandard r i → (IsFunctorialLift r ψ χ ↔ (ψ i).Ind χ)) ∧
  (IsFunctorialLift r ψ χ → (∀ (x : Fin s → ℝ) (y : ℝ), (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, (r (central x z)).val = exp (z * y) • 1) → Isobaric rec χ {y}) ∧
    ∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) Z, IsAlgebraic r' → IsHolomorphic (r'.comp r) ∧ (IsFunctorialLift (r'.comp r) ψ Z ↔ IsLift r' χ Z))

variable {F E} in
structure BuzzardGee {ℓ : ℕ} [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop where
  shapiro : (∀ τ, ∃ ρ : Admissible (PadicAlgCl ℓ) F E n, HasEntries j ρ τ) ∧ ∀ ρ : Admissible (PadicAlgCl ℓ) F E n, (∃! τ, HasEntries j ρ τ) ∧ ∀ τ, HasEntries j ρ τ →
    ((Continuous fun g => (ρ.1 g).left) ↔ ∀ i, Continuous (τ i)) ∧ (IsGeometricLValued ι ρ ↔ ∀ i, Geometric (τ i) ∧ IsSemisimple (τ i)) ∧
    ∀ ρ' τ', HasEntries j ρ' τ' → (IsConjugate ρ.1 ρ'.1 ↔ ∀ i, ∃ T, ∀ g, τ' i g = T * τ i g * T⁻¹)
  galois (ψ : ∀ i, Fam (E i) (n i)) : (∀ i, Isobaric rec (ψ i) .univ ∧ Algebraic (ψ i)) ↔ ∃ ρ, IsAttached ψ rec j ι ρ
  automorphic (ρ : Admissible (PadicAlgCl ℓ) F E n) : IsGeometricLValued ι ρ ↔ ∃ ψ, IsAttached ψ rec j ι ρ
  unique (ρ) (ψ : ∀ i, Fam (E i) (n i)) : IsAttached ψ rec j ι ρ → (∀ ρ', IsAttached ψ rec j ι ρ' ↔ IsConjugate ρ.1 ρ'.1) ∧ ∀ ψ', IsAttached ψ' rec j ι ρ ↔ (∀ i, Isobaric rec (ψ' i) .univ) ∧ ∀ i, (ψ i).Iso (ψ' i)
  satake (ρ) (ψ : ∀ i, Fam (E i) (n i)) : IsAttached ψ rec j ι ρ → ∀ᶠ v : Pl F in cofinite, ∀ c l N, IsOver v c → IsFin ψ v c l N →
    N = 0 ∧ (∀ w, LocalCorrespondence.LF.deg w = 0 → (ρ.1 (l w).right).left = 1) ∧ IsConjugate l fun w => toComplex ι.toRingHom (ρ.1 (l w).right)
  functorial (ρ) (ψ : ∀ i, Fam (E i) (n i)) (m) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (χ) : IsAttached ψ rec j ι ρ → IsAlgebraicLRepresentation r → (Corresponds rec ι (composite r ι ρ) χ ↔ IsFunctorialLift r ψ χ)

def Charts : Prop := Nonempty (Chart F E n) ∧ ∀ (C : Chart F E n) m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), (IsHolomorphic r ↔ FunctorialOperations.IsHolomorphic (r.comp C.Φ.toMonoidHom)) ∧
  ∀ ψ A (S : BlockLifts.Splitting C.k A n) χ, IsHolomorphic r → (∀ i, Has (C.τ i) (ψ i) (A i)) →
    (IsFunctorialLift r ψ χ ↔ ∃ Y, Has C.σ χ Y ∧ FunctorialOperations.IsComplexLift S.f S.x ((r.comp C.Φ.toMonoidHom).comp S.β) Y)

def LGroupTheorems : Prop := Representations F E n ∧ HolomorphicFunctoriality rec F E n ∧ Charts F E n ∧ Nonempty (∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ), BuzzardGee rec n j ι
end

def TensorInductionAsaiLifts : Prop := ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (n : ℕ) (ψ : Fam K n), Isobaric rec ψ .univ →
  (∀ e, e = 1 ∨ Module.finrank F K = 2 → ∀ m, (m = n ^ Module.finrank F K → One (F := F) (m := m) (IsAsaiLift e ψ)) ∧ ∀ χ : Fam F m, IsAsaiLift e ψ χ →
    m = n ^ Module.finrank F K ∧ Isobaric rec χ .univ ∧ ∀ x : ℝ, Isobaric rec ψ {x} → Isobaric rec χ {Module.finrank F K * x}) ∧
  (∀ θ : K ≃+* K, One (IsMoved θ ψ) ∧ ∀ ψ' u, IsMoved θ ψ ψ' → (Isobaric rec ψ u → Isobaric rec ψ' u) ∧ (ψ.Cuspidal rec → ψ'.Cuspidal rec)) ∧
  ∀ (θ : K ≃ₐ[F] K) ψ' Z (Y : ℤˣ → Fam F (n * n)), Module.finrank F K = 2 → θ ≠ 1 → Isobaric rec ψ {0} → IsMoved θ.toRingEquiv ψ ψ' → ψ.IsTensorFamily ψ' Z → (∀ e, IsAsaiLift e ψ (Y e)) →
    (∀ e, (Y e).Res Z) ∧ (∀ W : Fam F (n * n * Module.finrank F K), Z.Ind W ↔ IsSum Y W) ∧
    (∀ (X : Aux F) (X' : Aux K), (∀ v z, ∏ᶠ (w : Pl K) (_ : w.under (𝓞 F) = v), InverseLocalLFactor₂ X' Z (.inl w) z = InverseLocalLFactor₂ X (Y 1) (.inl v) z * InverseLocalLFactor₂ X (Y (-1)) (.inl v) z) ∧
      InfiniteLFactorInv X' Z = InfiniteLFactorInv X (Y 1) * InfiniteLFactorInv X (Y (-1)) ∧ CompletedLFunctionResults.globalEpsilon ε X' Z = CompletedLFunctionResults.globalEpsilon ε X (Y 1) * CompletedLFunctionResults.globalEpsilon ε X (Y (-1))) ∧
    ∀ T : ℤˣ → Multiset ℝ, (∀ e, HasPoles ε (Y e) (T e)) → HasPoles ε Z (T 1 + T (-1)) ∧ ∀ π π' : Rep K n, π.Cuspidal → π.Rec rec ψ → π'.Cuspidal → π'.Rec rec ψ' →
      (∀ τ, (T 1).count τ + (T (-1)).count τ = if CompletedLFunctionResults.Contra π π' τ then 1 else 0) ∧
      ∀ (f k : Fld) [NumberField f] [NumberField k] (h : f ≤ k) (σ : f ≃+* F) (σ' : k ≃+* K) (B : Isob k) (D : LocalLanglandsTheory.Datum) (φ : D.Z → LocalLanglandsTheory.Mat n) y e, (∀ a, σ' (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (σ a)) →
        Has σ' ψ B → D.IsLanglands → D.IsRep (LocalLanglandsTheory.inc k) φ → LocalLanglandsTheory.Compatible B D φ → D.gal y ∈ CharactersWithLocalConditions.Gal f → D.gal y ∉ CharactersWithLocalConditions.Gal k → (0 ∈ T e ↔ HasSign D k φ y e)

def OverField : Prop := Operations ε rec F ∧ Lifts rec F ∧ Squares ε rec F ∧ TensorInductionAsaiLifts ε rec F ∧ Galois rec F ∧ Models ε rec F ∧
  ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ), LGroupTheorems rec F E n

def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField ε rec F

end SectionsAndComplements.Close.FunctorialLifts
