import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup coordinates cyclotomic Represents)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)

section
variable {H Δ : Type} [Group H] [TopologicalSpace H] [Group Δ]
def IsComponents (p : H →* Δ) : Prop := Function.Surjective p ∧ ∀ x, p x = 1 ↔ x ∈ connectedComponent 1
def IsCharacter (f : H → ℂ) : Prop := ∃ (d : ℕ) (r : H →ₜ* U d), ∀ x, f x = (r x).val.trace

variable {n : ℕ} {K : Subgroup (GL (Fin n) ℂ)} {Γ : Subgroup (U n)} (p : K →* Δ) (q : Γ →* Δ) (e : ConjClasses K ≃ ConjClasses Γ)
def KeepsLaws : Prop := ∀ f : ConjClasses Γ → ℂ, ((Continuous fun x : K => f (e (.mk x))) ↔ Continuous fun y : Γ => f (.mk y)) ∧
  ((IsCharacter fun x : K => f (e (.mk x))) ↔ IsCharacter fun y : Γ => f (.mk y)) ∧
  ∀ [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    (Continuous fun y : Γ => f (.mk y)) → ∫ x, f (e (.mk x)) ∂ν = ∫ y, f (.mk y) ∂μ
def Carries (b : GL (Fin n) ℂ) (C : Subgroup Δ) : Prop :=
  (∀ x, p x ∈ C → ∃ y : Γ, y.val.val = (b * x * b⁻¹).val ∧ q y = p x ∧ e (.mk x) = .mk y) ∧ ∀ y, q y ∈ C → ∃ x : K, p x ∈ C ∧ y.val.val = (b * x * b⁻¹).val
def Aligned : Prop := ∃ b₀, Carries p q e b₀ ⊥ ∧ ∀ s, ∃ b, Carries p q e b (.zpowers s) ∧ ∀ x, p x = 1 → b * x * b⁻¹ = b₀ * x * b₀⁻¹
end

variable {D : Datum} {k : Fld} [NumberField k] {n ℓ : ℕ} [Fact ℓ.Prime] (ρ : Rep D k n) (L : IntermediateField k Qb)
  (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ))

def LiesOver (S : Set Gal(AlgebraicClosure k/k)) (x : GL (Fin n) ℂ) : Prop := ∀ f : MvPolynomial (Option (Fin n × Fin n)) ℂ,
  (∀ g ∈ S, f.eval (coordinates ((R g).val.map σ) (σ (cyclotomic ℓ g))) = 0) → f.eval (coordinates x.val 1) = 0

structure IsField (q : image ρ →* Gal(L/k)) : Prop where
  finite : FiniteDimensional k L
  galois : IsGalois k L
  components : IsComponents q
  gal (z) (a : L) : (q (toImage ρ z) a : Qb) = D.gal z a
  generated (y : image ρ) : q y = 1 ↔ y.val ∈ (Subgroup.closure {u : U n | ∃ x t, u.val = mat ρ (x⁻¹ * D.ι t * x)}).topologicalClosure

variable {ρ L} in
structure Agree (q : image ρ →* Gal(L/k)) (c : Qb ≃ₐ[k] AlgebraicClosure k) {K : Subgroup (GL (Fin n) ℂ)} (p : K →* Gal(L/k)) (e : ConjClasses K ≃ ConjClasses (image ρ)) : Prop where
  components : IsComponents p
  gal (x s) : p x = s ↔ LiesOver σ R {g | ∀ a : L, g (c a) = c (s a)} x
  laws : KeepsLaws e
  frobenius : ∀ᶠ v in cofinite, ∀ φ (x : K) z, FontaineMazurTheory.SatoTate.IsFrobenius v φ → Represents σ.toRingHom R φ x → IsFrobenius v z → e (.mk x) = .mk (toImage ρ z)

variable (D k) in
def OverField : Prop := Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ Sums D k ∧ Algebraic D k ∧ ∀ n : ℕ,
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsGeometric R →
    FontaineMazurTheory.SatoTate.Law σ.toRingHom R ∧ ∃ (A B : Isob k) (ρ : Rep D k n), IsLAlgebraic A ∧ MainClauses.ArithmeticGeometry.Matches σ R A ∧ IsUnitaryPart (satI A) B ∧ IsParameter B ρ) ∧
  ∀ ρ : Rep D k n, ∃ L q, IsField ρ L q ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K, IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ →
    IsMaximalCompact (algebraicGroup σ.toRingHom R) K → ∃ (p : K →* Gal(L/k)) (e : _), Agree σ R q c p e ∧ Aligned p q e

def Result : Prop := GlobalCorrespondence ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], OverField D k

end MainClauses.ArithmeticGeometry.Name
