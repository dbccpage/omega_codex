import Gln.Results.AllFields.SatoTate.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter
open GeneralLinearForms.Unique (CentralIsogenyKernel)

namespace SectionsAndComplements.Close.Gr
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open Transfer (Grp)
open Joint (family image toImage)
open Name (IsComponents IsCharacter IsRigid)
open Gb (IsFrobenius Untwisted)

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section
variable {Γ Γ' : Subgroup H} {Δ : Type} [Group Δ] (q : Γ →* Δ) (q' : Γ' →* Δ) (e : ConjClasses Γ ≃ ConjClasses Γ')
def KeepsLaws : Prop := ∀ f : ConjClasses Γ' → ℂ, ((Continuous fun x : Γ => f (e (.mk x))) ↔ Continuous fun y : Γ' => f (.mk y)) ∧
  ((IsCharacter fun x : Γ => f (e (.mk x))) ↔ IsCharacter fun y : Γ' => f (.mk y)) ∧
  ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [MeasurableSpace Γ'] [BorelSpace Γ'] (μ' : Measure Γ') [μ'.IsHaarMeasure] [IsProbabilityMeasure μ'],
    (Continuous fun y : Γ' => f (.mk y)) → ∫ x, f (e (.mk x)) ∂μ = ∫ y, f (.mk y) ∂μ'
def Carries (b : H) (C : Subgroup Δ) : Prop :=
  (∀ x, q x ∈ C → ∃ y : Γ', y.val = b * x * b⁻¹ ∧ q' y = q x ∧ e (.mk x) = .mk y) ∧ ∀ y, q' y ∈ C → ∃ x : Γ, q x ∈ C ∧ y.val = b * x * b⁻¹
end

variable {D D' : Datum} {k k' : Fld} [NumberField k] [NumberField k'] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (σ' : k' ≃+* F)
  (θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)) (θ' : Gal(Qb/k') ≃* Gal(AlgebraicClosure F/F)) (φ : Grp D k →ₜ* H) (φ' : Grp D' k' →ₜ* H)

structure HasField (L : IntermediateField F (AlgebraicClosure F)) (q : image φ →* Gal(L/F)) : Prop where
  finite : FiniteDimensional F L
  galois : IsGalois F L
  components : IsComponents q
  gal (z) (a : L) : (q (toImage φ z) a : AlgebraicClosure F) = θ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) a

structure Agree (rigid : Prop) (L : IntermediateField F (AlgebraicClosure F)) (q : image φ →* Gal(L/F)) (q' : image φ' →* Gal(L/F)) (e : ConjClasses (image φ) ≃ ConjClasses (image φ')) : Prop where
  field : HasField θ φ L q ∧ HasField θ' φ' L q' ∧ ∀ L₁ q₁, HasField θ φ L₁ q₁ → L₁ = L
  laws : KeepsLaws e
  frobenius : ∀ᶠ v in cofinite, ∀ z z', IsFrobenius σ v z → IsFrobenius σ' v z' → e (.mk (toImage φ z)) = .mk (toImage φ' z')
  untwisted : Untwisted σ φ ↔ Untwisted σ' φ'
  aligned : ∃ b₀, Carries q q' e b₀ ⊥ ∧ ∀ s, ∃ b, Carries q q' e b (.zpowers s) ∧ ∀ x, q x = 1 → b * x * b⁻¹ = b₀ * x * b₀⁻¹
  conjugate : rigid → ∃ b, Carries q q' e b ⊤

variable (F) in
def TwoGroups : Prop := ∀ D D' : Datum, D.IsLanglands → D'.IsLanglands → ∀ (k k' : Fld) [NumberField k] [NumberField k'] (σ : k ≃+* F) (σ' : k' ≃+* F) θ θ', Field.IsChart σ θ → Field.IsChart σ' θ' →
  (∀ n (ψ : Fam F n) (ρ : Param.Rep D k n) (ρ' : Param.Rep D' k' n), Gb.IsParameter σ ψ ρ → Gb.IsParameter σ' ψ ρ' → ∃ L q q' e, Agree σ σ' θ θ' ρ ρ' (IsRigid (image ρ)) L q q' e) ∧
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (ψ : ∀ i, Fam F (n i)) (ρ : ∀ i, Param.Rep D k (n i)) (ρ' : ∀ i, Param.Rep D' k' (n i)), (∀ i, Gb.IsParameter σ (ψ i) (ρ i) ∧ Gb.IsParameter σ' (ψ i) (ρ' i)) →
    ∃ L q q' e, Agree σ σ' θ θ' (family ρ) (family ρ') (CentralIsogenyKernel (image (family ρ)) = ⊥) L q q' e

end SectionsAndComplements.Close.Gr
