import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement

set_option autoImplicit false

open NumberField Matrix Kronecker

namespace MainClauses.ArithmeticGeometry

def IsTensor {G E : Type} [Group G] [Field E] {r r' : ℕ} (ρ : G →* GL (Fin r) E) (ρ' : G →* GL (Fin r') E) (τ : G →* GL (Fin (r * r')) E) : Prop :=
  ∀ g, (τ g).val = reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ' g).val)

def IsRestriction {F K : CharactersWithLocalConditions.Fld} (h : F ≤ K) (res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)) : Prop :=
  ∃ j : AlgebraicClosure F ≃+* AlgebraicClosure K,
    (∀ x : F, j (algebraMap F _ x) = algebraMap K _ (IntermediateField.inclusion h x)) ∧ ∀ g x, j (res g x) = g (j x)

def TensorProducts : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r r' : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r') (PadicAlgCl ℓ)),
    IsGeometric ρ → IsSemisimple ρ → IsGeometric ρ' → IsSemisimple ρ' → (∃ τ, IsTensor ρ ρ' τ) ∧ ∀ τ, IsTensor ρ ρ' τ →
      IsGeometric τ ∧ IsSemisimple τ ∧ ∀ A B, Matches σ ρ A → Matches σ ρ' B → ∀ Y, Matches σ τ Y ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y

def Restrictions : Prop :=
  ∀ (F K : CharactersWithLocalConditions.Fld) [NumberField F] [NumberField K] (h : F ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      IsGeometric ρ → IsSemisimple ρ → IsGeometric (ρ.comp res) ∧ IsSemisimple (ρ.comp res) ∧
        ∀ A, Matches σ ρ A → ∀ B, Matches σ (ρ.comp res) B ↔ AutomorphicTensorProduct.WBC h A B

def AlgebraicTransfers : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (A : AutomorphicTensorProduct.Isob F), IsLAlgebraic A →
    (∀ B, IsLAlgebraic B → (∃! Y, AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) ∧ ∀ Y, AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y → IsLAlgebraic Y) ∧
    ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (h : F ≤ K), (∃! B, AutomorphicTensorProduct.WBC h A B) ∧ ∀ B, AutomorphicTensorProduct.WBC h A B → IsLAlgebraic B

def Operations : Prop := TensorProducts ∧ Restrictions ∧ AlgebraicTransfers

end MainClauses.ArithmeticGeometry
