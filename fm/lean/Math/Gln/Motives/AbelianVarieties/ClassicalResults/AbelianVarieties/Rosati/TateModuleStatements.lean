import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory ShtukaTheory.Abelian
open Weights.Statement (NumberFieldGaloisGroup χ)

def StWeak : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
    ∃ ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]), ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ σ a b, ψ (ρ σ a) (ρ σ b) = χ ℓ σ * ψ a b) ∧
      ∀ φ f, IsMonHom φ → S.Induces S φ f → ∃ (φ' : A.X ⟶ A.X) (f' : Module.End ℚ_[ℓ] _) (m : ℕ) (t : ℚ),
        IsMonHom φ' ∧ m ≠ 0 ∧ S.Induces S φ' (m • f') ∧ (∀ a b, ψ (f a) b = ψ a (f' b)) ∧
        0 ≤ t ∧ LinearMap.trace _ _ (f * f') = t

def StTraceForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ) (φ : A.X ⟶ A.X)
    (f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])), IsMonHom φ → S.Induces S φ f → f ≠ 0 →
    ∃ (γ : A.X ⟶ A.X) (g : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])), IsMonHom γ ∧ S.Induces S γ g ∧
      LinearMap.trace _ _ (f * g) ≠ 0

end AbelianMotives.ClassicalResults₂.Rosati
