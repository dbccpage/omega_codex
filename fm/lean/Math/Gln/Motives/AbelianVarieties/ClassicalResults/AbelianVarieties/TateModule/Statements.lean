import Gln.Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open CategoryTheory Filter ShtukaTheory.Abelian
open Weights.Statement (NumberFieldGaloisGroup Place IsFrobeniusAt χ)

def StKernel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ)
    (φ : A.X ⟶ A.X) [IsMonHom φ] (f : ρ.IntertwiningMap ρ), S.Induces S φ f.toLinearMap →
    ∃ B : AbelianVariety K, Nonempty (TateModule B f.ker.toRepresentation)

def StRosati : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
    ∃ ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]), ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ σ a b, ψ (ρ σ a) (ρ σ b) = χ ℓ σ * ψ a b) ∧
      ∀ φ f, IsMonHom φ → S.Induces S φ f → f ≠ 0 → ∃ (φ' : A.X ⟶ A.X) (f' : Module.End ℚ_[ℓ] _) (m : ℕ) (t : ℚ),
        IsMonHom φ' ∧ m ≠ 0 ∧ S.Induces S φ' (m • f') ∧ (∀ a b, ψ (f a) b = ψ a (f' b)) ∧
        0 < t ∧ LinearMap.trace _ _ (f * f') = t

def StWeilRestriction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], WeilRestriction K

end AbelianMotives.ClassicalResults₂
