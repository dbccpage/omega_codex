import Gln.Motives.Shtukas.AbelianVarieties.Statement.TateModule
import Gln.Motives.Weights.Statement

noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory Filter
open Weights.Statement (NumberFieldGaloisGroup Place IsFrobeniusAt χ)

variable (K : Type) [Field K] [NumberField K]

structure AbelianVariety.AbelianVarietyTheorems {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) : Prop where
  homology : ∃ (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), topologicalKrullDim A.X.left = g ∧
    ∀ (ℓ) [Fact ℓ.Prime], ∃ (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])) (S : TateModule A ρ),
      Weights.Statement.IsContinuous ρ ∧ ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin'
  weil (φ : A.X ⟶ A.X) [IsMonHom φ] : ∀ᶠ v : Place K in cofinite, ∃ t : ℤ,
    ∀ (ℓ) [Fact ℓ.Prime] (n) (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ) (f σ),
      ↑ℓ ∉ v.asIdeal → S.Induces S φ f → IsFrobeniusAt v σ → LinearMap.trace _ _ (f * ρ σ) = t
  kernel {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])} (S : TateModule A ρ)
    (φ : A.X ⟶ A.X) [IsMonHom φ] (f : ρ.IntertwiningMap ρ) : S.Induces S φ f.toLinearMap →
    ∃ B : AbelianVariety K, Nonempty (TateModule B f.ker.toRepresentation)
  semisimple {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])} :
    TateModule A ρ → ρ.IsSemisimpleRepresentation
  tate {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])} (S : TateModule A ρ) (u) :
    (∀ σ, Commute (ρ σ) u) → u ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}
  rosati {ℓ} [Fact ℓ.Prime] {n} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])} (S : TateModule A ρ) :
    ∃ ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]), ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ σ a b, ψ (ρ σ a) (ρ σ b) = χ ℓ σ * ψ a b) ∧
      ∀ φ f, IsMonHom φ → S.Induces S φ f → f ≠ 0 → ∃ (φ' : A.X ⟶ A.X) (f' : Module.End ℚ_[ℓ] _) (m : ℕ) (t : ℚ),
        IsMonHom φ' ∧ m ≠ 0 ∧ S.Induces S φ' (m • f') ∧ (∀ a b, ψ (f a) b = ψ a (f' b)) ∧
        0 < t ∧ LinearMap.trace _ _ (f * f') = t

def WeilRestriction : Prop :=
  ∀ (ℓ) [Fact ℓ.Prime] (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] [Algebra K' (AlgebraicClosure K)]
    [IsScalarTower K K' (AlgebraicClosure K)] (A : AbelianVariety K') (n)
    (ρ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K') (Fin n → ℚ_[ℓ])), TateModule A ρ →
    ∃ (B : AbelianVariety K) (m : ℕ) (τ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin m → ℚ_[ℓ]))
      (π : (Fin m → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ]), Nonempty (TateModule B τ) ∧
      ∀ F : NumberFieldGaloisGroup K → Fin n → ℚ_[ℓ], (∀ h σ, F (AlgEquiv.restrictScalars K h * σ) = ρ h (F σ)) →
        ∃! w, ∀ σ, π (τ σ w) = F σ

def NumberFieldAbelianVarietyTheorems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], WeilRestriction K ∧ ∀ A : AbelianVariety K, A.AbelianVarietyTheorems

end ShtukaTheory.Abelian
