import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory AlgebraicGeometry MonObj NumberField Polynomial MainClauses.AbelianCuspForms

variable {K : Type} [Field K] [NumberField K]

def GoodReductionAt (A : AbelianVariety K) (v : Place K) : Prop :=
  ∃ (𝒜 : AbelianScheme (ringAt v)) (pr : A.X.left ⟶ 𝒜.X.left), IsBaseChange (ringAt v).subtype 𝒜.X A.X pr

def TorsionUnramifiedAt (A : AbelianVariety K) (m : ℕ) (v : Place K) : Prop :=
  ∀ σ, IsInertiaAt v σ → ∀ y : specOver K (AlgebraicClosure K) ⟶ A.X, y ^ m = 1 → specAut σ ≫ y = y

def TateUnramifiedAt (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (v : Place K) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (_ : TateModule A ρ), ∀ σ, IsInertiaAt v σ → ρ σ = 1

def WeilAt (A : AbelianVariety K) (v : Place K) : Prop :=
  ∃ (P : ℤ[X]) (t : (A.X ⟶ A.X) → ℕ → ℤ), (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = ResidueFieldCard₂ v) ∧
    ∀ (ℓ) [Fact ℓ.Prime] (n) (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ), ↑ℓ ∉ v.asIdeal →
      ∀ σ, IsFrobeniusAt v σ → (ρ σ).charpoly = P.map (Int.castRingHom _) ∧
        ∀ φ f j, IsMonHom φ → S.Induces S φ f → LinearMap.trace _ _ (f * ρ σ ^ j) = t φ j

structure ResultAt (A : AbelianVariety K) (v : Place K) : Prop where
  criterion : List.TFAE [GoodReductionAt A v, ∀ m : ℕ, ↑m ∉ v.asIdeal → TorsionUnramifiedAt A m v,
    {m : ℕ | ↑m ∉ v.asIdeal ∧ TorsionUnramifiedAt A m v}.Infinite,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ↑ℓ ∉ v.asIdeal → TateUnramifiedAt A ℓ v,
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ↑ℓ ∉ v.asIdeal ∧ TateUnramifiedAt A ℓ v]
  tate (ℓ : ℕ) [Fact ℓ.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (GaloisGroup K) V) (S : TateModule A ρ) :
    ↑ℓ ∉ v.asIdeal → (GoodReductionAt A v ↔ ∀ σ, IsInertiaAt v σ → ρ σ = 1)
  isogeny (B : AbelianVariety K) (φ : A.X ⟶ B.X) : IsMonHom φ → IsFinite φ.left → Surjective φ.left →
    (GoodReductionAt A v ↔ GoodReductionAt B v)
  weil : GoodReductionAt A v → WeilAt A v

def Result : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K), ResultAt A v

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
