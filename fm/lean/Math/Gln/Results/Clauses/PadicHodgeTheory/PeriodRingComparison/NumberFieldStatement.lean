import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.StatementNonnegativeWeights
import Gln.Reciprocity.FontaineMazur.HodgeTateWeights.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Defs

set_option autoImplicit false

noncomputable section

open NumberField

namespace MainClauses.ArithmeticGeometry.Ring

def IsLocal {F : Type} [Field F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  K = .adjoin ℚ_[ℓ] (Set.range fun x : F => e (algebraMap F _ x)) ∧
    ∀ (g : PadicHodge.Γ ℓ) (s : Gal(AlgebraicClosure F/F)), (∀ x, e (s x) = g (e x)) → ρ g = R s

def EveryField : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    Nonempty (AlgebraicClosure F →+* PadicAlgCl ℓ) ∧ (∀ e, ∃ K ρ, IsLocal R e K ρ) ∧ (∀ e K ρ, IsLocal R e K ρ → IsRep K ρ) ∧
    (FontaineMazurTheory.IsDeRham R ↔ ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ) ∧
    (FontaineMazurTheory.HasNonnegativeWeights R ↔ ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ ∧ FontaineDdR K ρ ≤ DeRhamFiltrationTensor ℓ _ r 0) ∧
    ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ →
      (∀ h, FontaineMazurTheory.HasSignedWeights R e h ↔ ∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = h.count a) ∧
      ∀ h, FontaineMazurTheory.HasTateWeights R e h ↔ ∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = (h.map (Nat.cast : ℕ → ℤ)).count a

def AdmissibleAgrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K : PadicHodge.PadicCoeffField p) (ρ₀ : K.fixingSubgroup →* GL (Fin n) ℚ_[p]) (ρ : PadicHodge.Γ p → GL (Fin n) ℚ_[p]),
    FiniteDimensional ℚ_[p] K → Continuous ρ₀ → (∀ g : K.fixingSubgroup, ρ g = ρ₀ g) →
    let 𝒪 := PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]
    (PeriodRingTheory.Admissible p 𝒪 (PeriodRingTheory.Bcris p 𝒪) ⊤ ρ₀ ↔ IsCrystalline K ρ) ∧
      (PeriodRingTheory.Admissible p 𝒪 (PeriodRingTheory.Bst p 𝒪) ⊤ ρ₀ ↔ IsSemistable K ρ) ∧ (PeriodRingTheory.Admissible p 𝒪 ⊤ ⊤ ρ₀ ↔ IsDeRham K ρ)

end MainClauses.ArithmeticGeometry.Ring
