import Gln.Results.AllFields.WeilDeligneOperations.Statement

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf IsAlgebraic IsWeilDeligneTensor IsWeilDeligneDual IsWeilDeligneRestriction IsWeilDeligneComposite)

def IsWeilDeligneSum {x : Pt} {n m : ℕ} (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) (T : ComplexWeilDeligne x (n + m)) : Prop :=
  (∀ w, T.ρ w = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (V.ρ w) 0 0 (V'.ρ w))) ∧ T.N = reindex finSumFinEquiv finSumFinEquiv (fromBlocks V.N 0 0 V'.N)

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n) (v : AutomorphicTensorProduct.Pl F) (V : ComplexWeilDeligne (ptV F v) n)
structure Commutes : Prop where
  unique : ∀ ρ' V', ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic ρ ρ' → IsComplexWeilDeligneOf i σ ρ' v V' → V.Iso V'
  sum : ∀ (n' : ℕ) (ρ' : Rep F ℓ n') τ V' U, IsGeometric ρ' → IsSum ρ ρ' τ → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneSum V V' T ∧ U.Iso T
  tensor : ∀ (n' : ℕ) (ρ' : Rep F ℓ n') τ V' U, IsGeometric ρ' → IsTensor ρ ρ' τ → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneTensor V V' T ∧ U.Iso T
  dual : ∀ U, IsComplexWeilDeligneOf i σ (dual ρ) v U → ∃ T, IsWeilDeligneDual V T ∧ U.Iso T
  restriction : ∀ (K : Fld) [NumberField K] (j : Qb ≃ₐ[K] AlgebraicClosure K) (h : F ≤ K) res w U, IsRestriction h res → PlaceLiesOver₆ h v w →
    IsComplexWeilDeligneOf j σ (ρ.comp res) w U → ∃ T, IsWeilDeligneRestriction (mv (ptV F v) (ptV K w)) V T ∧ U.Iso T
def CommutesWithLifts : Prop := ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (τ : Rep F ℓ m) U, IsAlgebraic r →
  (∀ g, GeneralLinearGroup.map σ.toRingHom (τ g) = r (GeneralLinearGroup.map σ.toRingHom (ρ g))) → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneComposite r V T ∧ U.Iso T
end

def OperationsAwayFromEll : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n) v V,
  IsGeometric ρ → (ℓ : 𝓞 F) ∉ v.asIdeal → IsComplexWeilDeligneOf i σ ρ v V → Commutes i σ ρ v V ∧ CommutesWithLifts i σ ρ v V

def Above : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n) v V,
  IsGeometric ρ → (ℓ : 𝓞 F) ∈ v.asIdeal → IsComplexWeilDeligneOf i σ ρ v V → Commutes i σ ρ v V

def ResultLocal : Prop := Result ∧ OperationsAwayFromEll ∧ Above

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
