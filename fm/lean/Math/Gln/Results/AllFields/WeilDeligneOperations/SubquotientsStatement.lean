import Gln.Results.AllFields.WeilDeligneOperations.LocalStatement

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf IsWeilDeligneRestriction)

def IsWeilDeligneSubquotient {x : Pt} {n m : ℕ} (U : ComplexWeilDeligne x m) (V : ComplexWeilDeligne x n) : Prop := ∃ (W : Submodule ℂ (Fin n → ℂ)) (p : (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ), W.map p = ⊤ ∧
  ∀ y ∈ W, (V.N *ᵥ y ∈ W ∧ p (V.N *ᵥ y) = U.N *ᵥ p y) ∧ ∀ w, V.ρ w *ᵥ y ∈ W ∧ p (V.ρ w *ᵥ y) = U.ρ w *ᵥ p y

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n)
def SubquotientAt (v : AutomorphicTensorProduct.Pl F) : Prop := ∀ (m : ℕ) (τ : Rep F ℓ m) V U, IsSubquotient τ ρ → IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ τ v U → IsWeilDeligneSubquotient U V
def InducedAt {k : Fld} [NumberField k] (h : k ≤ F) (v : AutomorphicTensorProduct.Pl k) : Prop := ∀ (c : Qb ≃ₐ[k] AlgebraicClosure k) res, IsRestriction h res →
  ∀ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ → ∀ U (V : ∀ w, ComplexWeilDeligne (ptV F w) n), (∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) → IsComplexWeilDeligneOf c σ τ v U →
    U.par = indFin h (fun w => (V w).par) v ∧ m = ∑ w ∈ (finite_placeLiesOver h v).toFinset, n * (ptV F w).W.relIndex (WW k (ptV F w).P) ∧
    ∃ j : AutomorphicTensorProduct.Pl F → Matrix (Fin m) (Fin n) ℂ,
      (∀ w, PlaceLiesOver₆ h v w → ∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) U T ∧ T.N * j w = j w * (V w).N ∧ ∀ g, T.ρ g * j w = j w * (V w).ρ g) ∧
      ⨆ (w) (_ : PlaceLiesOver₆ h v w) (g), LinearMap.range (U.ρ g * j w).mulVecLin = ⊤
end

def SubquotientsInductionsAwayFromEll : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n), IsGeometric ρ →
  (∀ v, (ℓ : 𝓞 F) ∉ v.asIdeal → SubquotientAt i σ ρ v) ∧ ∀ (k : Fld) [NumberField k] (h : k ≤ F) v, (ℓ : 𝓞 k) ∉ v.asIdeal → InducedAt i σ ρ h v

def WeilDeligneOperationsAwayFromEll : Prop := ResultLocal ∧ SubquotientsInductionsAwayFromEll

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
