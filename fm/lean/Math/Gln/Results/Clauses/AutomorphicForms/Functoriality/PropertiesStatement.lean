import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open BaseChangeAndInduction (pE)

def UnitaryTrick : Prop :=
  (∀ (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), IsAlgebraic r ↔
    ∀ p q, ∃ φ : (Fin n → Fin n → ℂ) → ℂ, ∀ g : GL (Fin n) ℂ, DifferentiableAt ℂ φ g.val ∧ (r g).val p q = φ g.val) ∧
  ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (n : Fin s → ℕ) (m : ℕ) (r₀ : LGroup k E n →* Lift.U m),
    (Continuous fun a : Dual k E n × Gal k => r₀ ⟨a.1, a.2⟩) → ∃! r : ComplexLGroup k E n →* GL (Fin m) ℂ, IsHolomorphic r ∧ ∀ a, r (compact a) = Unitary.toUnits (r₀ a)

def Eigenvalues : Prop := ∀ (n m k : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (g : GL (Fin n) ℂ) (α : Fin n → ℂ), g.val.charpoly.roots = Finset.univ.val.map α →
  (IsSymmetricPower k r → (r g).val.charpoly.roots = Finset.univ.val.map fun t : Sym (Fin n) k => (t.val.map α).prod) ∧
  (IsExteriorPower k r → (r g).val.charpoly.roots = (Finset.univ.powersetCard k).val.map fun t => ∏ i ∈ t, α i) ∧
  (IsAdjoint r → 0 < n → 1 ::ₘ (r g).val.charpoly.roots = Finset.univ.val.map fun t : Fin n × Fin n => α t.1 / α t.2)

def FormalLifts : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (A Y : Isob k), IsAlgebraic r → AutomorphicTensorProduct.rank A = n → IsLift r A Y →
  IsLift (MonoidHom.id (GL (Fin n) ℂ)) A A ∧ IsAlgebraic (dual r) ∧ IsLift (dual r) A (dualI Y) ∧ IsLift r (dualI A) (dualI Y) ∧
  (∀ (l : ℕ) (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ), IsAlgebraic r' → IsAlgebraic (r'.comp r) ∧ ∀ Z, IsLift r' Y Z ↔ IsLift (r'.comp r) A Z) ∧
  (∀ (m' : ℕ) (r' : GL (Fin n) ℂ →* GL (Fin m') ℂ) Y', IsAlgebraic r' → IsLift r' A Y' →
    (∃ t, IsTensor r r' t) ∧ (∃ t : GL (Fin n) ℂ →* GL (Fin (m + m')) ℂ, IsAlgebraic t ∧ ∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly) ∧
    (∀ t, IsTensor r r' t → IsAlgebraic t ∧ ∀ Z, IsLift t A Z ↔ IsProduct Y Y' Z) ∧
    ∀ (l : ℕ) (t : GL (Fin n) ℂ →* GL (Fin l) ℂ), IsAlgebraic t → (∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly) → IsLift t A (Y + Y')) ∧
  ∀ (K : Fld) [NumberField K] (h : k ≤ K) B Z, Transfer.IsBaseChange h A B → (IsLift r B Z ↔ Transfer.IsBaseChange h Y Z)

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n) (A : Isob F)
def InducedWeilDeligne (_ : Isob F) : Prop := ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k) (h : k ≤ F) res, IsRestriction h res →
  ∀ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ → ∀ v U (V : ∀ w, ComplexWeilDeligne (ptV F w) n), (∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) → IsComplexWeilDeligneOf c σ τ v U →
    m = ∑ w ∈ (finite_placeLiesOver h v).toFinset, n * (ptV F w).W.relIndex (WW k (ptV F w).P) ∧ ∃ j : AutomorphicTensorProduct.Pl F → Matrix (Fin m) (Fin n) ℂ,
      (∀ w, PlaceLiesOver₆ h v w → ∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) U T ∧ T.N * j w = j w * (V w).N ∧ ∀ g, T.ρ g * j w = j w * (V w).ρ g) ∧
      ⨆ (w) (_ : PlaceLiesOver₆ h v w) (g), LinearMap.range (U.ρ g * j w).mulVecLin = ⊤
def PureComposite : Prop := ∀ (w d : ℤ) (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (τ : Rep F ℓ m) Y, IsExact σ (ρ.comp i.autCongr.toMonoidHom) A (fun _ => w) →
  IsAlgebraic r → HasDegree r d → Corresponds i σ τ Y → IsLift r A Y → IsExact σ (τ.comp i.autCongr.toMonoidHom) Y (fun _ => d * w) ∧
    ∃ Y₀, AutomorphicTensorProduct.Unit (A.map (normTwist (w / 2))) ∧ AutomorphicTensorProduct.Unit Y₀ ∧ IsLift r (A.map (normTwist (w / 2))) Y₀ ∧ Y = Y₀.map (normTwist (-(d * w / 2))) ∧ Riemann Y (-(d * w / 2)) (poles Y₀)
end

def OperationsAndLiftsProperties : Prop := ExactOperations ∧ ExactLifts ∧ UnitaryTrick ∧ Eigenvalues ∧ FormalLifts ∧ ForPairs InducedWeilDeligne ∧ ForPairs PureComposite

end MainClauses.ArithmeticGeometry.FunctorialOperations
