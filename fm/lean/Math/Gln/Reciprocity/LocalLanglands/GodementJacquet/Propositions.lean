import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterStatement

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

def J_measure : Prop := ∀ (x : Pt) ψ, GoodPsi x ψ → (∃ δ, WeightedShifting.IsSelfDual (selfDual x ψ) (complexChar x ψ) δ) ∧
  (∀ (j : ℕ) (f : (Fin j → x.K) → ℂ), ((selfDualVolume₂ ψ ^ (j * 1) : ℝ) : ℂ) *
    ∫ y : Fin j → Fin 1 → x.K, f (fun a => y a 0) ∂SymplecticTransfer.normalizedAddHaar _ {y | ∀ a b, ‖y a b‖ ≤ 1} = ∫ c, f c ∂(WeightedShifting.vec (selfDual x ψ) j)) ∧
  ∀ (Φ : WeightedShifting.Mx 1 x.K → ℂ) (y : Fin 1 → x.K), hat ψ (fun z => Φ ![z]) y = WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ ![y]
def J_torus : Prop := ∀ (x : Pt) (μ : Measure x.K), μ.IsAddHaarMeasure → ∃ κ ≠ (0 : ℂ), ∀ (f : x.K → ℂ) (F : GLv (Fin 1) x.v → ℂ), Integrable f μ →
  (∀ h, F h = f (h.val 0 0) * (‖h.val 0 0‖ : ℝ)) → intN F = κ * ∫ a, f a ∂μ
def J_model : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → ρ.Good → GoodPsi x ψ →
  (∀ W, W ∈ Wh ρ ψ ↔ W = 0 ∨ ∃ Λ y, WeightedShifting.IsModel ρ.π (complexChar x ψ) Λ ∧ W = WeightedShifting.coef ρ.π Λ y) ∧
  (∀ W', W' ∈ Wh (triv (GLv (Fin 1) x.v)) ψ⁻¹ ↔ ∃ b : ℂ, W' = fun _ => b) ∧ centralCharacterNegOne (triv (GLv (Fin 1) x.v)) = 1
def J_high : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 1 < n → ρ.Good → GoodPsi x ψ → Generic ρ ψ →
  ∀ P Pd ε, IsGodementJacquetFactors x ψ ρ P Pd ε ↔ LEpsilonFactorsOfLt ρ (triv (GLv (Fin 1) x.v)) ψ P Pd ε
def J_one : Prop := ∀ (x : Pt) (ρ : Rp (GLv (Fin 1) x.v)) ψ, ρ.Good → GoodPsi x ψ → Generic ρ ψ →
  ∀ P Pd ε, IsGodementJacquetFactors x ψ ρ P Pd ε ↔ LEpsilonFactorsOfEq ρ (triv (GLv (Fin 1) x.v)) ψ P Pd ε
def J_tensor : Prop := ∀ (x : Pt) (φ φ' χ : Par x), (∀ a ∈ φ, a.2 = 0) → (∀ a ∈ φ', a.2 = 0) → (∀ a ∈ χ, a.2 = 0) →
  (∀ σ ∈ WW x.k x.P, ∀ c, boundedParameterCharacter x χ σ c = boundedParameterCharacter x φ σ c * boundedParameterCharacter x φ' σ c) → χ = tenP φ φ'
def J_product : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k), π.f.Unitary → π'.f.Unitary → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = π.rk * π'.rk ∧
  ∀ v : AutomorphicTensorProduct.Pl k, finiteParameter (ptV k v) Y = tenP (π.f.par (ptV k v)) (π'.f.par (ptV k v))

def FourierInversionAndIntegrability : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) ψ δ (n : ℕ),
  WeightedShifting.IsSelfDual μ ψ δ → 0 < n →
    (∀ Φ : WeightedShifting.Mx n F → ℂ, WeightedShifting.IsTest Φ → WeightedShifting.IsTest (WeightedShifting.transform μ ψ Φ) ∧ ∀ x, WeightedShifting.transform μ ψ (WeightedShifting.transform μ ψ Φ) x = Φ (-x)) ∧
    ∀ c : GL (Fin n) F → ℂ, Continuous c → WeightedShifting.Moderate c → ∀ᶠ s in comap Complex.re atTop, LocallyIntegrable (WeightedShifting.weighted c s) (WeightedShifting.mat μ n)
def J_given : Prop := FourierInversionAndIntegrability ∧ WeightedShifting.Result

theorem godementJacquet_of (high : J_high) (one : J_one) : GodementJacquet := fun x n ρ ψ pos good psi generic P Pd ε => by
  rcases (Nat.succ_le_of_lt pos).eq_or_lt with h | h
  · obtain rfl : n = 1 := h.symm
    exact (one x ρ ψ good psi generic P Pd ε).trans ⟨fun k => .inr (.inr ⟨rfl, k⟩), fun k => by
      rcases k with k | k | ⟨_, k⟩
      exacts [absurd k.1 (lt_irrefl _), absurd k.1 (lt_irrefl _), k]⟩
  · exact (high x n ρ ψ h good psi generic P Pd ε).trans ⟨fun k => .inl ⟨h, k⟩, fun k => by
      rcases k with k | k | ⟨e, _⟩
      exacts [k.2, absurd k.1 (by omega), absurd e (by omega)]⟩

end LocalLanglandsTheory
