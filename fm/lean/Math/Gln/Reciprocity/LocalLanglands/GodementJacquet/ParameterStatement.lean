import Gln.Reciprocity.LocalLanglands.Compatibility.Statement
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Statement

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

section
variable (x : Pt) (ψ : AddChar x.K Circle) {n : ℕ}
def complexChar : AddChar x.K ℂ := Circle.coeHom.compAddChar ψ
def selfDual : Measure x.K := ENNReal.ofReal (selfDualVolume₂ ψ) • SymplecticTransfer.normalizedAddHaar x.K {y | ‖y‖ ≤ 1}
def godementJacquetZeta (Φ : WeightedShifting.Mx n x.K → ℂ) (c : GLv (Fin n) x.v → ℂ) (s : ℂ) : ℂ := WeightedShifting.zeta (selfDual x ψ) Φ (WeightedShifting.weighted c s)
structure IsGodementJacquetFactors (ρ : Rp (GLv (Fin n) x.v)) (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop where
  converges Φ : WeightedShifting.IsTest Φ → ∀ c ∈ WeightedShifting.coeffs ρ.π, ∀ᶠ s in comap Complex.re atTop,
    Integrable (Φ * WeightedShifting.weighted c s) (WeightedShifting.mat (selfDual x ψ) n) ∧ Integrable (Φ * WeightedShifting.weighted (WeightedShifting.inverted c) s) (WeightedShifting.mat (selfDual x ψ) n)
  factor : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ c} P
  dual : GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ WeightedShifting.coeffs ρ.π, Z = godementJacquetZeta x ψ Φ (WeightedShifting.inverted c)} Pd
  equation Φ : WeightedShifting.IsTest Φ → ∀ c ∈ WeightedShifting.coeffs ρ.π, ∀ e e', AutomorphicRepresentationsGL.Quot x.v P (godementJacquetZeta x ψ Φ c) e →
    AutomorphicRepresentationsGL.Quot x.v Pd (godementJacquetZeta x ψ (WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ) (WeightedShifting.inverted c)) e' → ∀ s, e' (1 - s) = ε s * e s
end

def GodementJacquet : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → ρ.Good → GoodPsi x ψ → Generic ρ ψ →
  ∀ P Pd ε, IsGodementJacquetFactors x ψ ρ P Pd ε ↔ AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (triv (GLv (Fin 1) x.v)) ψ P Pd ε
def GodementJacquetRec : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → ρ.Good → GoodPsi x ψ → Generic ρ ψ → (∃ P Pd ε, IsGodementJacquetFactors x ψ ρ P Pd ε) ∧
  ∀ P Pd ε, IsGodementJacquetFactors x ψ ρ P Pd ε → ∀ s : ℂ, P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (rec' x _ ρ) s ∧
    Pd.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (rec' x _ ρ)) s ∧ ε s = epsPsi x ψ (rec' x _ ρ) s
def PairFactors : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k), π.f.Unitary → π'.f.Unitary → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = π.rk * π'.rk ∧ ∀ v : AutomorphicTensorProduct.Pl k,
  finiteParameter (ptV k v) Y = tenP (π.f.par (ptV k v)) (π'.f.par (ptV k v)) ∧ ∀ ψ, GoodPsi (ptV k v) ψ → ∀ (P Pd : CF k → Polynomial ℂ) (ε : CF k → ℂ → ℂ),
    (∀ σ ∈ Y, IsGodementJacquetFactors (ptV k v) ψ (σ.f.loc v) (P σ) (Pd σ) (ε σ)) → AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ (Y.map P).prod (Y.map Pd).prod (Y.map ε).prod

def GodementJacquetIntegrals : Prop := ∀ (x : Pt) ψ, GoodPsi x ψ → (∃ δ, WeightedShifting.IsSelfDual (selfDual x ψ) (complexChar x ψ) δ) ∧ ∃ κ ≠ (0 : ℂ),
  (∀ (n j : ℕ) (W : GLv (Fin n) x.v → ℂ) (b s : ℂ), j + 2 ≤ n → Integrable (WeightedShifting.weighted W s ∘ WeightedShifting.firstCol n) (WeightedShifting.vec (selfDual x ψ) (j + 1)) →
    PsiJ ψ j W (fun _ : GLv (Fin 1) x.v => b) s = κ * b * WeightedShifting.rankin (selfDual x ψ) j (WeightedShifting.weighted W s)) ∧
  (∀ (W : GLv (Fin 1) x.v → ℂ) (Φ : WeightedShifting.Mx 1 x.K → ℂ) (b s : ℂ), Integrable (Φ * WeightedShifting.weighted W s) (WeightedShifting.mat (selfDual x ψ) 1) →
    PsiE W (fun _ => b) (fun y => Φ ![y]) s = κ * b * godementJacquetZeta x ψ Φ W s) ∧
  ∀ (n : ℕ) (W : GLv (Fin n) x.v → ℂ), 0 < n → SymplecticTransfer.rt (partialLongWeylElement₂ n 1 x.v) (tilde W) = WeightedShifting.dualWhittaker W ∧ tilde W = WeightedShifting.dualWhittaker (SymplecticTransfer.rt (partialLongWeylElement₂ n 1 x.v) W)
def GodementJacquetAndParameter : Prop := GodementJacquet ∧ (IsRecs rec' → GodementJacquetRec)
def GodementJacquetPairFactors : Prop := LocalGlobal → ∀ D : Datum, D.IsLanglands → PairFactors

end LocalLanglandsTheory
