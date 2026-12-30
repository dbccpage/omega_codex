import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Germs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ} {δ : x.Kˣ}

variable (x ψ n) in
structure Inversion : Prop where
  inversion : ∀ Φ : WeightedShifting.Mx n x.K → ℂ, WeightedShifting.IsTest Φ → WeightedShifting.IsTest (WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ) ∧
    ∀ y, WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) (WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ) y = Φ (-y)

theorem inversion_of_isSelfDual (given : J_given) (sd : WeightedShifting.IsSelfDual (selfDual x ψ) (complexChar x ψ) δ) (pos : 0 < n) :
    Inversion x ψ n :=
  have : BorelSpace x.K := ⟨rfl⟩
  have : ProperSpace x.K := SymplecticTransfer.fvProper x.v
  ⟨(given.1 x.K (selfDual x ψ) (complexChar x ψ) δ n sd pos).1⟩

theorem exists_transform (T : Inversion x ψ n) {Φ : WeightedShifting.Mx n x.K → ℂ} (h : WeightedShifting.IsTest Φ) :
    ∃ Φ', WeightedShifting.IsTest Φ' ∧ WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Φ' = Φ := by
  have a := T.inversion Φ h
  have b := T.inversion _ a.1
  have c := T.inversion _ b.1
  exact ⟨_, c.1, funext fun y => by rw [c.2, a.2, neg_neg]⟩

theorem isTest_zero : WeightedShifting.IsTest (fun _ : WeightedShifting.Mx n x.K => (0 : ℂ)) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩

theorem IsGodementJacquetFactors.equation_zero {ρ : Rp (GLv (Fin n) x.v)} {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (h : IsGodementJacquetFactors x ψ ρ P Pd ε) {c} (hc : c ∈ WeightedShifting.coeffs ρ.π) :
    Germ.Equation x.v P Pd ε 0 0 :=
  Germ.Equation.congr (h.equation _ isTest_zero c hc) (.of_forall fun s => by simp only [godementJacquetZeta, WeightedShifting.zeta, zero_mul, integral_zero, Pi.zero_apply])
    (.of_forall fun s => by simp only [godementJacquetZeta, WeightedShifting.zeta, WeightedShifting.transform, zero_mul, integral_zero, Pi.zero_apply])

end LocalLanglandsTheory
