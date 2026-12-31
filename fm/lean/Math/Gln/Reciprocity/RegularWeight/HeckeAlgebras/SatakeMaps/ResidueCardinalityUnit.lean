import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DecompositionGroups
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ResidueCardUnit
variable {F : Fld} [NumberField F]
theorem not_dvd {p : ℕ} (hp : p.Prime) (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) : ¬ p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hc : p ∣ Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hc
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h3 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right h2
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h3
theorem qu_eq_absNorm₂ {p : ℕ} [Fact p.Prime] [IsCMField F] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (not_dvd (Fact.out) w hw)
  unfold qu
  rw [dif_pos hu]
  rfl
theorem unrCM_of_unr [IsCMField F] (h : UnitaryLift.Unr F) : AutomorphicTensorProduct.IsUnramifiedCMField F := HilbertGaloisRepresentation.A.unramifiedCM_of_unramified h
theorem p_notMem {p : ℕ} {w : Pl F} {P : Ideal Zb} (hw : w ∉ UnitaryTraceFormula.ovP F p) (h : TameTaylorWilesSystems.Ov w P) : (p : Zb) ∉ P := by
  intro hp
  apply hw
  show (p : 𝓞 F) ∈ w.asIdeal
  rw [← h.2]
  show algebraMap (𝓞 F) Zb p ∈ P
  simpa using hp
theorem nu_val (x : Pt) (z : ℂ) (a : x.Kˣ) :
    (BaseChangeAndInduction.nu x z a : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-(WeilDeligneTheory.E.F.od (v := x.v) a : ℂ) * z) := by
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, TameTaylorWilesSystems.S1.q_abs]
end ResidueCardUnit
end WeightedShifting
