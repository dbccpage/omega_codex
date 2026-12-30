import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterStatement
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ProductHaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace HaarMeasureProducts
open SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} {c : ℤ}

theorem le_of_trivial (h : ∃ x, ‖x‖ ≤ qv v ^ (c + 1) ∧ ψ x ≠ 1) {y : AdelicSymplecticBasics.Fv K v} (hy : ∀ z, ‖z‖ ≤ ‖y‖ → ψ z = 1) : ‖y‖ ≤ qv v ^ c := by
  obtain ⟨x, a, b⟩ := h
  exact (norm_lt_zpow_iff y c).1 ((not_le.1 fun l => b (hy x l)).trans_le a)

theorem selfDualVolume_eq₂ (h : ∀ x, ‖x‖ ≤ qv v ^ c → ψ x = 1) (h' : ∃ x, ‖x‖ ≤ qv v ^ (c + 1) ∧ ψ x ≠ 1) : selfDualVolume₂ ψ = (√(qv v ^ c))⁻¹ := by
  have e : sSup {r : ℝ | ∃ x : AdelicSymplecticBasics.Fv K v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} = qv v ^ c := IsGreatest.csSup_eq
    ⟨⟨(unif v ^ (-c)).val, by rw [norm_unif_zpow, neg_neg], h⟩, by
      rintro _ ⟨x, rfl, hx⟩
      exact le_of_trivial h' hx⟩
  rw [selfDualVolume₂, e, rpow_eq (zpow_pos (residueCard_pos₃ v) _).le]

theorem selfDualVolume_pos₂ (hc : Continuous ψ) (h1 : ψ ≠ 1) : 0 < selfDualVolume₂ ψ := by
  obtain ⟨c, h, h'⟩ := exists_conductor ψ hc h1
  rw [selfDualVolume_eq₂ h h']
  exact inv_pos.2 (Real.sqrt_pos.2 (zpow_pos (residueCard_pos₃ v) _))

theorem isSelfDual (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ δ, WeightedShifting.IsSelfDual (ENNReal.ofReal (selfDualVolume₂ ψ) • localFieldHaar v) (Circle.coeHom.compAddChar ψ) δ := by
  obtain ⟨c, h, h'⟩ := exists_conductor ψ hc h1
  have n : ‖(unif v ^ (-c)).val‖ = qv v ^ c := by rw [norm_unif_zpow, neg_neg]
  have one (z : AdelicSymplecticBasics.Fv K v) : Circle.coeHom.compAddChar ψ z = 1 ↔ ψ z = 1 := Circle.coe_eq_one
  have := (localVolume_spec (v := v)).1
  refine ⟨unif v ^ (-c), Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.2 (selfDualVolume_pos₂ hc h1)).ne' ENNReal.ofReal_ne_top,
    ⟨unif v, by rw [norm_unif]; exact inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)⟩, fun z => Circle.norm_coe (ψ z), fun y => ?_, fun a => ?_⟩
  · rw [n]
    refine ⟨fun k => le_of_trivial h' fun z hz => ?_, fun k z hz => (one _).2 (h _ ?_)⟩
    · by_cases y0 : y = 0
      · rw [y0, norm_zero, norm_le_zero_iff] at hz
        rw [hz, AddChar.map_zero_eq_one]
      · have := (one _).1 (k (z / y) (by rw [norm_div]; exact div_le_one_of_le₀ hz (norm_nonneg _)))
        rwa [div_mul_cancel₀ _ y0] at this
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans k
  · obtain ⟨k, hk⟩ := exists_norm_zpow a.ne_zero
    rw [n, hk, Measure.real, Measure.smul_apply, localVolume_ball, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (selfDualVolume_pos₂ hc h1).le,
      ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le, selfDualVolume_eq₂ h h', div_eq_inv_mul]

theorem integral_vec {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (f : (Fin j → AdelicSymplecticBasics.Fv K v) → ℂ) :
    ∫ c, f c ∂(WeightedShifting.vec (ENNReal.ofReal r • localFieldHaar v) j) = ((r ^ j : ℝ) : ℂ) * ∫ c, f c ∂integralVectorHaar j v := by
  have := (localVolume_spec (v := v)).1
  rw [vectorVolume_eq_pi]
  exact integral_pi_smul (localFieldHaar v) hr j f

theorem column (j : ℕ) (f : (Fin j → AdelicSymplecticBasics.Fv K v) → ℂ) :
    ∫ y : Fin j → Fin 1 → AdelicSymplecticBasics.Fv K v, f (fun a => y a 0) ∂normalizedAddHaar _ {y | ∀ a b, ‖y a b‖ ≤ 1} = ∫ c, f c ∂integralVectorHaar j v := by
  have : BorelSpace (Fin j → Fin 1 → AdelicSymplecticBasics.Fv K v) := ⟨rfl⟩
  have s := normalizedAddHaar_spec (H := Fin j → Fin 1 → AdelicSymplecticBasics.Fv K v) (B := {y | ∀ a b, ‖y a b‖ ≤ 1}) (isCompact_closedBall 0 1) (box_eq j).le
    ⟨0, by rw [box_eq]; exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  have := s.1
  have := (vectorVolume_spec (n := j) (v := v)).1
  exact integral_column (integralVectorHaar j v) vectorVolume_spec.2 _ s.2 f

theorem hat_eq (hr : 0 ≤ selfDualVolume₂ ψ) (Φ : WeightedShifting.Mx 1 (AdelicSymplecticBasics.Fv K v) → ℂ) (y : Fin 1 → AdelicSymplecticBasics.Fv K v) :
    hat ψ (fun z => Φ ![z]) y = WeightedShifting.transform (ENNReal.ofReal (selfDualVolume₂ ψ) • localFieldHaar v) (Circle.coeHom.compAddChar ψ) Φ ![y] := by
  refine Eq.trans ?_ (integral_pi_one (WeightedShifting.vec (ENNReal.ofReal (selfDualVolume₂ ψ) • localFieldHaar v) 1) _).symm
  rw [integral_vec hr, hat]
  refine congrArg _ (congrArg _ (funext fun z => congrArg (Φ ![z] * ·) ?_))
  have e : (of ![z] * of ![y] : Matrix (Fin 1) (Fin 1) (AdelicSymplecticBasics.Fv K v)).trace = z ⬝ᵥ y := by
    rw [Matrix.trace_fin_one, Matrix.mul_apply, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  exact (congrArg (fun t => (ψ t : ℂ)) e).symm

end HaarMeasureProducts

end LocalLanglandsTheory
