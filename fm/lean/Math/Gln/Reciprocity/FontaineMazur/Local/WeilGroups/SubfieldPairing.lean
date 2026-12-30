import Gln.Reciprocity.FontaineMazur.Zeros.Conductor
import Gln.ForMathlib.LFunction.Artin.Frobenius

noncomputable section

open MeasureTheory Real Set Module NumberField

namespace FontaineMazurTheory.Local.Groups

open Cover Zeros

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ}

theorem indicator_subgroup_inv {K : Type} [Group K] (H : Subgroup K) (k : K) :
    (H : Set K).indicator (1 : K → ℝ) k⁻¹ = (H : Set K).indicator 1 k := by
  classical simp [indicator_apply]

theorem thetaNonneg_subgroup {K : Type} [Group K] [SheetGroup K] [Fintype K] {law : FrobeniusLaw K} {V : Cover.Places P law}
    {Q : Form K} (h : G.HasCurve V Q) (H : Subgroup K) :
    Weil.ThetaNonneg fun D => Weil.deg D + Weil.wt D - H.index * atOne Q ((H : Set K).indicator 1) D := by
  classical
  let c : K → ℝ := (H.index : ℝ) • (H : Set K).indicator 1
  have one : ∫ k, c k = 1 := by
    have : ((Finset.univ.filter (· ∈ H)).card : ℝ) * H.index = Fintype.card K := by
      simpa [Fintype.card_subtype] using congrArg (Nat.cast (R := ℝ)) H.card_mul_index
    simp [SheetGroup.integral_eq_sum, c, indicator_apply, Finset.sum_ite, this]
  have unit (κ k : K) : c k * c (k⁻¹ * κ) = c k * c κ := by
    by_cases mem : k ∈ H
    · simp [c, indicator_apply, H.mul_mem_cancel_left (H.inv_mem mem)]
    · simp [c, mem]
  have mul (D E : ℝ → ℝ) : conv (outer D c) (outer E c) = outer (Weil.conv D E) c := by
    simp only [conv_outer, unit, integral_mul_const, one, one_mul]
  have star (D : ℝ → ℝ) : reflect (outer D c) = outer (Weil.reflect D) c :=
    (reflect_outer D c).trans (congrArg _ (funext fun κ => by simp [c, indicator_subgroup_inv]))
  have trace {D} (hD : Weil.IsTest D) :
      Q.trace (outer D c) = Weil.deg D + Weil.wt D - H.index * atOne Q ((H : Set K).indicator 1) D := by
    rw [Form.trace, deg_outer, wt_outer, one, mul_one, mul_one, ← atOne_smul Q (.of_finite _) _ hD, atOne]
  refine ⟨1 / 2, fun E hE q hq => ?_⟩
  have test : Weil.IsTest q := hq ▸ hE.isTest_conv hE.reflect.integrable.locallyIntegrable hE.reflect.hasCompactSupport
  have first := h.elementary_nonneg (isTest_outer hE (.of_finite c)) 1
  have second := h.elementary_nonneg (isTest_outer hE (.of_finite c)) 2
  simp only [Weil.elementary_one, Weil.elementary_two, Form.powerSum, Nat.reduceSub, Function.iterate_zero_apply,
    Function.iterate_one, star, mul, ← hq, trace test,
    trace (test.isTest_conv test.integrable.locallyIntegrable test.hasCompactSupport)] at first second
  constructor <;> linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (H : Subgroup Gal(L/ℚ)) (F : Type) [Field F] [NumberField F]
  [Algebra F L]

theorem exists_fixed : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F L), IsGaloisGroup H F L :=
  ⟨(FixedPoints.intermediateField H : IntermediateField ℚ L), _, inferInstance, _, IsGaloisGroup.subgroup _ ℚ L H⟩

variable [IsGaloisGroup H F L]

theorem finrank_mul_card : finrank ℚ F * Nat.card H = finrank ℚ L := by
  rw [IsGaloisGroup.card_eq_finrank H F L, finrank_mul_finrank]

theorem index_eq_finrank : H.index = finrank ℚ F :=
  Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) <| by
    rw [finrank_mul_card, H.index_mul_card, IsGalois.card_aut_eq_finrank]

open Classical in
theorem vonMangoldt_fixed (n : ℕ) :
    NumberField.vonMangoldt F n / finrank ℚ F = ∑ g with g ∈ H, frobeniusVonMangoldt L g⁻¹ n / finrank ℚ L := by
  have pos : (0 : ℝ) < Nat.card H := mod_cast Nat.card_pos
  have := Equiv.sum_comp (Equiv.inv H) (frobeniusVonMangoldt L · n)
  rw [sum_frobeniusVonMangoldt F] at this
  rw [← Finset.sum_div, Finset.sum_subtype _ (p := (· ∈ H)) (by simp), ← finrank_mul_card H F, Nat.cast_mul,
    ← mul_div_mul_right _ _ pos.ne', mul_comm, ← this]
  rfl

theorem log_mul_integral_pow {p j : ℕ} (good : (galoisLaw L).Good p) (pos : 0 < j) (c : Gal(L/ℚ) → ℝ) :
    log p * ∫ g, c (g ^ j) ∂(galoisLaw L).measure p = ∑ g, c g * (frobeniusVonMangoldt L g⁻¹ (p ^ j) / finrank ℚ L) := by
  classical
  have ne : (finrank ℚ L : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  simp only [Primes.frobeniusVonMangoldt_pow good.1 good.2 pos, mul_div_cancel_left₀ _ ne]
  rw [galoisLaw_measure, integral_galoisMeasure, if_neg (by exact good.2)]
  simp only [inv_inv, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => by simp; ring

variable {V : Cover.Places P (galoisLaw L)} {Q : Form Gal(L/ℚ)}

theorem atOne_subgroup (curve : G.HasCurve V Q) {D : ℝ → ℝ} (hD : Weil.IsTest D) :
    finrank ℚ F * atOne Q ((H : Set Gal(L/ℚ)).indicator 1) D = Weil.Zeta.fieldPairing F D := by
  classical
  have h := curve.choose_spec.seesPrimes
  have theta := thetaNonneg_subgroup curve H
  rw [index_eq_finrank H F] at theta
  have inv := indicator_subgroup_inv H
  set c : Gal(L/ℚ) → ℝ := (H : Set Gal(L/ℚ)).indicator 1
  have smooth := IsSmoothInEntries.of_finite c
  have share {p : ℕ} (hp : (galoisLaw L).Good p) (j : ℕ) :
      NumberField.vonMangoldt F (p ^ (j + 1)) / finrank ℚ F = log p * ∫ g, c (g ^ (j + 1)) ∂(galoisLaw L).measure p := by
    rw [vonMangoldt_fixed H, log_mul_integral_pow hp j.succ_pos, Finset.sum_filter]
    simp [c, indicator_apply]
  refine Weil.eq_fieldPairing F (bad := (galoisLaw L).bad) (isTestLinear_atOne Q smooth) (fun D hD => ?_)
    (fun D hD h0 zero s hs N => ?_) (fun D hD h0 s hs N => ?_) theta hD
  · simpa only [atOne, reflect_outer, inv] using pairing_reflect_one Q _ (isTest_outer hD smooth)
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_)
      (h.sum_le hD h0 smooth (indicator_nonneg (by simp)) (by simp [zero]) (fun p hp => (hs p hp).1) N)
    simp only [share (hs p hp), inv, Weil.Conductor.bothWays]
    ring
  · rw [← atOne_one Q hD, ← atOne_sub Q .one smooth hD]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_)
      (h.sum_le (c := 1 - c) hD h0 (.of_finite _) (sub_nonneg.2 (indicator_le_self' (by simp)))
        (by simp [c]) (fun p hp => (hs p hp).1) N)
    have := (galoisLaw L).isProbabilityMeasure (hs p hp)
    simp only [share (hs p hp), Pi.sub_apply, Pi.one_apply, inv, Weil.Conductor.bothWays]
    rw [integral_sub .of_finite .of_finite, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1, integral_const, probReal_univ, one_smul]
    ring

end FontaineMazurTheory.Local.Groups
