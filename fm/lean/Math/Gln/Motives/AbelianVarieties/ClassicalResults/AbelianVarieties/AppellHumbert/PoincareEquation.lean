import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open Metric

namespace Local

def eig (n : ℕ) : ℤ := 2 ^ n - 3 - (-1) ^ n

theorem eig_ne_zero {n : ℕ} (h1 : n ≠ 1) (h2 : n ≠ 2) : eig n ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp [eig]
  · have h3 : 3 ≤ n := by omega
    have h8 : (2 : ℤ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h3
    rw [eig]
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> omega

theorem norm_inv_eig_le (n : ℕ) : ‖((eig n : ℂ))⁻¹‖ ≤ 1 := by
  by_cases h : eig n = 0
  · simp [h]
  · rw [norm_inv, Complex.norm_intCast]
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast Int.one_le_abs h

theorem apply_smul {g n : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => E g) ℂ) (c : ℂ) (v : E g) :
    (f fun _ => c • v) = c ^ n * f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => c) (fun _ => v)

theorem quad {g : ℕ} (P : FormalMultilinearSeries ℂ (E g) ℂ) :
    Quad fun v => -((P 1 fun _ => v) + P 2 fun _ => v) := by
  refine ⟨0, -(continuousMultilinearCurryFin1 ℂ (E g) ℂ (P 1)),
    -((continuousMultilinearCurryFin1 ℂ (E g) ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (P 2).curryLeft), fun v => ?_⟩
  have e1 : (continuousMultilinearCurryFin1 ℂ (E g) ℂ (P 1)) v = P 1 fun _ => v := by
    rw [continuousMultilinearCurryFin1_apply]
    congr 1
  have e2 : (continuousMultilinearCurryFin1 ℂ (E g) ℂ ((P 2).curryLeft v)) v = P 2 fun _ => v := by
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  change _ = 0 + -((continuousMultilinearCurryFin1 ℂ (E g) ℂ (P 1)) v) +
    -((continuousMultilinearCurryFin1 ℂ (E g) ℂ ((P 2).curryLeft v)) v)
  rw [e1, e2]
  ring

end Local

open Local in
theorem local_ : StLocal := by
  intro g h hh
  obtain ⟨P, R, hP⟩ := hh
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hP.r_pos
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  let Q : FormalMultilinearSeries ℂ (E g) ℂ := fun n => ((eig n : ℂ))⁻¹ • P n
  have hrad : P.radius ≤ Q.radius := FormalMultilinearSeries.radius_le_of_le fun n => by
    change ‖((eig n : ℂ))⁻¹ • P n‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_inv_eig_le n)
  have hrQ : (r : ENNReal) ≤ Q.radius := hrR.le.trans (hP.r_le.trans hrad)
  have hQ : HasFPowerSeriesOnBall Q.sum Q 0 r :=
    (Q.hasFPowerSeriesOnBall (hr0.trans_le hrQ)).mono hr0 hrQ
  have hP' := hP.mono hr0 hrR.le
  have hb : Metric.eball (0 : E g) r = ball 0 r := Metric.eball_coe
  refine ⟨r, Q.sum, _, hr, quad P, hb ▸ hQ.differentiableOn, fun v hv => ?_⟩
  rw [mem_ball_zero_iff] at hv
  have key : ∀ c : ℂ, ‖c‖ ≤ 2 → HasSum (fun n => c ^ n * (((eig n : ℂ))⁻¹ * P n fun _ => v)) (Q.sum (c • v)) := by
    intro c hc
    have hm : c • v ∈ Metric.eball (0 : E g) r := by
      rw [hb, mem_ball_zero_iff, norm_smul]
      nlinarith [norm_nonneg v, norm_nonneg c]
    have := hQ.hasSum hm
    simp only [apply_smul, zero_add] at this
    exact this
  have k2 := key 2 (by simp)
  have k1 := key 1 (by simp)
  have k0 := key (-1) (by simp)
  have e2 : (2 : ℂ) • v = 2 • v := by rw [two_smul, two_smul]
  rw [e2] at k2
  rw [one_smul] at k1
  rw [neg_one_smul] at k0
  have hL := (k2.sub (k1.mul_left 3)).sub k0
  have hm : v ∈ Metric.eball (0 : E g) r := by
    rw [hb, mem_ball_zero_iff]
    linarith
  have hh := hP'.hasSum hm
  rw [zero_add] at hh
  have hR := hh.add ((hasSum_ite_eq 1 (P 1 fun _ => v)).add (hasSum_ite_eq 2 (P 2 fun _ => v))).neg
  refine hL.unique ?_
  convert hR using 1
  funext n
  have he : (2 : ℂ) ^ n - 3 - (-1) ^ n = eig n := by simp [eig]
  have hl : ∀ a : ℂ, 2 ^ n * (((eig n : ℂ))⁻¹ * a) - 3 * (1 ^ n * (((eig n : ℂ))⁻¹ * a)) -
      (-1) ^ n * (((eig n : ℂ))⁻¹ * a) = eig n * ((eig n : ℂ))⁻¹ * a := fun a => by
    linear_combination ((eig n : ℂ))⁻¹ * a * he
  rw [hl]
  by_cases h1 : n = 1
  · subst h1
    simp [eig]
  by_cases h2 : n = 2
  · subst h2
    simp [eig]
  rw [mul_inv_cancel₀ (by exact_mod_cast eig_ne_zero h1 h2)]
  simp [h1, h2]

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
