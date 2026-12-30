import Gln.GaussianModel.SteinbergForms.Descent.Angles.ConservativeWeights
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Set MeasureTheory

namespace Stretch
variable (ν : ℂ) (θ : ℝ)

def ratio : ℂ := (cos θ + ν * sin θ) * Complex.exp (-θ * Complex.I)

def angle : ℝ := θ + (ratio ν θ).arg

def inv : ℂ := ⟨-ν.re / ν.im, 1 / ν.im⟩

def speed : ℝ := ν.im / Complex.normSq (cos θ + ν * sin θ)

theorem periodic : Function.Periodic (ratio ν) π := fun θ => by
  simp [ratio, add_mul, Complex.exp_add, Complex.exp_neg]; ring

theorem angle_add_pi : angle ν (θ + π) = angle ν θ + π := by rw [angle, angle, periodic]; ring

variable {ν} (p : 0 < ν.im)
include p

theorem inv_pos : 0 < (inv ν).im := one_div_pos.2 p

theorem slit : ratio ν θ ∈ Complex.slitPlane := by
  have e : ratio ν θ * Complex.exp (θ * Complex.I) = cos θ + ν * sin θ := by simp [ratio, mul_assoc, ← Complex.exp_add]
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  simp [Complex.ext_iff, h.2, -Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_mul_right_iff] at e
  have := sin_sq_add_cos_sq θ
  have s : sin θ = 0 := (mul_eq_mul_right_iff.1 e.2).resolve_left (by linarith [h.1])
  have c : cos θ = 0 := eq_zero_of_mul_eq_self_left (h.1.trans_lt one_pos).ne (by simpa [s] using e.1)
  simp [c, s] at this

theorem ratio_ne : ratio ν θ ≠ 0 := Complex.slitPlane_ne_zero (slit θ p)

theorem ratio_inv : ratio (inv ν) (angle ν θ) = (ratio ν θ)⁻¹ := by
  have e : ‖ratio ν θ‖ * Complex.exp (angle ν θ * Complex.I) = ratio ν θ * Complex.exp (θ * Complex.I) := by
    rw [angle, add_comm, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  have x := e.trans (show _ = cos θ + ν * sin θ by simp [ratio, mul_assoc, ← Complex.exp_add])
  have y : ‖ratio ν θ‖ * (cos (angle ν θ) + inv ν * sin (angle ν θ)) = Complex.exp (θ * Complex.I) := by
    simp [Complex.ext_iff, inv, -Complex.ofReal_cos, -Complex.ofReal_sin] at x ⊢
    have := p.ne'
    grind
  refine eq_inv_of_mul_eq_one_left (mul_left_cancel₀ (a := (‖ratio ν θ‖ : ℂ)) (by simpa using ratio_ne θ p) ?_)
  rw [ratio.eq_1 (inv ν), neg_mul, Complex.exp_neg, ← mul_assoc, ← mul_assoc, y]
  rw [mul_right_comm, mul_comm (Complex.exp _), ← e]; simp

theorem angle_inv : angle (inv ν) (angle ν θ) = θ := by
  rw [angle, ratio_inv θ p]; simp [angle, Complex.arg_inv, Complex.slitPlane_arg_ne_pi (slit θ p)]

theorem inv_inv : inv (inv ν) = ν := by simp [inv, Complex.ext_iff]; field

theorem surjective : (angle ν).Surjective := fun θ => ⟨_, by simpa only [inv_inv p] using angle_inv θ (inv_pos p)⟩

theorem speed_pos : 0 < speed ν θ := div_pos p (Complex.normSq_pos.2 (left_ne_zero_of_mul (ratio_ne θ p)))

theorem hasDerivAt : HasDerivAt (angle ν) (speed ν θ) θ := by
  have d : HasDerivAt (ratio ν) _ θ := ((hasDerivAt_cos θ).ofReal_comp.fun_add ((hasDerivAt_sin θ).ofReal_comp.const_mul ν)).fun_mul
    ((hasDerivAt_id' θ).ofReal_comp.fun_neg.mul_const Complex.I).cexp
  have n := left_ne_zero_of_mul (ratio_ne θ p)
  have l := (d.clog_real (slit θ p)).congr_deriv (g' := ((-sin θ : ℝ) + ν * cos θ) / (cos θ + ν * sin θ) - Complex.I)
    (by rw [ratio, Complex.ofReal_one]; field)
  convert (hasDerivAt_id' θ).fun_add (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ l) using 1
  · ext; simp [angle, Complex.log_im]
  · simp [speed, Complex.div_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [← sub_div]; congr 1; linear_combination -ν.im * sin_sq_add_cos_sq θ

theorem strictMono : StrictMono (angle ν) := strictMono_of_hasDerivAt_pos (hasDerivAt · p) (speed_pos · p)

theorem exists_bound : ∃ L > 0, ∀ θ, speed ν θ ≤ L ∧ ν.im / ‖ratio ν θ‖ ≤ L := by
  have e (θ) : speed ν θ = ν.im / ‖ratio ν θ‖ ^ 2 := by simp [speed, ratio, Complex.norm_exp, Complex.sq_norm]
  have c : Continuous (ratio ν) := by unfold ratio; fun_prop
  obtain ⟨L, l⟩ := (((periodic ν).comp fun z => ν.im / ‖z‖ ^ 2 ⊔ ν.im / ‖z‖).compact_of_continuous pi_ne_zero
    (by simp only [Function.comp_def]; fun_prop (disch := simp [ratio_ne _ p]))).bddAbove
  have (θ : ℝ) : speed ν θ ≤ L ∧ ν.im / ‖ratio ν θ‖ ≤ L := e θ ▸ max_le_iff.1 (l ⟨θ, rfl⟩)
  exact ⟨L, (speed_pos 0 p).trans_le (this 0).1, this⟩

variable {I : Type} {C : Type*} [Triangles C] {w w' : Weight I}

theorem eq_tilt (w : Weight I) : w.stretch ν = tilt w fun S => (ratio ν (w S).2).log := by
  funext S; rw [tilt, Complex.log_im, Complex.log_re, exp_log (norm_pos_iff.2 (ratio_ne _ p))]; rfl

theorem stretch_inv (w : Weight I) : (w.stretch ν).stretch (inv ν) = w := funext fun S => Prod.ext (by
  show (w S).1 * ‖ratio ν _‖ * ‖ratio (inv ν) (angle ν _)‖ = _
  simp [ratio_inv _ p, ratio_ne _ p]) (angle_inv _ p)

variable [DecidableEq I] [Fintype I] (K : Conditions I C)

theorem tails (s : w.IsStable) : ∃ M > 0, ∀ θ E, (K.σ (w.stretch ν)).above (angle ν θ) E ≤ M * (K.σ w).above θ E ∧
    (K.σ (w.stretch ν)).below (angle ν θ) E ≤ M * (K.σ w).below θ E := by
  obtain ⟨L, _, l⟩ := exists_bound p
  refine ⟨L * L, by positivity, fun θ E => ?_⟩
  let g := (strictMono p).orderIsoOfSurjective _ (surjective p)
  have key {t} (m : MeasurableSet t) : ∫ θ in g '' t, (K.σ (w.stretch ν)).h θ E ≤ L * L * ∫ θ in t, (K.σ w).h θ E := by
    rw [integral_image_eq_integral_abs_deriv_smul (f := g) m (fun θ _ => (hasDerivAt θ p).hasDerivWithinAt) g.injective.injOn, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (h_nonneg ..)) ((integrable_h ..).const_mul _).integrableOn
      (.of_forall fun θ => ?_)
    have e (θ) : ‖ratio ν θ‖ * (K.σ (w.stretch ν)).χ (angle ν θ) E = _ := K.χ_stretch θ E s p
    have x := e (θ + π)
    rw [periodic, angle_add_pi] at x
    have : (K.σ (w.stretch ν)).h (g θ) E = ν.im / ‖ratio ν θ‖ * (K.σ w).h θ E := by
      have := norm_ne_zero_iff.2 (ratio_ne θ p)
      simp [h, g]; field_simp; linarith [e θ]
    have n := (K.σ w).h_nonneg θ E
    dsimp only
    grw [this, smul_eq_mul, abs_of_pos (speed_pos θ p), (l θ).1, (l θ).2, mul_assoc]
  refine ⟨by simpa only [g.image_Ioi] using! key (measurableSet_Ioi (a := θ)), ?_⟩
  have : g (θ - π) = angle ν θ - π := by rw [eq_sub_iff_add_eq]; simpa using! (angle_add_pi ν (θ - π)).symm
  simpa only [g.image_Iio, this] using! key (measurableSet_Iio (a := θ - π))

theorem exists_moves : ∃ L > 0, ∀ {w w' : Weight I} {η}, w.IsStable → w'.IsStable → 0 < η → Moves (K.σ w) (K.σ w') (-η) η →
    Moves (K.σ (w.stretch ν)) (K.σ (w'.stretch ν)) (-(L * η)) (L * η) := by
  obtain ⟨L, pL, l⟩ := exists_bound p
  have lip := image_sub_le_mul_sub_of_deriv_le (fun θ => (hasDerivAt θ p).differentiableAt) fun θ => (hasDerivAt θ p).deriv.trans_le (l θ).1
  refine ⟨L, pL, fun {w w' η} s s' _ m ε q => ?_⟩
  obtain ⟨r, q, small⟩ := exists_pos_mul_lt q L
  obtain ⟨M, _, hM⟩ := tails p K s'
  obtain ⟨N, _, hN⟩ := m r q
  obtain ⟨R, _, hR⟩ := tails (inv_pos p) K (s.stretch p)
  refine ⟨M * (N * R), by positivity, fun θ t E => ?_⟩
  obtain ⟨θ, rfl⟩ := surjective p θ
  have hR := hR (angle ν θ) E
  rw [stretch_inv p, angle_inv θ p] at hR
  constructor <;> intro _
  · grw [mul_assoc, mul_assoc, ← hR.2, ← (hN θ (θ - η - r) E).1 (by linarith), ← (hM _ E).2]
    exact below_mono _ E (by linarith [@lip (θ - η - r) θ (by linarith)])
  · grw [mul_assoc, mul_assoc, ← hR.1, ← (hN θ (θ + η + r) E).2 le_rfl, ← (hM _ E).1]
    exact above_anti _ E (by linarith [@lip θ (θ + η + r) (by linarith)])

end Stretch

open Stretch in
theorem IsConservativeStable.stretch {I : Type} [DecidableEq I] [Fintype I] {C : Type*} [Triangles C] {K : Conditions I C} {w : Weight I} {ν : ℂ} (H : IsConservativeStable K w)
    (p : 0 < ν.im) : IsConservativeStable K (w.stretch ν) := by
  have q := Stretch.inv_pos p
  refine ⟨H.stable.stretch p, fun E θ ε pε => ?_, ?_, fun η pη => ?_⟩
  · obtain ⟨M, pM, l⟩ := tails p K H.stable
    obtain ⟨θ, rfl⟩ := surjective p θ
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt pε M
    obtain ⟨A, Q, c⟩ := H.cuts.exists_isCut E θ q
    exact ⟨A, Q, c.tri, (above_anti _ A (by linarith)).trans ((l θ A).1.trans (by grw [c.above_le, small])),
      (below_mono _ Q (by linarith)).trans ((l θ Q).2.trans (by grw [c.below_le, small]))⟩
  · obtain ⟨M, _, l⟩ := tails q K (H.stable.stretch p)
    obtain ⟨N, _, hN⟩ := H.total_le
    obtain ⟨R, _, hR⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun S => eventually_ge_atTop ‖Stretch.ratio ν (w S).2‖)).exists
    rw [stretch_inv p] at l
    refine ⟨R * (N * M), by positivity, fun E => ?_⟩
    have x := (l (0 + π) E).2
    rw [angle_add_pi] at x
    have : (K.σ w).mass E ≤ M * (K.σ (w.stretch ν)).mass E := by
      linear_combination (x + (l 0 E).1 - (K.σ w).above_add_below (angle (inv ν) 0) E + M * (K.σ (w.stretch ν)).above_add_below 0 E) / 2
    grw [mul_assoc, mul_assoc, ← this, ← hN, total, total, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← mul_assoc, mul_comm R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR S) (stable_nonneg H.stable S)) (mass_nonneg ..)
  obtain ⟨L, _, m⟩ := exists_moves p K
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pη L
  let f (D : Finset I → ℂ) (S) := (Stretch.ratio ν (w S).2).log + D S + (Stretch.ratio (inv ν) (angle ν (w S).2 + (D S).im)).log
  have c : Continuous fun θ => (Stretch.ratio (inv ν) θ).log := .clog (by unfold Stretch.ratio; fun_prop) (slit · q)
  have t : Tendsto f (𝓝 0) (𝓝 0) := (continuous_pi fun S => .add (by fun_prop) (c.comp' (by fun_prop))).tendsto' _ _
    (funext fun S => by simp [Stretch.ratio_inv _ p, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (slit _ p))])
  filter_upwards [t.eventually (H.near δ pδ)] with D h s
  have e : tilt w (f D) = (tilt (w.stretch ν) D).stretch (inv ν) := by
    rw [eq_tilt q, eq_tilt p]; funext S; simp [tilt, f, angle, Complex.log_im, exp_add, mul_assoc, add_assoc]
  rw [e] at h
  have back := stretch_inv q (tilt (w.stretch ν) D)
  rw [Stretch.inv_inv p] at back
  exact back ▸ (m H.stable (s.stretch q) pδ (h (s.stretch q))).mono

end SteinbergForms.Descent.Angle
