import Mathlib

noncomputable section
namespace Maass.Automorphic.Gap
open Function MeasureTheory
open scoped Real ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * .I)

@[simp] theorem norm_phase (x) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop
theorem phase_add (x y) : phase (x + y) = phase x * phase y := by simp [phase, mul_add, add_mul, Complex.exp_add]
theorem conj_phase (x) : conj (phase x) = phase (-x) := by simp [phase, ← Complex.exp_conj, map_ofNat]

theorem phase_eq_one {x} : phase x = 1 ↔ ∃ n : ℤ, x = n := Complex.exp_eq_one_iff.trans <| exists_congr fun n => by
  rw [show (2 * π * x : ℝ) * Complex.I = x * (2 * π * .I) by push_cast; ring, mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast

@[simp] theorem phase_int (n : ℤ) : phase n = 1 := phase_eq_one.2 ⟨n, rfl⟩

def HasMean (u : ℝ → ℂ) (z : ℂ) : Prop := ∃ (U : ℝ → ℂ) (C : ℝ), ∀ x, ‖U x‖ ≤ C ∧ HasDerivAt U (u x - z) x

variable {u v : ℝ → ℂ} {z w : ℂ} {A B : ℝ}

theorem HasMean.unique : HasMean u z → HasMean u w → z = w := by
  rintro ⟨U, C, a⟩ ⟨V, D, b⟩
  by_contra h
  obtain ⟨x, p, l⟩ := exists_pos_lt_mul (norm_sub_pos_iff.2 h) (2 * C + 2 * D)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun x _ => (b x).2.sub (a x).2) (by simp)
  replace e : x * ‖z - w‖ = ‖V x - U x - (V 0 - U 0)‖ := by simpa [abs_of_pos p, -intervalIntegral.integral_sub] using congrArg norm e
  linarith [norm_sub_le_of_le (norm_sub_le_of_le (b x).1 (a x).1) (norm_sub_le_of_le (b 0).1 (a 0).1)]

theorem hasMean_periodic (c : Continuous u) (p : Periodic u 1) : HasMean u (∫ x in 0..1, u x) := by
  let U (t : ℝ) := (∫ x in 0..t, u x) - t • ∫ x in 0..1, u x
  have d t : HasDerivAt U (u t - ∫ x in 0..1, u x) t :=
    ((c.integral_hasStrictDerivAt 0 t).hasDerivAt.sub ((hasDerivAt_id t).smul_const _)).congr_deriv (by simp)
  have q : Periodic U 1 := fun t => by simp [U, p.intervalIntegral_add_eq_add 0 t c.intervalIntegrable, add_mul]
  obtain ⟨C, b⟩ := (q.isBounded_of_continuous one_ne_zero (continuous_iff_continuousAt.2 fun t => (d t).continuousAt)).exists_norm_le
  exact ⟨U, C, fun t => ⟨b _ ⟨t, rfl⟩, d t⟩⟩

theorem periodic_phase (n : ℤ) : Periodic (fun x => phase (n * x)) 1 := fun x => by simp [mul_add, phase_add]

def CoeffLe (u : ℝ → ℂ) (B : ℝ) : Prop := ∀ ξ, ∃ z, ‖z‖ ≤ B ∧ HasMean (fun x => u x * phase (ξ * x)) z

namespace CoeffLe

theorem of_periodic (c : Continuous u) (p : Periodic u 1) (h : ∀ n : ℤ, ‖∫ x in 0..1, u x * phase (n * x)‖ ≤ B) : CoeffLe u B := by
  intro ξ
  have k : Continuous fun x => u x * phase (ξ * x) := by fun_prop
  by_cases e : phase ξ = 1
  · obtain ⟨n, rfl⟩ := phase_eq_one.1 e
    exact ⟨_, h n, hasMean_periodic k (p.mul (periodic_phase n))⟩
  obtain ⟨C, b⟩ := (p.isBounded_of_continuous one_ne_zero c).exists_norm_le
  let U (t : ℝ) := ∫ x in 0..t, u x * phase (ξ * x)
  have d t : HasDerivAt U _ t := (k.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨0, by simpa using (norm_nonneg _).trans (h 0), fun t => (U (t + 1) - U t) / (phase ξ - 1), C / ‖phase ξ - 1‖, fun t => ⟨?_, ?_⟩⟩
  · rw [norm_div, intervalIntegral.integral_interval_sub_left (k.intervalIntegrable _ _) (k.intervalIntegrable _ _)]
    grw [intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x _ => by simpa using b _ ⟨x, rfl⟩]; simp
  · refine ((((d (t + 1)).comp_add_const t 1).sub (d t)).div_const _).congr_deriv ?_
    rw [div_eq_iff (sub_ne_zero.2 e), p t, mul_add, mul_one, phase_add]; ring

theorem integral_le (h : CoeffLe u B) (c : Continuous u) (p : Periodic u 1) (n : ℤ) : ‖∫ x in 0..1, u x * phase (n * x)‖ ≤ B := by
  obtain ⟨z, l, m⟩ := h n
  rwa [m.unique (hasMean_periodic (by fun_prop) (p.mul (periodic_phase n)))] at l

theorem mono (h : CoeffLe u A) (l : A ≤ B) : CoeffLe u B := fun ξ => (h ξ).imp fun _ k => ⟨k.1.trans l, k.2⟩

theorem sum {ι : Type} [Fintype ι] {u : ι → ℝ → ℂ} {B : ι → ℝ} (h : ∀ i, CoeffLe (u i) (B i)) :
    CoeffLe (fun x => ∑ i, u i x) (∑ i, B i) := fun ξ => by
  choose z l U C b d using fun i => h i ξ
  exact ⟨∑ i, z i, norm_sum_le_of_le _ fun i _ => l i, fun x => ∑ i, U i x, ∑ i, C i, fun x =>
    ⟨norm_sum_le_of_le _ fun i _ => b i x, (HasDerivAt.fun_sum fun i _ => d i x).congr_deriv (by simp [Finset.sum_mul])⟩⟩

theorem mul (h : CoeffLe u B) (w : ℂ) : CoeffLe (w * u ·) (‖w‖ * B) := fun ξ => by
  obtain ⟨z, l, U, C, k⟩ := h ξ
  exact ⟨w * z, norm_mul_le_of_le le_rfl l, (w * U ·), _, fun x =>
    ⟨norm_mul_le_of_le le_rfl (k x).1, ((k x).2.const_mul w).congr_deriv (by ring)⟩⟩

theorem re (h : CoeffLe u B) : CoeffLe (fun x => (u x).re) B := by
  have k : CoeffLe (fun x => conj (u x)) B := fun ξ => by
    obtain ⟨z, l, U, C, k⟩ := h (-ξ)
    exact ⟨conj z, by simpa, fun x => conj (U x), C, fun x => ⟨by simpa using (k x).1, (k x).2.star.congr_deriv (by simp [conj_phase])⟩⟩
  simpa [Complex.add_conj] using (sum (u := ![u, fun x => conj (u x)]) (B := fun _ => B) (Fin.forall_fin_two.2 ⟨h, k⟩)).mul 2⁻¹

theorem affine (h : CoeffLe u B) {a : ℝ} (n : a ≠ 0) (b : ℝ) : CoeffLe (fun x => u (a * x + b)) B := fun ξ => by
  obtain ⟨z, l, U, C, k⟩ := h (ξ / a)
  refine ⟨z * phase (-(ξ / a * b)), by simpa, fun x => U (a * x + b) * phase (-(ξ / a * b)) / a, C / |a|, fun x => ⟨?_, ?_⟩⟩
  · simpa using div_le_div_of_nonneg_right (k _).1 (abs_nonneg a)
  · refine ((((k _).2.scomp x ((hasDerivAt_const_mul a).add_const b)).mul_const _).div_const _).congr_deriv ?_
    rw [div_eq_iff (by simpa), Complex.real_smul]; beta_reduce
    rw [show ξ * x = ξ / a * (a * x + b) + -(ξ / a * b) by field_simp; ring, phase_add]; ring

end CoeffLe

theorem eq_of_coeff_eq_zero (c : Continuous u) (p : Periodic u 1) (h : ∀ n : ℤ, n ≠ 0 → ∫ x in 0..1, u x * phase (n * x) = 0) (x) :
    u x = u 0 := by
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨p.lift, continuous_coinduced_dom.2 c⟩
  have z n (e : n ≠ 0) : fourierCoeff f n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, ← h (-n) (by simpa), zero_add, div_one, one_smul]
    congr! 2 with x
    rw [smul_eq_mul, mul_comm, fourier_coe_apply, phase]; congr 2; push_cast; ring
  have k (x : ℝ) : u x = fourierCoeff f 0 :=
    ((has_pointwise_sum_fourier_series_of_summable (hasSum_single 0 z).summable x).unique
      (hasSum_single 0 fun n e => by rw [z n e, zero_smul])).trans (by simp)
  rw [k, k]

end Maass.Automorphic.Gap
