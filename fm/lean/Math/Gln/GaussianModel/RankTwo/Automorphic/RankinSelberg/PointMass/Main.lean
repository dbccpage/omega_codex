import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.HighOrderKernel
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.ArchimedeanPairing
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.MellinDifferences

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : Finset (Place F)} {a b : Idele F} {H : GA F → ℂ} {C : ℕ → ℝ} {x : mixedSpace F} {h k : 𝓢(mixedSpace F, ℂ)} {r : ℝ}
  {χ : Class F →ₜ* Circle} {s : ℂ}

def nearOne (x : mixedSpace F) : (mixedSpace F)ˣ := .oneSub (-((max 1 (2 * ‖x‖))⁻¹ • x)) <| by
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_one₀ (by positivity)]
  exact lt_max_iff.2 ((lt_or_ge ‖x‖ 1).imp_right fun l => lt_two_mul_self (one_pos.trans_le l))

theorem nearOne_val (l : ‖x‖ ≤ 1 / 2) : (nearOne x).1 = 1 + x := by simp [nearOne, Units.val_oneSub, show 2 * ‖x‖ ≤ 1 by linarith]

@[fun_prop] theorem continuous_nearOne : Continuous (nearOne (F := F)) := Units.isOpenEmbedding_val.continuous_iff.2 <| by
  simp only [Function.comp_def, nearOne, Units.val_oneSub]; fun_prop (disch := intro; positivity)

attribute [irreducible] nearOne

@[fun_prop] theorem continuous_nearClass : Continuous fun x : mixedSpace F => (archIdele (nearOne x) : Class F) :=
  QuotientGroup.continuous_mk.comp ((Continuous.units_map _ (continuous_withArch continuous_id continuous_const)).comp continuous_nearOne)

def turn (χ : Class F →ₜ* Circle) (s : ℂ) (x : mixedSpace F) : ℂ := power χ (s - 1) (archIdele (nearOne x)) ^ 2

@[fun_prop] theorem continuous_turn : Continuous (turn χ s) := ((continuous_power χ _).comp continuous_nearClass).pow 2

def opposite (H : GA F → ℂ) (χ : Class F →ₜ* Circle) (s : ℂ) (x : mixedSpace F) : ℂ := zeta H χ s (lowerGL (withArch x 0))

theorem Decays.continuous_opposite (d : Decays H C) (χ) (e : s.re = 4) : Continuous (opposite H χ s) :=
  (d.continuous_zeta χ (by linarith)).comp (by fun_prop)

theorem Large.shrink (l : Large S b) (m : ‖x‖ ≤ r) : ‖arch b⁻¹.1 * x‖ ≤ r := by grw [norm_mul_le, l.inv.1, one_mul, m]

theorem pairing_test (d : Decays H C) (o : Smooth H b C) (l : Large S b) (v : Within h r) (w : Within k (1 / 2)) (e : s.re = 4)
    (f : ∀ v, ev v a.1 = ev v b.1) : pairing H (test h k a b) χ s = double S χ s * ((double S 1 1)⁻¹ * ((covol F : ℂ)⁻¹ ^ 2 *
      ∫ x, k x * ∫ u, h u * (turn χ s (arch b⁻¹.1 * x) * opposite H χ s ((nearOne (arch b⁻¹.1 * x))⁻¹.1 * (arch a⁻¹.1 * u))))) := by
  have q (v) := (l.unit v).2
  have p (v) (n : v ∉ S) : ‖ev v a.1‖ = 1 := f v ▸ q v n
  have := d.continuous_opposite χ e
  rw [pairing_eq_primitive d (bruhat_test h k a b).1 (plain_test h k p q) e,
    ← integral_test v.compact w.compact p q (fun u x => turn χ s x * opposite H χ s ((nearOne x)⁻¹.1 * u)) (by fun_prop),
    inv_mul_cancel_left₀ (double_ne_zero 1 S le_rfl)]
  refine congrArg _ (setIntegral_congr_fun isClosed_primitive.measurableSet fun y m => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ?_))
  obtain ⟨⟨i, -⟩, j, z⟩ := of_test_ne_zero n
  have := l.shrink (w _ z)
  rw [← map_mul, b.inv_mul_cancel_left] at this
  exact zeta_primitive χ s d o l m (fun v => by simpa only [map_mul, f] using i v) j (by rw [nearOne_val this]; simp)

theorem differentiable_turn (w : Within k r) (c : mixedSpace F) : Differentiable ℂ fun s => ∫ x, k x * turn χ s (c * x) := by
  have := continuous_pos.comp (continuous_nearClass.comp (continuous_const_mul c))
  convert w.differentiable volume (z := fun x => turn χ 0 (c * x)) (by fun_prop) (Complex.continuous_ofReal.comp (this.const_mul (-2))) using 5
  simp only [turn, power_apply, mul_pow, mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, Function.comp]
  push_cast; ring_nf

theorem Slow.turn_le (o : Slow b χ s) (l : Large S b) (m : ‖x‖ ≤ 1 / 2) : ‖turn χ s (arch b⁻¹.1 * x) - 1‖ ≤ 1 / 2 := by
  have := o.near (archIdele (nearOne (arch b⁻¹.1 * x))) (by simp) ⟨by
    rw [map_mul, map_sub, arch_archIdele, nearOne_val (l.shrink m), map_one, add_sub_cancel_left, ← mul_assoc, ← map_mul, b.mul_inv, map_one, one_mul]
    linarith, fun v => by simp⟩
  grw [turn, show ∀ p : ℂ, p ^ 2 - 1 = (p - 1) ^ 2 + 2 * (p - 1) from fun _ => by ring, norm_add_le, norm_pow, norm_mul, this]
  norm_num

variable (F) in
theorem exists_inner (C : ℕ → ℝ) (N : ℕ) : ∃ (h : 𝓢(mixedSpace F, ℂ)) (r : ℝ), Within h r ∧ ∃ D ≥ 0, ∀ {H : GA F → ℂ} {b} (χ) {s : ℂ} {x t}, Decays H C →
    Smooth H b C → b⁻¹.1 ∈ cube F 1 → s.re = 4 → ‖x‖ ≤ 1 / 2 → 0 ≤ t →
      ‖(∫ u, h u * opposite H χ s ((nearOne x)⁻¹.1 * (arch (realIdele F (-t) * b)⁻¹.1 * u))) - zeta H χ s 1‖ ≤ D * Real.exp (-N * t) := by
  let n := Module.finrank ℚ F
  have n0 : (0 : ℝ) < n := mod_cast Module.finrank_pos
  obtain ⟨B, B0, bd⟩ := ((isCompact_closedBall (0 : mixedSpace F) (1 / 2)).image (f := fun x => (nearOne x)⁻¹.1) (by fun_prop)).isBounded.exists_pos_norm_le
  obtain ⟨ρ, ρ0, small⟩ := exists_pos_mul_lt one_pos ((2 * (N * n) : ℕ) * B)
  obtain ⟨D, D0, diff⟩ := exists_differences F C (N * n)
  obtain ⟨h, w, mean⟩ := exists_kernel (volume : Measure (mixedSpace F)) ρ0 (2 * (N * n))
  refine ⟨h, _, w, D * (B * ρ) ^ (N * n), by positivity, fun {H b} χ s x t d o m e l t0 => ?_⟩
  let c := Real.exp (-t / n) • (nearOne x)⁻¹.1
  have eq (u) : (nearOne x)⁻¹.1 * (arch (realIdele F (-t) * b)⁻¹.1 * u) = arch b⁻¹.1 * (c * u) := by
    simp only [realIdele_neg, mul_inv, inv_inv, Units.val_mul, map_mul, arch_realIdele, c, Algebra.smul_def, n]; ring
  have le : ‖c‖ ≤ Real.exp (-t / n) * B := by
    grw [norm_smul, bd _ ⟨x, mem_closedBall_zero_iff.2 l, rfl⟩, Real.norm_eq_abs, Real.abs_exp]
  clear_value c
  have := d.continuous_opposite χ e
  rw [show zeta H χ s 1 = opposite H χ s (arch b⁻¹.1 * (c * 0)) by
    rw [mul_zero, mul_zero, opposite, show withArch 0 (0 : Adele F) = 0 by apply Adele.ext <;> simp, lowerGL_zero]]
  simp only [eq]
  refine mean (z := fun u => opposite H χ s (arch b⁻¹.1 * (c * u))) (by fun_prop) fun u p => ?_
  replace le : ‖c * u‖ ≤ Real.exp (-t / n) * (B * ρ) := by grw [norm_mul_le, le, p, mul_assoc]
  have := diff χ (u := c * u) d o m e (by
    grw [le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 t0) n0.le)]; linarith)
  simp only [fwdDiff_iter_eq_sum_shift, zero_add, inv_mul_withArch, opposite, mul_smul_comm] at this ⊢
  grw [this, le, mul_pow, ← Real.exp_nat_mul, show ((N * n : ℕ) : ℝ) * (-t / n) = -N * t by push_cast; field_simp]
  exact le_of_eq (by ring)

variable (F) in
theorem exists_turn_le : ∃ B > 0, ∀ (χ : Class F →ₜ* Circle) {s : ℂ} {x}, s.re = 4 → ‖x‖ ≤ 1 / 2 → ‖turn χ s x‖ ≤ B := by
  obtain ⟨B, p, l⟩ := ((isCompact_closedBall (0 : mixedSpace F) (1 / 2)).image (f := turn 1 4) continuous_turn).isBounded.exists_pos_norm_le
  exact ⟨B, p, fun χ s x e m => by simpa [turn, norm_power, e] using l _ ⟨x, mem_closedBall_zero_iff.2 m, rfl⟩⟩

variable (F) in
theorem exists_mass (C : ℕ → ℝ) (N : ℕ) : ∃ (h k : 𝓢(mixedSpace F, ℂ)) (D : ℝ), ∀ {H : GA F → ℂ} {S b χ s₀}, Decays H C → Smooth H b C → Large S b →
    Slow b χ s₀ → ∃ κ : ℂ → ℂ, Differentiable ℂ κ ∧ 1 ≤ D * ‖κ s₀‖ ∧ ∀ t ≥ (0 : ℝ), ∀ s : ℂ, s.re = 4 →
      ‖pairing H (test h k (realIdele F (-t) * b) b) χ s - κ s * (double S χ s * zeta H χ s 1)‖ ≤ D * Real.exp (-N * t) := by
  obtain ⟨h, r, v, D, D0, inner⟩ := exists_inner F C N
  obtain ⟨k, w, mean⟩ := exists_average (volume : Measure (mixedSpace F)) one_half_pos
  obtain ⟨B, B0, bd⟩ := exists_turn_le F
  obtain ⟨L, dbl⟩ := exists_double_le F
  have L0 : 0 ≤ L := (norm_nonneg _).trans (dbl ∅ 1 1 le_rfl).1
  have c0 := covol_pos F
  refine ⟨h, k, max (2 * L * covol F ^ 2) (L ^ 2 * (covol F)⁻¹ ^ 2 * B * D), fun {H S b χ s₀} d o l slow =>
    ⟨fun s => (double S 1 1)⁻¹ * (covol F : ℂ)⁻¹ ^ 2 * ∫ x, k x * turn χ s (arch b⁻¹.1 * x), (differentiable_turn w _).const_mul _, ?_, fun t t0 s e => ?_⟩⟩
  all_goals have z0 := norm_pos_iff.2 (double_ne_zero (s := 1) 1 S le_rfl)
  · have := mean (z := fun x => turn χ s₀ (arch b⁻¹.1 * x)) (by fun_prop) fun x => slow.turn_le l
    rw [norm_sub_rev] at this
    replace := (norm_sub_norm_le ..).trans this
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg c0.le, norm_one] at this ⊢
    grw [← le_max_left, ← (dbl S 1 1 le_rfl).1]
    field_simp; linarith
  have := d.continuous_opposite χ e
  rw [pairing_test d o l v w e fun v => by simp]
  simp only [mul_left_comm (h _), integral_const_mul]
  have c := v.continuous volume (z := fun x u => opposite H χ s ((nearOne (arch b⁻¹.1 * x))⁻¹.1 * (arch (realIdele F (-t) * b)⁻¹.1 * u))) (by fun_prop)
  have c' : Continuous fun x => turn χ s (arch b⁻¹.1 * x) := by fun_prop
  have := mean (c := 0) (δ := B * (D * Real.exp (-N * t))) (c'.fun_mul (c.fun_sub (continuous_const (y := zeta H χ s 1)))) fun x m => by
    grw [sub_zero, norm_mul, bd χ e (l.shrink m), inner χ d o l.inv e (l.shrink m) t0]
  simp only [mul_sub, sub_zero] at this
  rw [integral_sub (w.integrable _ (c'.fun_mul c)) (w.integrable _ (c'.mul_const _))] at this
  simp only [← mul_assoc _ _ (zeta ..), integral_mul_const] at this
  rw [show ∀ a b c p q z : ℂ, a * (b * (c * p)) - b * c * q * (a * z) = a * b * c * (p - q * z) by intros; ring]
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg c0.le]
  grw [this, ← le_max_right, (dbl S χ s (by linarith)).1, (inv_le_iff_one_le_mul₀ z0).2 (dbl S 1 1 le_rfl).2]
  exact le_of_eq (by ring)

end Automorphic.Rankin
