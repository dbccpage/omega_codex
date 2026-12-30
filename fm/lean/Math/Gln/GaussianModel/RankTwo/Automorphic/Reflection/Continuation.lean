import Gln.GaussianModel.RankTwo.Automorphic.Defs

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset Filter MeasureTheory Asymptotics
open Complex (exp)
variable {F : Type} [Field F] [NumberField F] {e : Ideal (𝓞 F) → ℂ} {𝔫 𝔪 : Ideal (𝓞 F)} {u h : ℝ}

def lg (𝔫 : Ideal (𝓞 F)) : ℝ := Real.log 𝔫.absNorm

theorem one_le_norm (n : 𝔫 ≠ ⊥) : (1 : ℝ) ≤ 𝔫.absNorm := mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 n)
theorem norm_pos (n : 𝔫 ≠ ⊥) : (0 : ℝ) < 𝔫.absNorm := one_pos.trans_le (one_le_norm n)
theorem logAbsNorm_nonneg (𝔫 : Ideal (𝓞 F)) : 0 ≤ lg 𝔫 := Real.log_natCast_nonneg _
theorem exp_logAbsNorm (n : 𝔫 ≠ ⊥) : (lg 𝔫).exp = 𝔫.absNorm := Real.exp_log (norm_pos n)
theorem logAbsNorm_mul (n : 𝔫 ≠ ⊥) (m : 𝔪 ≠ ⊥) : lg (𝔫 * 𝔪) = lg 𝔫 + lg 𝔪 := by
  rw [lg, map_mul, Nat.cast_mul, Real.log_mul (norm_pos n).ne' (norm_pos m).ne']; rfl

theorem mem_exp : 𝔫 ∈ ideals F u.exp ↔ 𝔫 ≠ ⊥ ∧ lg 𝔫 ≤ u :=
  mem_ideals.trans (and_congr_right fun n => (Real.log_le_iff_le_exp (norm_pos n)).symm)

variable (F) in
def block (u h : ℝ) : Finset (Ideal (𝓞 F)) := {𝔫 ∈ ideals F (u + h).exp | u < lg 𝔫}

theorem mem_block : 𝔫 ∈ block F u h ↔ 𝔫 ≠ ⊥ ∧ lg 𝔫 ≤ u + h ∧ u < lg 𝔫 := by rw [block, mem_filter, mem_exp, and_assoc]

def piece (e : Ideal (𝓞 F) → ℂ) (u : ℝ) (w : ℂ) : ℂ := ∑ 𝔫 ∈ block F u 1, e 𝔫 * exp (-w * (lg 𝔫 - u : ℝ))

theorem piece_eq (e : Ideal (𝓞 F) → ℂ) (u w) : IntervalIntegrable (fun h : ℝ => w * exp (-w * h) * ∑ 𝔫 ∈ block F u h, e 𝔫) volume 0 1 ∧
    piece e u w = exp (-w) * ∑ 𝔫 ∈ block F u 1, e 𝔫 + ∫ h : ℝ in 0..1, w * exp (-w * h) * ∑ 𝔫 ∈ block F u h, e 𝔫 := by
  have eq : Set.EqOn (fun h : ℝ => w * exp (-w * h) * ∑ 𝔫 ∈ block F u h, e 𝔫)
      (fun h => ∑ 𝔫 ∈ block F u 1, (Set.Ici (lg 𝔫 - u)).indicator (fun h : ℝ => w * exp (-w * h) * e 𝔫) h) (.Ioc 0 1) := fun h m => by
    simp only [Set.indicator_apply, ← sum_filter, mul_sum]; congr 1; ext; simp only [mem_filter, mem_block]; grind
  have i (𝔫) (_ : 𝔫 ∈ block F u 1) : IntegrableOn ((Set.Ici (lg 𝔫 - u)).indicator fun h : ℝ => w * exp (-w * h) * e 𝔫) (.Ioc 0 1) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ici
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (.congr_fun (integrable_finsetSum _ i) eq.symm measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc eq, integral_finsetSum _ i, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun 𝔫 m => ?_
  rw [mem_block] at m
  rw [setIntegral_indicator measurableSet_Ici, show Set.Ioc 0 1 ∩ .Ici (lg 𝔫 - u) = .Icc (lg 𝔫 - u) 1 by grind, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [m.2.1]), intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  obtain rfl | n := eq_or_ne w 0
  · simp
  rw [integral_exp_mul_complex (neg_ne_zero.2 n)]; push_cast; field_simp; ring

theorem hasSum_piece {w : ℂ} (z : e ⊥ = 0) (s : Summable fun 𝔫 => e 𝔫 * exp (-w * lg 𝔫)) (n : u < 0) :
    HasSum (fun j : ℕ => exp (-w * j) * piece e (u + j) w) (exp (w * u) * ∑' 𝔫, e 𝔫 * exp (-w * lg 𝔫)) := by
  refine ((s.hasSum.tsum_fiberwise fun 𝔫 => ⌈lg 𝔫 - u⌉₊ - 1).mul_left _).congr_fun fun j => ?_
  have iff (𝔫 : Ideal (𝓞 F)) : ⌈lg 𝔫 - u⌉₊ - 1 = j ↔ lg 𝔫 ≤ u + j + 1 ∧ u + j < lg 𝔫 := by
    rw [Nat.sub_eq_iff_eq_add (Nat.ceil_pos.2 (by linarith [logAbsNorm_nonneg 𝔫])), Nat.ceil_eq_iff j.succ_ne_zero]; simp; grind
  rw [_root_.tsum_subtype _ fun 𝔫 => e 𝔫 * exp (-w * lg 𝔫), tsum_eq_sum (s := block F (u + j) 1), piece, mul_sum, mul_sum]
  · refine sum_congr rfl fun 𝔫 m => ?_
    rw [Set.indicator_of_mem (by exact (iff 𝔫).2 (mem_block.1 m).2)]
    simp only [mul_left_comm _ (e 𝔫), ← Complex.exp_add]; push_cast; ring_nf
  · refine fun 𝔫 m => Set.indicator_apply_eq_zero.2 fun k => ?_
    rw [show 𝔫 = ⊥ from not_not.1 fun n => m (mem_block.2 ⟨n, (iff 𝔫).1 k⟩), z, zero_mul]

theorem continues {a b : ℂ} {y δ : ℝ} (z : e ⊥ = 0) (s : ∀ w : ℂ, 0 < w.re → Summable fun 𝔫 => e 𝔫 * exp (-w * lg 𝔫)) (p : 0 < δ)
    (small : ∀ᶠ u in atTop, ∀ h ∈ Set.Icc 0 1, ‖a * ∑ 𝔫 ∈ block F u h, e 𝔫 - b * ∑ 𝔫 ∈ block F (u + y) h, e 𝔫‖ ≤ (-δ * u).exp) :
    Continues fun s => (a - b * exp ((s - 1) * y)) * ∑' 𝔫, e 𝔫 * exp (-(s - 1) * lg 𝔫) := by
  obtain ⟨u, n, n'⟩ := ((eventually_lt_atBot 0).and (eventually_lt_atBot (-y))).exists
  let f (j : ℕ) (w : ℂ) := exp (-w * j) * (a * piece e (u + j) w - b * piece e (u + j + y) w)
  have diff (w : ℂ) (l : -(δ / 2) < w.re) : DifferentiableAt ℂ (fun w => ∑' j, f j w) w := by
    have o : IsOpen ({z : ℂ | -(δ / 2) < z.re} ∩ {z | ‖z‖ < ‖w‖ + 1}) := by apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
    refine (TendstoLocallyUniformlyOn.differentiableOn (tendstoUniformlyOn_tsum_of_cofinite_eventually
      ((Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (half_pos p))).mul_left ((‖w‖ + 2) * (δ / 2 - δ * u).exp)) ?_).tendstoLocallyUniformlyOn
      (.of_forall fun _ => by unfold f piece; fun_prop) o).differentiableAt (o.mem_nhds ⟨l, by simp⟩)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(tendsto_atTop_add_const_left _ u tendsto_natCast_atTop_atTop).eventually small] with j k z ⟨(l : -(δ / 2) < z.re), (r : ‖z‖ < ‖w‖ + 1)⟩
    have le {h : ℝ} (q : 0 ≤ h) : ‖exp (-z * h)‖ ≤ (δ / 2 * h).exp := by simp [Complex.norm_exp]; nlinarith
    have i := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := (‖w‖ + 1) * (δ / 2 * 1).exp * (-δ * (u + j)).exp)
      (f := fun h : ℝ => a * (z * exp (-z * h) * ∑ 𝔫 ∈ block F (u + j) h, e 𝔫) - b * (z * exp (-z * h) * ∑ 𝔫 ∈ block F (u + j + y) h, e 𝔫)) fun h m => by
        rw [Set.uIoc_of_le zero_le_one] at m
        grw [mul_left_comm a, mul_left_comm b, ← mul_sub, norm_mul, norm_mul, k h ⟨m.1.le, m.2⟩, le m.1.le, r, m.2]
    rw [intervalIntegral.integral_sub ((piece_eq ..).1.const_mul _) ((piece_eq ..).1.const_mul _)] at i
    simp only [intervalIntegral.integral_const_mul] at i
    have (c x x' v v' : ℂ) : a * (c * x + v) - b * (c * x' + v') = c * (a * x - b * x') + (a * v - b * v') := by ring
    have l₁ := le zero_le_one
    have l₂ := le j.cast_nonneg
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_natCast] at l₁ l₂
    grw [norm_mul, (piece_eq ..).2, (piece_eq ..).2, this, norm_add_le, i, norm_mul, k 1 (by simp), l₁, l₂]
    rw [mul_assoc (‖w‖ + 2), ← Real.exp_add (δ / 2 - δ * u), show δ / 2 - δ * u + j * -(δ / 2) = δ / 2 * j + δ / 2 + -δ * (u + j) by ring]
    simp only [Real.exp_add, mul_one, sub_zero, abs_one]; linarith
  refine ⟨1 - δ / 2, by linarith, fun s => exp (-((s - 1) * u)) * ∑' j, f j (s - 1), fun s (l : 1 - δ / 2 < s.re) => DifferentiableAt.differentiableWithinAt
    (.mul (by fun_prop) (DifferentiableAt.comp s (diff (s - 1) (by simp; linarith)) (f := (· - 1)) (by fun_prop))), fun w l => ?_⟩
  have s := s (w - 1) (by simpa)
  have := (((hasSum_piece z s n).mul_left a).sub ((hasSum_piece z s (u := u + y) (by linarith)).mul_left b)).congr_fun
    (g := (f · (w - 1))) fun j => by simp only [f, add_right_comm u y]; ring
  simp only [this.tsum_eq, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.exp_neg]; field_simp

end Automorphic.Reflection
