import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

noncomputable section
namespace RankTwoForms.Heights.Exponents
open MeasureTheory Set

class IsLaw (μ : Measure ℝ) : Prop extends IsFiniteMeasure μ where
  le_one : μ.real univ ≤ 1
  nonneg : ∀ᵐ e ∂μ, 0 ≤ e

variable {μ ν : Measure ℝ} {a b c s t δ η η' : ℝ}

def gap (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ e, max (t - e) 0 ∂μ

theorem gap_nonneg : 0 ≤ gap μ t := integral_nonneg fun _ => le_max_right ..

def bump (x : ℝ) : ℝ := max (1 - x ^ 2) 0

@[fun_prop] theorem continuous_bump : Continuous bump := by unfold bump; fun_prop

theorem bump_mem (x) : bump x ∈ Icc 0 1 := ⟨le_max_right .., max_le (by nlinarith) zero_le_one⟩

theorem integrable_bump [IsFiniteMeasure μ] {f : ℝ → ℝ} (h : Continuous f := by fun_prop) : Integrable (fun e => bump (f e)) μ :=
  .of_mem_Icc 0 1 (by fun_prop) (.of_forall fun _ => bump_mem _)

theorem bump_le (x y : ℝ) (h : x ≤ y) : bump x ≤ bump y + 2 * (y - x) := by
  have a := le_max_left (1 - y ^ 2) 0; have b := le_max_right (1 - y ^ 2) 0
  refine max_le ?_ (by unfold bump; linarith)
  obtain c | c := le_total y 1 <;> unfold bump <;> nlinarith [sq_nonneg (1 - x)]

theorem exists_slope (x : ℝ) : ∃ k, |k| ≤ 2 ∧ ∀ y, bump x + k * y - y ^ 2 ≤ bump (x + y) := by
  obtain h | h := le_total (x ^ 2) 1
  · refine ⟨-2 * x, abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun y => le_max_of_le_left ?_⟩
    rw [bump, max_eq_left (by linarith)]; linarith
  · refine ⟨0, by simp, fun y => le_max_of_le_right ?_⟩
    rw [bump, max_eq_right (by linarith)]; nlinarith

def Tight (μ : Measure ℝ) (a δ η : ℝ) : Prop := ∀ x, bump x - η ≤ ∫ e, bump (x + (e - a) / δ) ∂μ

theorem Tight.mono (h : Tight μ a δ η) (l : η ≤ η') : Tight μ a δ η' := fun x => by linarith [h x]

variable [m : IsLaw μ]

theorem integrable_gap (t : ℝ) : Integrable (fun e => max (t - e) 0) μ :=
  .of_mem_Icc 0 (max t 0) (by fun_prop) (m.nonneg.mono fun _ _ => ⟨le_max_right .., by gcongr; linarith⟩)

theorem integral_le_const {f : ℝ → ℝ} (i : Integrable f μ) (p : 0 ≤ c) (h : ∀ e ≥ 0, f e ≤ c) : ∫ e, f e ∂μ ≤ c :=
  (integral_mono_ae i (integrable_const c) (m.nonneg.mono h)).trans (by simpa using mul_le_of_le_one_left p m.le_one)

variable (μ) in
theorem gap_le (t) : gap μ t ≤ max t 0 := integral_le_const (integrable_gap t) (le_max_right ..) (by grind)

variable (μ) in
theorem gap_sub_le (t s) : gap μ t - gap μ s ≤ max (t - s) 0 :=
  (integral_sub (integrable_gap t) (integrable_gap s)).symm.trans_le
    (integral_le_const ((integrable_gap t).sub (integrable_gap s)) (le_max_right ..) (by grind))

theorem Tight.nonneg (h : Tight μ a δ η) : 0 ≤ η := by
  simpa [bump] using (h 0).trans (integral_le_const integrable_bump zero_le_one fun _ _ => (bump_mem _).2)

theorem Tight.near (h : Tight μ a δ η) (b) : Tight μ b δ (η + 2 * |(a - b) / δ|) := fun x => by
  have k (x y) : bump x - bump y ≤ 2 * |y - x| := by
    have := bump_le x y; have := bump_le (-x) (-y); simp only [bump, neg_sq] at *; grind
  have := integral_le_const (μ := μ) (c := 2 * |(a - b) / δ|) (Integrable.sub integrable_bump integrable_bump) (by positivity) fun e _ =>
    (k (x + (e - a) / δ) (x + (e - b) / δ)).trans_eq (by congr 2; ring)
  rw [integral_sub' integrable_bump integrable_bump] at this; linarith [h x]

theorem Tight.conv [IsLaw ν] (h : Tight μ a δ η) (k : Tight ν b δ η') : Tight (μ ∗ ν) (a + b) δ (η + η') := fun x => by
  have i : Integrable (fun e => bump (x + (e - (a + b)) / δ)) (μ ∗ ν) := integrable_bump
  have j : Integrable (fun p : ℝ × ℝ => bump (x + (p.1 + p.2 - (a + b)) / δ)) (μ.prod ν) :=
    .of_mem_Icc 0 1 (by fun_prop) (.of_forall fun _ => bump_mem _)
  rw [integral_conv i]
  refine le_trans ?_ (integral_mono (f := fun e => bump (x + (e - a) / δ) - η') (Integrable.sub integrable_bump (integrable_const _))
    j.integral_prod_left fun e => (k _).trans_eq (by congr! 3; ring))
  rw [integral_sub integrable_bump (integrable_const _)]
  linarith [h x, integral_le_const (μ := μ) (integrable_const η') k.nonneg (by simp)]

theorem tight_of_gap (p : 0 < c) (l : c ≤ δ) (h : a ∈ Icc 0 c) :
    Tight μ a δ ((c / δ) ^ 2 + 2 / c * (|c - gap μ c - a| + (c + gap μ c - gap μ (2 * c)))) := fun x => by
  have d := p.trans_le l
  obtain ⟨k, small, slope⟩ := exists_slope x
  have key (e) (z : 0 ≤ e) : bump x + k / δ * (c - a) - (c / δ) ^ 2 - 2 + (2 / c * max (2 * c - e) 0 - (k / δ + 2 / c) * max (c - e) 0) ≤
      bump (x + (e - a) / δ) := by
    have u := slope ((c - max (c - e) 0 - a) / δ)
    have v : ((c - max (c - e) 0 - a) / δ) ^ 2 ≤ (c / δ) ^ 2 := by rw [div_pow, div_pow]; gcongr ?_ / _; apply sq_le_sq' <;> grind
    have w : bump (x + (c - max (c - e) 0 - a) / δ) - 2 / c * (c + max (c - e) 0 - max (2 * c - e) 0) ≤ bump (x + (e - a) / δ) := by
      obtain n | n := le_total e c
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; rfl
      obtain o | o := le_total e (2 * c)
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        have : (e - c) / δ ≤ (e - c) / c := by gcongr
        linear_combination bump_le (x + (c - 0 - a) / δ) (x + (e - a) / δ) (by gcongr; linarith) + 2 * this
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero, sub_zero, div_mul_cancel₀ _ p.ne']
        linarith [(bump_mem (x + (c - a) / δ)).2, (bump_mem (x + (e - a) / δ)).1]
    linear_combination u + v + w + div_mul_cancel₀ 2 p.ne'
  have neg : bump x + k / δ * (c - a) - (c / δ) ^ 2 - 2 ≤ 0 := by
    have v : ((c - a) / δ) ^ 2 ≤ (c / δ) ^ 2 := by rw [div_pow, div_pow]; gcongr ?_ / _; apply sq_le_sq' <;> grind
    linear_combination slope ((c - a) / δ) + v + (bump_mem (x + (c - a) / δ)).2
  have i := (integrable_gap (μ := μ) (2 * c)).const_mul (2 / c); have j := (integrable_gap (μ := μ) c).const_mul (k / δ + 2 / c)
  refine le_trans ?_ (integral_mono_ae ((integrable_const _).add (i.sub j)) integrable_bump (m.nonneg.mono key))
  rw [integral_add' (integrable_const _) (i.sub j), integral_sub' i j, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, ← gap, ← gap]
  have : |k / δ * (c - gap μ c - a)| ≤ 2 / c * |c - gap μ c - a| := by rw [abs_mul, abs_div, abs_of_pos d]; gcongr
  linear_combination (abs_le.1 this).1 + mul_le_mul_of_nonpos_right m.le_one neg - div_mul_cancel₀ 2 p.ne'

theorem Tight.le_real (h : Tight μ a δ η) (p : 0 < δ) : 1 - η ≤ μ.real (Ioc (a - δ) (a + δ)) := by
  rw [← integral_indicator_one measurableSet_Ioc]
  refine le_trans (by simp [bump]) ((h 0).trans (integral_mono integrable_bump ((integrable_const _).indicator measurableSet_Ioc) fun e => ?_))
  by_cases n : e ∈ Ioc (a - δ) (a + δ)
  · simpa only [indicator_of_mem n, Pi.one_apply] using (bump_mem _).2
  · rw [indicator_of_notMem n]
    refine max_le ?_ le_rfl
    rw [zero_add, sub_nonpos, div_pow, one_le_div (by positivity), sq_le_sq]; grind

theorem Tight.le_sub (h : Tight μ a δ η) (p : 0 < δ) : 1 - η ≤ μ.real (Iic (a + δ)) - μ.real (Iic (a - δ)) := by
  rw [← measureReal_sdiff (Iic_subset_Iic.2 (by linarith)) measurableSet_Iic, Iic_sdiff_Iic]; exact h.le_real p

theorem Tight.gap (h : Tight μ a δ η) (p : 0 < δ) (z : 0 ≤ a) (l : max s 0 ≤ c) : |gap μ s - max (s - a) 0| ≤ δ + c * η := by
  have i (k : ℝ) : Integrable ((Ioc (a - δ) (a + δ)).indicator fun _ => k) μ := (integrable_const _).indicator measurableSet_Ioc
  have lo := integral_mono ((i (max (s - a) 0)).sub (integrable_const δ)) (integrable_gap s) fun e => by
    simp only [Pi.sub_apply, indicator_apply]; grind
  have hi := integral_le_const (c := max (s - a) 0 + δ + c) ((integrable_gap s).add (i c)) (by grind) fun e _ => by
    simp only [Pi.add_apply, indicator_apply]; grind
  rw [integral_sub' (i _) (integrable_const _)] at lo
  rw [integral_add' (integrable_gap s) (i _)] at hi
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, ← Exponents.gap] at lo hi
  have := h.le_real p; have := h.nonneg; have : max (s - a) 0 ≤ c := by grind
  have := le_max_right (s - a) 0
  rw [abs_le]; constructor <;> nlinarith [integral_le_const (μ := μ) (integrable_const δ) p.le (by simp)]

end RankTwoForms.Heights.Exponents
