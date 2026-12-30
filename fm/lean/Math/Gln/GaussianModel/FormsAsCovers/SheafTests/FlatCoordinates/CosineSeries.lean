import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Real Set MeasureTheory
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {δ : ℝ} {m : (ι → ℤ) → ℝ} {Q : (ι → ℝ) → ℝ}

def int : (ι → ℤ) →+ ι → ℝ := (Int.castAddHom ℝ).compLeft ι

omit [Fintype ι] in
theorem int_apply (t : ι → ℤ) (i) : int t i = t i := rfl

theorem one_le_int {t : ι → ℤ} (h : t ≠ 0) : 1 ≤ ‖int t‖ :=
  let ⟨i, n⟩ := Function.ne_iff.1 h
  le_trans (by rw [int_apply, norm_eq_abs]; exact mod_cast Int.one_le_abs n) (norm_le_pi_norm _ i)

variable (ι) in
def cube : Set (ι → ℝ) := Metric.closedBall 0 2⁻¹

theorem isCompact_cube : IsCompact (cube ι) := isCompact_closedBall ..

@[simp] theorem volume_cube : volume (cube ι) = 1 := by rw [cube, Real.volume_pi_closedBall _ (by norm_num)]; simp

theorem integrable_cube {f : (ι → ℝ) → ℝ} (h : Continuous f := by fun_prop) : Integrable f (volume.restrict (cube ι)) :=
  h.continuousOn.integrableOn_compact isCompact_cube

theorem integral_const_cube (c : ℝ) : ∫ _ in cube ι, c = c := by simp [Measure.real]

def kern (x : ι → ℝ) : ℝ := ∏ i, sinc (π * x i)

theorem integral_cos_cube (θ) (x : ι → ℝ) : ∫ s in cube ι, cos (2 * π * s ⬝ᵥ x + θ) = kern x * cos θ := by
  have a (u : ℝ) : ∫ s in Metric.closedBall (0 : ℝ) 2⁻¹, Complex.exp ((2 * u * s : ℝ) * .I) = sinc u := by
    rw [closedBall_eq_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    obtain rfl | n := eq_or_ne u 0
    · norm_num
    rw [intervalIntegral.integral_comp_mul_left (fun s : ℝ => Complex.exp (s * .I)) (by positivity), show 2 * u * (0 - 2⁻¹) = -u by ring,
      show 2 * u * (0 + 2⁻¹) = u by ring, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    norm_cast; field_simp
  have b : ∫ s in cube ι, Complex.exp ((2 * π * s ⬝ᵥ x + θ : ℝ) * .I) = kern x * Complex.exp (θ * .I) := by
    simp only [kern, Complex.ofReal_prod, ← a]
    rw [← integral_fintype_prod_eq_prod, ← integral_mul_const, ← Measure.restrict_pi_pi, cube, closedBall_pi _ (by norm_num)]
    congr 1 with s
    simp only [← Complex.exp_sum, ← Complex.exp_add, dotProduct]
    push_cast
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 3 with i; ring
  have := congrArg RCLike.re b
  rw [← integral_re] at this
  · simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] using this
  · exact ContinuousOn.integrableOn_compact isCompact_cube (by fun_prop)

theorem kern_le (h : x ≠ 0) : ∃ i, |kern x| * (π * ‖x‖) ≤ |sin (π * x i)| := by
  classical
  have : Nonempty ι := (Function.ne_iff.1 h).nonempty
  obtain ⟨i, hi⟩ := Finite.exists_max (|x ·|)
  have a : |kern x| ≤ |sinc (π * x i)| := by
    rw [kern, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_sinc_le_one _)
  refine ⟨i, ?_⟩
  grw [a, (pi_norm_le_iff_of_nonneg (x := x) (abs_nonneg _)).2 hi]
  obtain e | n := eq_or_ne (x i) 0
  · simp [e]
  · rw [sinc_of_ne_zero (by positivity), abs_div, abs_mul, abs_of_pos pi_pos, div_mul_cancel₀ _ (by positivity)]

theorem abs_sin_sub_int (u : ℝ) (k : ℤ) : |sin (π * (u - k))| = |sin (π * u)| := by
  rw [mul_sub, mul_comm π k, sin_sub_int_mul_pi]; simp

def dev (x : ι → ℝ) : ℝ := ∑ i, sin (π * x i) ^ 2

theorem dev_sub_int_eq (x) (t : ι → ℤ) : dev (x - int t) = dev x :=
  Finset.sum_congr rfl fun _ _ => (sq_eq_sq_iff_abs_eq_abs ..).2 (abs_sin_sub_int ..)

theorem kern_far (h : 2⁻¹ ≤ ‖x‖) : kern x ^ 2 ≤ dev x := by
  obtain ⟨i, l⟩ := kern_le (norm_pos_iff.1 (h.trans_lt' (by norm_num)))
  exact (sq_le_sq.2 ((le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [two_le_pi])).trans l)).trans
    (Finset.single_le_sum (f := fun i => sin (π * x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem kern_near (h : ‖x‖ < 2⁻¹) : |kern x ^ 2 - 1| ≤ dev x := by
  have a {u : ℝ} (l : |u| < π / 2) : cos u ^ 2 ≤ sinc u ^ 2 := by
    wlog p : 0 ≤ u
    · simpa using this h (u := -u) (by simpa) (by linarith)
    obtain rfl | p := p.eq_or_lt
    · simp
    have c := cos_pos_of_mem_Ioo (abs_lt.1 l)
    gcongr
    rw [sinc_of_ne_zero p.ne', le_div_comm₀ c p, ← tan_eq_sin_div_cos]
    exact le_tan p.le (lt_of_abs_lt l)
  rw [kern, dev, ← Finset.prod_pow]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    have b := a (u := π * x i) (by rw [abs_mul, abs_of_pos pi_pos]; exact mul_lt_mul_of_pos_left ((norm_le_pi_norm x i).trans_lt h) pi_pos)
    have c := (sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one (π * x i))
    rw [Finset.prod_cons, Finset.sum_cons]
    rw [abs_le] at ih ⊢
    constructor <;> nlinarith [sin_sq_add_cos_sq (π * x i), sq_nonneg (sinc (π * x i)), sq_nonneg (sin (π * x i))]

def two (s : ι ⊕ ι → ℝ) : ι → ℝ := fun i => s (.inl i) + s (.inr i)

omit [Fintype ι] in
@[fun_prop] theorem continuous_two : Continuous (two (ι := ι)) := by unfold two; fun_prop

theorem norm_two_le {s} (h : s ∈ cube (ι ⊕ ι)) : ‖two s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
  grw [two, norm_add_le, norm_le_pi_norm s, norm_le_pi_norm s, mem_closedBall_zero_iff.1 h]; norm_num

theorem integral_cos_two (x : ι → ℝ) : ∫ s in cube _, cos (2 * π * two s ⬝ᵥ x) = kern x ^ 2 := by
  simpa [dotProduct, two, add_mul, Finset.sum_add_distrib, kern, sq] using integral_cos_cube 0 (Sum.elim x x)

structure IsSeries (δ : ℝ) (m : (ι → ℤ) → ℝ) (Q : (ι → ℝ) → ℝ) : Prop where
  nonneg (l) : 0 ≤ m l
  summable : Summable m
  eq : ∃ x : (ι → ℤ) → ι → ℝ, (∀ l, ‖x l - int l‖ ≤ δ * ‖int l‖) ∧ ∀ s, HasSum (fun l => m l * (1 - cos (2 * π * s ⬝ᵥ x l))) (Q s)

namespace IsSeries
variable (h : IsSeries δ m Q)
include h

theorem term_le (l θ) : ‖m l * (1 - cos θ)‖ ≤ m l * 2 := by
  rw [norm_mul, norm_of_nonneg (h.nonneg l)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [cos_le_one θ], by linarith [neg_one_le_cos θ]⟩) (h.nonneg l)

theorem continuous : Continuous Q :=
  let ⟨_, _, e⟩ := h.eq
  (continuous_tsum (fun _ => by fun_prop) (h.summable.mul_right 2) fun l _ => h.term_le l _).congr fun s => (e s).tsum_eq

theorem hasSum {x : (ι → ℤ) → ι → ℝ} (e : ∀ s, HasSum (fun l => m l * (1 - cos (2 * π * s ⬝ᵥ x l))) (Q s)) (k : (κ → ℝ) → ι → ℝ)
    (θ : (κ → ℝ) → ℝ) (hk : Continuous k := by fun_prop) (hθ : Continuous θ := by fun_prop) :
    HasSum (fun l => m l * ∫ s in cube κ, (1 - cos (2 * π * k s ⬝ᵥ x l)) * cos (θ s)) (∫ s in cube κ, Q (k s) * cos (θ s)) := by
  simp only [← integral_const_mul, ← mul_assoc]
  exact hasSum_integral_of_dominated_convergence (fun l _ => m l * 2) (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun l => .of_forall fun s => (norm_mul_le_of_le (h.term_le ..) (abs_cos_le_one _)).trans (mul_one _).le)
    (.of_forall fun _ => h.summable.mul_right 2) (integrable_cube continuous_const) (.of_forall fun _ => (e _).mul_right _)

theorem first (d₀ : 0 ≤ δ) (d : δ ≤ 2⁻¹) (v) : |(∫ s in cube ι, Q (s + v)) - ∫ s in cube ι, Q s| ≤ 2 * δ * Q v := by
  obtain ⟨x, a, e⟩ := h.eq
  have b (v) : HasSum (fun l => m l * (1 - kern (x l) * cos (2 * π * v ⬝ᵥ x l))) (∫ s in cube ι, Q (s + v)) := by
    have := h.hasSum e (· + v) fun _ => 0
    simp only [cos_zero, mul_one, add_dotProduct, mul_add] at this
    exact this.congr_fun fun l => by rw [integral_sub integrable_cube integrable_cube, integral_const_cube, integral_cos_cube]
  have := (b v).sub (b 0)
  simp only [add_zero, zero_dotProduct, mul_zero, cos_zero] at this
  refine this.norm_le_of_bounded ((e v).mul_left _) fun l => ?_
  obtain z | n := eq_or_ne (x l) 0
  · simp [z]
  obtain ⟨i, hi⟩ := kern_le n
  have c : ‖x l - int l‖ ≤ 2 * δ * ‖x l‖ := by nlinarith [a l, norm_nonneg (x l - int l), norm_le_insert (x l) (int l)]
  grw [← abs_sin_sub_int _ (l i), abs_sin_le_abs, abs_mul, abs_of_pos pi_pos, show |x l i - l i| ≤ _ from (norm_le_pi_norm _ i).trans c] at hi
  have k : |kern (x l)| ≤ 2 * δ := le_of_mul_le_mul_right (hi.trans (by linarith)) (by positivity)
  have p := mul_nonneg (h.nonneg l) (sub_nonneg.2 (cos_le_one (2 * π * v ⬝ᵥ x l)))
  rw [abs_le] at k
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem second [DecidableEq ι] {k : ι → ℤ} (n : k ≠ 0) (d₀ : 0 ≤ δ) (d : δ * ‖int k‖ ≤ 4⁻¹) :
    |m k + m (-k) + 2 * ∫ s in cube _, Q (two s) * cos (2 * π * two s ⬝ᵥ int k)| ≤ ∑ i, Q (Pi.single i 1) := by
  obtain ⟨x, a, e⟩ := h.eq
  have o := one_le_int n
  have z : kern (int k) ^ 2 = 0 := le_antisymm ((kern_far (by linarith)).trans (by rw [← dev_sub_int_eq _ k]; simp [dev])) (sq_nonneg _)
  have b (l) : 2 * ∫ s in cube _, (1 - cos (2 * π * two s ⬝ᵥ x l)) * cos (2 * π * two s ⬝ᵥ int k) =
      2 * kern (int k) ^ 2 - kern (x l - int k) ^ 2 - kern (x l - int (-k)) ^ 2 := by
    simp only [← integral_cos_two, ← integral_const_mul]
    rw [← integral_sub integrable_cube integrable_cube, ← integral_sub integrable_cube integrable_cube]
    simp only [map_neg, dotProduct_sub, mul_sub, cos_sub, dotProduct_neg, mul_neg, cos_neg, sin_neg]
    congr 1 with s; ring
  have c (j l) (q : ‖int j‖ = ‖int k‖) : |m l * kern (x l - int j) ^ 2 - if l = j then m j else 0| ≤ m l * dev (x l) := by
    rw [← dev_sub_int_eq _ j]
    split_ifs with r
    · subst r
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (h.nonneg l)]
      exact mul_le_mul_of_nonneg_left (kern_near (by linarith [q ▸ a l])) (h.nonneg l)
    · have u := one_le_int (sub_ne_zero.2 r)
      rw [map_sub] at u
      rw [sub_zero, abs_of_nonneg (mul_nonneg (h.nonneg l) (sq_nonneg _))]
      have v := norm_sub_le (x l - int j) (x l - int l)
      rw [sub_sub_sub_cancel_left] at v
      have w : δ ≤ 4⁻¹ := by nlinarith
      exact mul_le_mul_of_nonneg_left (kern_far (by nlinarith [a l, q ▸ norm_le_insert' (int l) (int j)])) (h.nonneg l)
  refine (((hasSum_ite_eq k (m k)).add (hasSum_ite_eq (-k) (m (-k)))).add
    ((h.hasSum e two fun s => 2 * π * two s ⬝ᵥ int k).mul_left 2)).norm_le_of_bounded (hasSum_sum fun i _ => e _) fun l => ?_
  have f : ∑ i, m l * (1 - cos (2 * π * Pi.single i 1 ⬝ᵥ x l)) = m l * (2 * dev (x l)) := by
    simp only [dev, Finset.mul_sum, single_dotProduct, one_mul, mul_assoc (2 : ℝ), cos_two_mul, cos_sq']
    congr 1 with i; ring
  have c₁ := abs_le.1 (c k l rfl)
  have c₂ := abs_le.1 (c (-k) l (by simp))
  rw [mul_left_comm 2, b, z, f]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IsSeries
end FormsAsCovers.Tests.Flat
