import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExponentialTestFunction

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open Complex (I)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ContDiff
variable {f : ℝ → ℝ} {a : ℝ → ℂ} {d : ℝ} {r : ℂ} {n : ℝ → ℕ}

structure Obeys (a : ℝ → ℂ) (d : ℝ) (r : ℂ) (n : ℝ → ℕ) : Prop where
  measurable : Measurable a
  bound (ξ : ℝ) : ‖a ξ‖ ≤ d
  summable : Summable fun t : ℝ => n t / (1 + t ^ 2)
  eq {φ : ℝ → ℝ} : ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    HasSum (fun t => n t * tilde φ t) (r * ((∫ ξ, φ ξ) + ∫ ξ, exp ξ * φ ξ : ℝ) - ∫ ξ, φ ξ * a ξ ∂primeMeasure)

theorem obeys_zeta [Riemann] : Obeys 1 1 1 zetaOrder :=
  ⟨measurable_one, by simp, Riemann.summable, fun d c p => by simpa [integral_complex_ofReal] using Riemann.explicit d c p⟩

theorem tilde_sub (f : ℝ → ℝ) (x t : ℝ) : tilde (fun ξ => f (ξ - x)) t = tilde f t * Complex.exp ((1 / 2 + t * I) * x) := by
  rw [tilde, ← integral_add_right_eq_self _ x, tilde, ← integral_mul_const]; simp [mul_add, Complex.exp_add, mul_assoc]

theorem exists_width (c : HasCompactSupport f) : ∃ L, ∀ ξ, f ξ ≠ 0 → ξ ∈ Icc (-L) L :=
  c.isBounded.exists_norm_le.imp fun _ h _ n => abs_le.1 (h _ (subset_tsupport _ n))

theorem eventually_right (c : HasCompactSupport f) : ∀ᶠ x in atTop, tsupport (fun ξ => f (ξ - x)) ⊆ Ioi 0 := by
  obtain ⟨L, l⟩ := exists_width c
  filter_upwards [eventually_gt_atTop L] with x p
  exact (closure_minimal (t := Ici (x - L)) (fun ξ n => mem_Ici.2 (by linarith [(l _ n).1])) isClosed_Ici).trans (Ici_subset_Ioi.2 (by linarith))

def upTo (x : ℝ) : Finset ℕ := {p ∈ Finset.Ioc 0 ⌊exp x⌋₊ | p.Prime}

theorem mem_upTo {p : ℕ} {x : ℝ} : p ∈ upTo x ↔ log p ≤ x ∧ p.Prime :=
  Finset.mem_filter.trans (and_congr_left fun h => mem_Ioc_floor_exp (ArithmeticFunction.vonMangoldt_ne_zero_iff.2 h.isPrimePow))

theorem hasSum_upTo {E : Type*} [NormedAddCommGroup E] (g : ℕ → E) (x : ℝ) (h : ∀ p, g p ≠ 0 → log p ≤ x) :
    HasSum (fun p : Nat.Primes => g p) (∑ p ∈ upTo x, g p) := by
  refine (hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime})).2 ((hasSum_subtype_iff_indicator.1 ((upTo x).hasSum g)).congr_fun fun p => ?_)
  by_cases z : g p = 0 <;> simp [indicator_apply, mem_upTo, z, h]

theorem window (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (k : Continuous f) (c : HasCompactSupport f) :
    (fun x => (∫ ξ, f (ξ - x) * a ξ ∂primeMeasure) - ∑' p : Nat.Primes, log p.1 * a (log p.1) * f (log p.1 - x)) =O[atTop] fun x => exp (x / 2) := by
  obtain ⟨L, l⟩ := exists_width c
  obtain ⟨M, le⟩ := k.bounded_above_of_compact_support c
  obtain ⟨C, rest⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have := (norm_nonneg _).trans (le 0)
  have := (norm_nonneg _).trans (b 0)
  have := primeDensity_pos one_pos
  refine .of_bound ((∫ ξ, (1 - exp (-2 * 1))⁻¹ * (‖f ξ‖ * d)) + C * exp (L / 2) * (M * d)) ?_
  filter_upwards [eventually_ge_atTop (L + 1), eventually_ge_atTop 0] with x far _
  have i : Integrable (fun ξ => f (ξ - x)) primeMeasure := (integrableOn_iff_integrable_of_support_subset (s := Icc 1 (x + L))
    fun ξ n => ⟨by linarith [(l _ n).1], by linarith [(l _ n).2]⟩).1 (integrableOn_primeMeasure one_pos (by fun_prop))
  have top {ξ} (n : (f (ξ - x) : ℂ) ≠ 0) : ξ ≤ x + L := by linarith [(l _ (Complex.ofReal_ne_zero.1 n)).2]
  rw [integral_primeMeasure (f := fun ξ => f (ξ - x) * a ξ) (i.ofReal.mul_bdd m.aestronglyMeasurable (.of_forall b)), add_sub_assoc, add_mul,
    (hasSum_upTo (fun p => log p * a (log p) * f (log p - x)) (x + L) fun p n => top (right_ne_zero_of_mul n)).tsum_eq,
    tsum_eq_sum' (s := .Ioc 0 ⌊exp (x + L)⌋₊) fun p n => (mem_Ioc_floor_exp (left_ne_zero_of_smul n)).2 (top (left_ne_zero_of_mul (right_ne_zero_of_smul n))),
    norm_of_nonneg (exp_nonneg _)]
  refine norm_add_le_of_le (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.2 ?_))) ?_
  · rw [← integral_sub_right_eq_self (fun ξ => _ * (‖f ξ‖ * d)) x, ← integral_indicator measurableSet_Ioi]
    refine norm_integral_le_of_norm_le ((((k.integrable_of_hasCompactSupport c).comp_sub_right x).norm.mul_const _).const_mul _)
      (.of_forall fun ξ => (norm_indicator_le_norm_self _ _).trans ?_)
    by_cases z : f (ξ - x) = 0
    · simp [z]
    have one : 1 ≤ ξ := by linarith [(l _ z).1]
    rw [norm_smul, norm_mul, Complex.norm_real, norm_inv, norm_of_nonneg (primeDensity_pos (by linarith)).le]
    gcongr (1 - exp ?_)⁻¹ * (_ * ?_); exacts [by linarith, b ξ]
  · linarith
  · rw [upTo, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun p => (if ¬p.Prime then vonMangoldt p else 0) * (M * d)) fun p _ => ?_).trans ?_
    · by_cases h : p.Prime
      · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h]; ring
      · simp only [h, ite_false, sub_zero, not_false_eq_true, ite_true, norm_smul, norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (norm_mul_le_of_le (by simpa using le _) (b _)) vonMangoldt_nonneg
    · grw [← Finset.sum_mul, ← Finset.sum_filter, ← Chebyshev.psi_sub_theta_eq_sum_not_prime, rest, ← exp_half, add_div, exp_add]
      exact le_of_eq (by ring)

theorem const_isBigO {E : Type*} [Norm E] (c : E) : (fun _ => c) =O[atTop] fun x => exp (x / 2) :=
  (isBigO_const_one ℝ c _).trans (.of_norm_eventuallyLE ((eventually_ge_atTop 0).mono fun x p => by simp; positivity))

theorem Obeys.primes (h : Obeys a d r n) (k : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    (fun x => (∑' p : Nat.Primes, log p.1 * a (log p.1) * f (log p.1 - x)) - exp x * r * (∫ ξ, exp ξ * f ξ : ℝ)) =O[atTop] fun x => exp (x / 2) := by
  have zeros : (fun x => ∑' t, n t * tilde (fun ξ => f (ξ - x)) t) =O[atTop] fun x => exp (x / 2) := by
    refine .of_bound (∑' t, ‖n t * tilde f t‖) ((eventually_right c).mono fun x p => ?_)
    refine (norm_tsum_le_tsum_norm (h.eq (φ := fun ξ => f (ξ - x)) (by fun_prop) (c.comp_homeomorph (.subRight x)) p).summable.norm).trans_eq ?_
    rw [← tsum_mul_right]; congr 1; ext t
    simp [tilde_sub, Complex.norm_exp, mul_assoc, inv_mul_eq_div]
  refine (((const_isBigO (r * (∫ ξ, f ξ : ℝ))).sub zeros).sub (window h.measurable h.bound k.continuous c)).congr' ?_ .rfl
  filter_upwards [eventually_right c] with x p
  rw [(h.eq (φ := fun ξ => f (ξ - x)) (by fun_prop) (c.comp_homeomorph (.subRight x)) p).tsum_eq, integral_sub_right_eq_self,
    ← integral_add_left_eq_self (fun ξ => exp ξ * f (ξ - x)) x]
  simp only [exp_add, add_sub_cancel_left, mul_assoc (exp x), integral_const_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring

end GaussianFoundations.Zeros.Zeta
