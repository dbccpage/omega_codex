import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.IsolatingFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology Maass Half Lam Real Theta
open scoped NNReal

variable [Datum] {σ : Scale}

theorem norm_monomialAt_le {P : Type} [Leaf P] (z y : P) {d n} (l : Finsupp.degree d ≤ n) : ‖monomialAt z d y‖₊ ≤ (height z * height y) ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul (one_le_height z) (one_le_height y)) l)
  rw [monomialAt, nnnorm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [nnnorm_pow, sub_eq_add_neg]; gcongr with v
  grw [IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, coord_le_height, coord_le_height]; simp

structure IsPeak (𝕜 : Coef) (s η C : ℝ) (z : Hs) (r : ℝ≥0) (U : σ → Hs → Cl) (h : Hs → ℝ) : Prop where
  isFn (i) : IsFn 𝕜 (U i)
  near : ∀ᶠ i in σ.𝒰, ∀ y ∈ disc z r, ‖U i y‖ = canon z ^ expo s i
  le : ∀ᶠ i in σ.𝒰, ∀ (y) (d : Jet Hs (expo η i)), ‖U i y * monomialAt z d.1 y‖ ≤ canon y ^ expo s i * exp (-h y * σ.N i)
  low (y) : -C ≤ h y
  decay (t) : ∃ R, ∀ y ∉ region Hs R, t ≤ h y

variable (σ) in
theorem exists_peak (ρ : ℕ) : ∃ V ∈ 𝓝 (1 : G), ∃ η₀ > 0, ∃ r > 0, ∀ s > 0, ∀ (g : G), ∀ z ∈ region Hs ρ, ∀ η ∈ Set.Ioc 0 (s * η₀), ∃ C, ∀ M : ℝ,
    ∀ᶠ r' : ℝ≥0 in 𝓝[>] 0, ∃ (𝕜 : _) (U : σ → _) (h : _), IsPeak 𝕜 s η C z r U h ∧
      ∀ γ ≠ (1 : Γ), g⁻¹ * Γ.toG γ * g ∈ V → ∀ y ∈ disc z r', M - 2 * η * log r' ≤ h (γ • y) := by
  classical
  obtain ⟨V, v, n, pn, c, pc, r, pr, iso⟩ := exists_isolating ρ
  refine ⟨V, v, (1 ⊓ c) / (16 * n), by positivity, r, pr, fun s ps g z m η ⟨pη, l⟩ => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = (2 * n : ℕ) * (2 * t) := ⟨s / (4 * n), by push_cast; field_simp; ring⟩
  have pt : 0 < t := pos_of_mul_pos_right (pos_of_mul_pos_right ps (by positivity)) two_pos.le
  replace l : 4 * η ≤ t * (1 ⊓ c) := by grw [l]; push_cast; field_simp; norm_num
  rw [mul_min_of_nonneg _ _ pt.le, le_inf_iff] at l
  obtain ⟨𝕜, iso⟩ := iso g z m
  obtain ⟨f, B, fn, le, near, -⟩ := iso 1 one_pos
  obtain ⟨b, pb, lb⟩ := ((eventually_ge_atTop 0).and (tendsto_exp_atTop.eventually_ge_atTop (B : ℝ))).exists
  have lg (y : Hs) : 0 ≤ log (height y) := log_nonneg (one_le_height y)
  set C := 3 * t * (c * b) + 2 * η * log (height z) with eC
  refine ⟨C, fun M => ?_⟩
  have tl : Tendsto (fun r' : ℝ≥0 => log r') (𝓝[>] 0) atBot := tendsto_log_nhdsGT_zero.comp (NNReal.map_coe_nhdsGT 0).le
  filter_upwards [Ioo_mem_nhdsGT pr, (tl.const_mul_atBot (r := t - 2 * η) (by linarith)).eventually_le_atBot (t * log r - M - C)] with r' ⟨pr', lr⟩ small
  obtain ⟨f', B', fn', le', near', far⟩ := iso (r' / r) (by positivity)
  rw [div_mul_cancel₀ _ pr.ne'] at far
  let q (y) : ℝ := if ‖f' y‖₊ ≤ r' / r * canon y ^ n then log r - log r' else 0
  have pq (y) : 0 ≤ q y := ite_nonneg (sub_nonneg.2 (log_le_log pr' lr.le)) le_rfl
  refine ⟨𝕜, fun i y => (f y * f' y) ^ expo (2 * t) i, fun y => 2 * η * log (height y) + t * q y - C,
    ⟨fun i => by fun_prop, ?_, ?_, fun y => by nlinarith [lg y, pq y], fun u => ?_⟩, fun γ a k y d => ?_⟩
  · filter_upwards [eventually_exponent_nat_mul (2 * n) (2 * t)] with i e y d
    rw [e, norm_pow, norm_mul, ← coe_nnnorm, ← coe_nnnorm, near y d, near' y d]; push_cast; ring
  · filter_upwards [eventually_exponent_nat_mul (2 * n) (2 * t), eventually_mul_lt_exponent (lt_two_mul_self pt), eventually_exponent_lt_mul (s := 2 * t) (t := 3 * t) (by linarith) (by linarith),
      eventually_exponent_lt_mul (by linarith) (lt_two_mul_self pη)] with i e k₁ k₂ k₃ y d
    have a : ‖f y‖ ≤ canon y ^ n * exp ((b - log (height y)) * c) := by
      grw [← coe_nnnorm, le y, inf_le_right, exp_mul, exp_sub, exp_log (x := height y) (height_pos y)]; push_cast; grw [lb]
    have a' : ‖f' y‖ ≤ canon y ^ n * exp (-q y) := by
      simp only [q]; split
      · rwa [neg_sub, exp_sub, exp_log (x := r) pr, exp_log (x := r') pr', mul_comm]
      · grw [← coe_nnnorm, le' y, inf_le_left]; simp
    have mon : ‖monomialAt z d.1 y‖ ≤ exp (log (height z) + log (height y)) ^ expo η i := by
      rw [exp_add, exp_log (x := height y) (height_pos y), exp_log (x := height z) (height_pos z)]; exact norm_monomialAt_le z y d.2.le
    grw [norm_mul, norm_pow, norm_mul, a, a', mon, e, mul_mul_mul_comm, mul_pow, mul_assoc, ← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add,
      ← pow_add, ← two_mul, ← pow_mul]
    gcongr _ * exp ?_
    have := lg y; have := lg z; have := pq y
    linear_combination (c * log (height y) + q y) * k₁.le + c * b * k₂.le + (log (height z) + log (height y)) * k₃.le + σ.N i * log (height y) * l.2 - σ.N i * eC
  · obtain ⟨R, k⟩ := pow_unbounded_of_one_lt (exp ((u + C) / (2 * η))) (mod_cast one_lt_ell : (1 : ℝ) < ℓ)
    refine ⟨R, fun y h => ?_⟩
    rw [mem_region_iff_height, not_le] at h
    have := (div_le_iff₀ (by positivity)).1 ((le_log_iff_exp_le (y := height y) (height_pos y)).2 (k.le.trans (mod_cast h.le)))
    nlinarith [pq y]
  · simp only [q, far γ a k y d, ite_true]; nlinarith [lg (γ • y)]

end SteinbergRankThree.Coordinates.Lower
