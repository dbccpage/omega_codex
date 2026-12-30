import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Second

open NumberField Filter MeasureTheory Finset Real Module
open Complex (I)
open Automorphic.Fourth (totient)
open Automorphic.Fourth.Mellin (one_le_archSize)
open ENNReal (ofReal)
open Sieve (condAt below HasHybrid)
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {ψ : Hecke F} {δ Y Z : ℝ}

theorem archSize_pos (ψ : Hecke F) (t) : 0 < archSize ψ t := one_pos.trans_le (one_le_archSize ψ t)

@[fun_prop] theorem continuous_archSize (ψ : Hecke F) : Continuous (archSize ψ) := by unfold archSize; fun_prop

theorem archSize_add (ψ : Hecke F) (t u) : archSize ψ (t + u) ≤ archSize ψ t * (1 + |u|) ^ finrank ℚ F := by
  simp only [archSize, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← mul_pow]
  gcongr ∏ w, ?_ ^ _ with w
  grw [add_sub_right_comm, abs_add_le]
  have : 0 ≤ (1 + |t - ψ.t w / w.mult| + open Classical in if w.IsReal then 0 else |(ψ.n w : ℝ)|) * |u| := by positivity
  linear_combination this

theorem exists_centre (ψ : Hecke F) : ∃ c, ∀ t, 1 + |t - c| ≤ archSize ψ t := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  classical
  have o (w : InfinitePlace F) (x : ℝ) : 1 + |x| ≤ (2 + |x| + if w.IsReal then 0 else |(ψ.n w : ℝ)|) ^ w.mult :=
    (le_self_pow₀ (by simp) w.mult_ne_zero).trans (pow_le_pow_left₀ (by positivity) (le_add_of_le_of_nonneg (by simp) (by positivity)) _)
  refine ⟨ψ.t w / w.mult, fun t => le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ (subset_univ {w}) (fun _ _ => by positivity)
    fun w _ _ => le_trans (by simp) (o w _))⟩
  rw [prod_singleton]; apply o

theorem integrable_div (Z c) (ψ : Hecke F) : Integrable fun t => ‖poly Z c ψ t‖ ^ 2 / archSize ψ t ^ 2 := by
  obtain ⟨x, h⟩ := exists_centre ψ
  have : Integrable fun t => (archSize ψ t ^ 2)⁻¹ :=
    (integrable_wt.comp_sub_right x).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => by
      rw [norm_of_nonneg (by positivity), wt]; gcongr; grw [← h]; nlinarith [sq_abs (t - x), abs_nonneg (t - x)])
  simpa only [zero_add, inv_mul_eq_div] using integrable_mul_poly this Z c ψ 0

theorem le_condAt (ψ : Hecke F) (t) : archSize ψ t ≤ condAt ψ t := le_mul_of_one_le_left (archSize_pos ψ t).le (Automorphic.one_le_absNorm ψ.ne_bot)

theorem isCompact_low (ψ : Hecke F) (Y) : IsCompact {t | condAt ψ t ≤ Y} := by
  obtain ⟨x, h⟩ := exists_centre ψ
  exact (isCompact_closedBall x Y).of_isClosed_subset (isClosed_le (by unfold condAt; fun_prop) continuous_const) fun t (l : condAt ψ t ≤ Y) =>
    show |t - x| ≤ Y by linarith [h t, le_condAt ψ t]

theorem spread {f : ℝ → ℝ} (c : Continuous f) (p : ∀ t, 0 ≤ f t) : ∫⁻ t, ofReal (f t) = ∫⁻ T, ofReal (∫ t in T..T + 1, f t) := by
  have (T : ℝ) : ofReal (∫ t in T..T + 1, f t) = ∫⁻ t in .Ioc 0 1, ofReal (f (T + t)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop)) (.of_forall fun _ => p _),
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_left, add_zero]
  simp only [this]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp [lintegral_add_right_eq_self fun t => ofReal (f t)]

theorem spread_L (p : ψ.Primitive) {q s : ℝ} (a : 0 < q) (b : 0 ≤ s) : ∫⁻ t : ℝ, ofReal (‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / (q * archSize ψ t) ^ s) ≤
    ∫⁻ T, ofReal ((2 ^ finrank ℚ F) ^ s / (q * archSize ψ T) ^ s * energy A ψ T) := by
  have z := archSize_pos ψ
  have l := (A.continuous_L p).norm.fun_pow 2
  have c : Continuous fun t : ℝ => ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / (q * archSize ψ t) ^ s :=
    l.div (by fun_prop (disch := assumption)) fun t => by positivity [z t]
  rw [spread c fun t => by positivity [z t]]
  gcongr with T
  rw [energy, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by simp) (c.intervalIntegrable _ _) ((l.const_mul _).intervalIntegrable _ _) fun t m => ?_
  have := z t
  have := z T
  have := archSize_add ψ t (T - t)
  grw [add_sub_cancel, show |T - t| ≤ 1 from abs_le.2 ⟨by linarith [m.2], by linarith [m.1]⟩, one_add_one_eq_two] at this
  grw [this, ← mul_assoc, mul_rpow (y := 2 ^ _) (by positivity) (by positivity)]
  apply le_of_eq; field_simp

theorem weighted_le (p : 0 < δ) : ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ ψ : Hecke F, ψ.Primitive → ∀ Q : ℝ, ψ.𝔪.absNorm ≤ Q →
    ∫⁻ t : ℝ, ofReal (‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / archSize ψ t ^ N) ≤
      ofReal (C * ((∫ t, 1 / archSize ψ t ^ 2) + ∫ t, ‖poly (Q ^ (3 / 2 + δ)) A.coeff ψ t‖ ^ 2 / archSize ψ t ^ 2)) := by
  obtain ⟨C, _, M, h⟩ := energy_le A p
  obtain ⟨D, _, d⟩ := gauss_pow_le (finrank ℚ F * 2)
  obtain ⟨c, e⟩ := exists_one F
  refine ⟨(2 ^ finrank ℚ F) ^ (M + 2) * C * max 1 (D * π), by positivity, M + 2, fun ψ q Q l => ?_⟩
  specialize h ψ q Q l
  generalize Q ^ (3 / 2 + δ) = Z at *
  have s := spread_L A q one_pos (M + 2).cast_nonneg
  have i := integrable_div 1 c ψ
  simp only [one_mul, rpow_natCast, e 1 le_rfl, norm_one, one_pow] at s i
  obtain ⟨j, f⟩ := shear (integrable_wt.const_mul D) (integrable_div Z A.coeff ψ)
  have : ∀ᵐ T, blur A Z ψ T / archSize ψ T ^ 2 ≤ ∫ t, D * wt t * (‖poly Z A.coeff ψ (T + t)‖ ^ 2 / archSize ψ (T + t) ^ 2) := by
    filter_upwards [j.prod_right_ae] with T j
    rw [blur, ← integral_div]
    refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) j (.of_forall fun t => ?_)
    have := archSize_pos ψ T
    have := archSize_pos ψ (T + t)
    dsimp only; grw [← d, archSize_add, pow_mul]; apply le_of_eq; field_simp
  refine (s.trans (le_of_le_of_eq (lintegral_mono_ae (this.mono fun T l => ENNReal.ofReal_le_ofReal ?_)) (ofReal_integral_eq_lintegral_ofReal
    ((i.fun_add j.integral_prod_left).const_mul ((2 ^ finrank ℚ F) ^ (M + 2) * C)) (.of_forall fun _ => by unfold wt; positivity)).symm)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have := archSize_pos ψ T
    dsimp only; grw [← l, h]; apply le_of_eq; field_simp; ring
  rw [integral_const_mul, integral_add i j.integral_prod_left, f, integral_const_mul, integral_wt, mul_assoc _ (max _ _), mul_add (max _ _)]
  gcongr _ * (?_ + ?_ * _)
  exacts [le_mul_of_one_le_left (by positivity) (le_max_left _ _), le_max_right _ _]

variable [HasHybrid F]

theorem large (p : 0 < δ) : ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ),
    Rankin.total (·.𝔪.absNorm ≤ Q) (fun ψ t => ψ.𝔪.absNorm / totient ψ.𝔪 * ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / archSize ψ t ^ N) ≤
      ofReal (C * Q ^ 2 * mass (Q ^ (3 / 2 + δ)) A.coeff) := by
  obtain ⟨C, _, N, h⟩ := weighted_le A (lt_min p one_half_pos)
  obtain ⟨D, d⟩ := HasHybrid.weighted (F := F)
  obtain ⟨c, e⟩ := exists_one F
  refine ⟨4 * C * |D|, N, fun Q o => ENNReal.summable.tsum_le_of_sum_le fun s => ?_⟩
  set Z := Q ^ (3 / 2 + min δ (1 / 2))
  have z : 1 ≤ Z := one_le_rpow o (by positivity)
  have u : Z ≤ Q ^ 2 := (rpow_le_rpow_of_exponent_le o (by linarith [min_le_right δ (1 / 2)])).trans_eq (rpow_two Q)
  have m : mass Z A.coeff ≤ mass (Q ^ (3 / 2 + δ)) A.coeff :=
    sum_le_sum_of_subset_of_nonneg (Automorphic.ideals_mono (rpow_le_rpow_of_exponent_le o (by simp))) fun _ _ _ => by positivity
  have one := one_le_mass A z
  rw [← sum_filter]
  generalize eq : @filter _ _ (_) s = s'
  have mem (ψ) (m : ψ ∈ s') : Rankin.Normal ψ ∧ ψ.𝔪.absNorm ≤ Q := by subst eq; exact ((@mem_filter _ _ (_) _ _).1 m).2
  specialize d Q o s' (fun ψ m => have ⟨n, l⟩ := mem ψ m; ⟨n.1, ⟨n.2, n.3⟩, l⟩) Z (by positivity)
  have d₁ := d c
  simp only [e Z z, norm_one, one_pow] at d₁
  have w (ψ : Hecke F) : (0 : ℝ) ≤ ψ.𝔪.absNorm / totient ψ.𝔪 := by positivity
  refine (sum_le_sum (g := fun ψ => ofReal (C * (ψ.𝔪.absNorm / totient ψ.𝔪 *
    ((∫ t, 1 / archSize ψ t ^ 2) + ∫ t, ‖poly Z A.coeff ψ t‖ ^ 2 / archSize ψ t ^ 2)))) fun ψ m => ?_).trans ?_
  · simp only [mul_div_assoc, mul_left_comm C, ENNReal.ofReal_mul (w ψ), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    grw [h ψ (mem ψ m).1.1 Q (mem ψ m).2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [mul_add, sum_add_distrib]
  grw [d₁, d, le_abs_self D, u]
  linear_combination 2 * C * |D| * Q ^ 2 * (one + 2 * m)

def low (Y : ℝ) (f : Hecke F → ℝ → ℝ) : ℝ≥0∞ := ∑ ψ ∈ below F Y, ∫⁻ t in {t | condAt ψ t ≤ Y}, ofReal (f ψ t)

omit [HasHybrid F] in
theorem low_poly (c : Ideal (𝓞 F) → ℂ) : low Y (fun ψ t => ‖poly Z c ψ t‖ ^ 2) = ofReal (Sieve.total Y fun ψ t => ‖poly Z c ψ t‖ ^ 2) := by
  rw [Sieve.total, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact sum_congr rfl fun ψ _ => (ofReal_integral_eq_lintegral_ofReal (ContinuousOn.integrableOn_compact (isCompact_low ψ Y) (by fun_prop))
    (.of_forall fun _ => sq_nonneg _)).symm

omit [HasHybrid F] in
theorem low_blur {M} (h : ∀ c, mass Z c = mass Z A.coeff → low Y (fun (ψ : Hecke F) t => ‖poly Z c ψ t‖ ^ 2) ≤ M) :
    low Y (blur A Z) ≤ ofReal (∫ t, rexp (-t ^ 2)) * M := by
  have (ψ : Hecke F) : ∫⁻ T in {t | condAt ψ t ≤ Y}, ofReal (blur A Z ψ T) =
      ∫⁻ t, ∫⁻ T in {t | condAt ψ t ≤ Y}, ofReal (rexp (-t ^ 2) * ‖poly Z A.coeff ψ (T + t)‖ ^ 2) := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_congr fun T => ofReal_integral_eq_lintegral_ofReal (integrable_mul_poly integrable_gauss ..) (.of_forall fun _ => by positivity)
  simp only [low, this]
  rw [← lintegral_finsetSum _ fun _ _ => .lintegral_prod_right (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal integrable_gauss (.of_forall fun _ => exp_nonneg _), ← lintegral_mul_const _ (by fun_prop)]
  gcongr with t
  simp only [ENNReal.ofReal_mul (exp_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_sum, poly_add]
  gcongr; exact h _ (mass_mul_norm_twist ..)

theorem low_energy {θ K : ℝ} (p : 0 ≤ θ) (m : ∀ Z ≥ 1, mass Z A.coeff ≤ K * Z ^ θ) :
    ∃ C < ∞, ∀ Y ≥ 1, low Y (energy A) ≤ C * ofReal (Y ^ (1 + 3 / 2 * (1 + θ))) := by
  obtain ⟨δ, pos, l⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by simp) (1 + θ)
  obtain ⟨C, c, h⟩ := HasSingle.out A δ pos
  obtain ⟨D, d⟩ := HasHybrid.total_le (F := F) (1 / 4) (by simp)
  obtain ⟨c₁, e⟩ := exists_one F
  refine ⟨ofReal C * (1 + ofReal (∫ t, rexp (-t ^ 2))) * ofReal (2 * |D| * |K|), by finiteness, fun Y o => ?_⟩
  let Z := Y ^ (3 / 2 + δ)
  have z : 1 ≤ Z := one_le_rpow o (by positivity)
  have u : Z ≤ Y ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le o (by nlinarith)
  have s (c : Ideal (𝓞 F) → ℂ) (le : mass Z c ≤ mass Z A.coeff) :
      low Y (fun ψ t => ‖poly Z c ψ t‖ ^ 2) ≤ ofReal (2 * |D| * |K|) * ofReal (Y ^ (1 + 3 / 2 * (1 + θ))) := by
    rw [low_poly, ← ENNReal.ofReal_mul (by positivity)]
    have : 0 ≤ mass Z c := by unfold mass; positivity
    have y : 0 < Y := by positivity
    gcongr
    grw [d Y o Z (by positivity), le_abs_self D, add_le_add_left u, le, m Z z, ← rpow_mul y.le]
    nth_grw 1 [le_abs_self K]
    grw [← rpow_le_rpow_of_exponent_le o (show 1 / 4 + 2 + (3 / 2 + δ) * θ ≤ 1 + 3 / 2 * (1 + θ) by linarith), rpow_add y, rpow_add y, rpow_two]
    apply le_of_eq; ring
  have s₁ := s c₁ ((e Z z).1.trans_le (one_le_mass A z))
  simp only [e Z z, norm_one, one_pow] at s₁
  trans ofReal C * (low (F := F) Y (fun _ _ => 1) + low Y (blur A Z))
  swap
  · grw [s₁, low_blur A fun c h => s c h.le]; apply le_of_eq; ring
  simp only [low, ← sum_add_distrib, mul_sum, ← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_add zero_le_one (blur_nonneg ..), ← ENNReal.ofReal_mul c.le]
  refine sum_le_sum fun ψ b => setLIntegral_mono' (isCompact_low ψ Y).measurableSet fun T l => ENNReal.ofReal_le_ofReal ?_
  exact h ψ (HasHybrid.mem_below.1 b).1 T Z (rpow_le_rpow (by positivity [archSize_pos ψ T]) l (by positivity))

theorem dyadic {f : Hecke F → ℝ → ℝ} {C β γ} (p : 0 ≤ γ) (l : β < γ) (c : C < ∞) (m : ∀ ψ : Hecke F, ψ.Primitive → Measurable (f ψ))
    (h : ∀ Y ≥ 1, low Y f ≤ C * ofReal (Y ^ (β : ℝ))) {K : ℝ} (k : 0 ≤ K) : Rankin.total ⊤ (fun ψ t => K / condAt ψ t ^ γ * f ψ t) < ∞ := by
  apply lt_of_le_of_lt (b := ∑' n : ℕ, ofReal (K / (2 ^ n) ^ γ) * low (2 ^ (n + 1)) f)
  · simp only [low, sum_eq_tsum_indicator (L := .unconditional _), ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun ψ => ?_
    split_ifs with n
    swap; simp
    have (Y : ℝ) : Set.indicator (below F Y) (fun ψ => ∫⁻ t in {t | condAt ψ t ≤ Y}, ofReal (f ψ t)) ψ =
        ∫⁻ t, {t | condAt ψ t ≤ Y}.indicator (fun t => ofReal (f ψ t)) t := by
      rw [lintegral_indicator (isCompact_low ψ Y).measurableSet, Set.indicator_apply_eq_self]
      intro o
      rw [Set.eq_empty_of_forall_notMem (s := {t | condAt ψ t ≤ Y}) fun t l => o (HasHybrid.mem_below.2 ⟨n.1.1, ⟨n.1.2, n.1.3⟩, t, l⟩)]; simp
    simp only [this, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_tsum fun _ => (((m ψ n.1.1).ennreal_ofReal.indicator (isCompact_low ψ _).measurableSet).const_mul _).aemeasurable]
    gcongr with t
    have o := (one_le_archSize ψ t).trans (le_condAt ψ t)
    obtain ⟨n, a, b⟩ := exists_nat_pow_near o one_lt_two
    grw [← ENNReal.le_tsum n, Set.indicator_of_mem (by exact b.le), ENNReal.ofReal_mul (by positivity), ← a]
  have e (n : ℕ) : K / (2 ^ n) ^ γ * (2 ^ (n + 1)) ^ β = K * 2 ^ β * (2 ^ β / 2 ^ γ) ^ n := by
    simp only [← rpow_pow_comm zero_le_two]; ring
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top c ((summable_geometric_of_lt_one (r := 2 ^ β / 2 ^ γ) (by positivity)
    ((div_lt_one (by positivity)).2 (by simpa))).mul_left (K * 2 ^ β)).tsum_ofReal_lt_top)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  grw [h _ (one_le_pow₀ one_le_two), ← e, ENNReal.ofReal_mul (by positivity), mul_left_comm]

instance hasMoments : Rankin.HasMoments F where
  large A _ := large A
  small {S} A θ τ K p m l := by
    obtain ⟨C, c, h⟩ := low_energy A p m
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun ψ => ?_)
      (dyadic (γ := 1 + τ) (by linarith) (by linarith) c (fun ψ q => ?_) h (K := (2 ^ finrank ℚ F) ^ (1 + τ)) (by positivity))
    · split_ifs with n
      exacts [spread_L A n.1.1 (Automorphic.absNorm_pos ψ.ne_bot) (by linarith), le_rfl]
    have i := ((A.continuous_L q).norm.fun_pow 2).intervalIntegrable (μ := volume)
    have := intervalIntegral.continuous_primitive i 0
    exact (((this.comp (continuous_add_const 1)).sub this).congr fun T => intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)).measurable

end SteinbergRankThree.Analysis.Second
