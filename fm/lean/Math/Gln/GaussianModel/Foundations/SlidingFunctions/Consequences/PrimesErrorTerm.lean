import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ZeroCount

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Real Asymptotics Zeros Zeros.Zeta
open Complex (I)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ContDiff
variable {f : ℝ → ℝ} {a : ℝ → ℂ} {d X h : ℝ} {r : ℂ} {n : ℝ → ℕ}

def laplace (f : ℝ → ℝ) (w : ℂ) : ℂ := ∫ ξ, f ξ * Complex.exp (w * ξ)

theorem integrable_laplace (c : Continuous f) (k : HasCompactSupport f) (w : ℂ) : Integrable fun ξ => f ξ * Complex.exp (w * ξ) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left Complex.ofReal_zero).mul_right

theorem laplace_deriv (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (w : ℂ) : w * laplace f w = -laplace (deriv f) w := by
  have i := integrable_laplace s.continuous k w
  rw [laplace, laplace, ← integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun ξ => (f ξ : ℂ)) (v' := fun ξ => w * Complex.exp (w * ξ))
    (fun ξ _ => (s.differentiable (by simp) ξ).hasDerivAt.ofReal_comp)
    (fun ξ _ => by simpa [mul_comm] using ((hasDerivAt_id ξ).ofReal_comp.const_mul w).cexp)
    (by simpa [Pi.mul_def, mul_left_comm] using i.const_mul w) (integrable_laplace (s.continuous_deriv (by simp)) k.deriv w) i, ← integral_const_mul]
  simp only [mul_left_comm]

theorem exists_laplace_le (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) : ∃ C, ∀ w : ℂ, |w.re| ≤ 1 → ‖laplace f w‖ ≤ C / (1 + |w.im|) := by
  have le {f : ℝ → ℝ} (c : Continuous f) (k : HasCompactSupport f) {w : ℂ} (l : |w.re| ≤ 1) : ‖laplace f w‖ ≤ ∫ ξ, ‖f ξ‖ * exp |ξ| :=
    norm_integral_le_of_norm_le (Continuous.integrable_of_hasCompactSupport (by fun_prop) k.norm.mul_right) (.of_forall fun ξ => by
      grw [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_mul_ofReal, le_abs_self (w.re * ξ), abs_mul, l, one_mul])
  refine ⟨(∫ ξ, ‖f ξ‖ * exp |ξ|) + ∫ ξ, ‖deriv f ξ‖ * exp |ξ|, fun w l => (le_div_iff₀' (by positivity)).2 ?_⟩
  grw [← le s.continuous k l, ← le (s.continuous_deriv (by simp)) k.deriv l, ← norm_neg (laplace (deriv f) w), ← laplace_deriv s k, norm_mul,
    Complex.abs_im_le_norm, one_add_mul]

theorem laplace_scale (f : ℝ → ℝ) (p : 0 < h) (X : ℝ) (w : ℂ) : laplace (fun ξ => f ((ξ - X) / h) / h) w = Complex.exp (w * X) * laplace f (h * w) := by
  rw [laplace, laplace, ← integral_const_mul, ← integral_add_right_eq_self _ X, ← inv_smul_smul₀ (abs_pos.2 p.ne').ne' (∫ _, Complex.exp _ * _),
    ← Measure.integral_comp_div, ← integral_smul]
  have : (h : ℂ) ≠ 0 := mod_cast p.ne'
  congr 1; ext ξ; simp [abs_of_pos p, mul_add, Complex.exp_add]; field_simp

def cutoff (X h ξ : ℝ) : ℝ := smoothTransition ((ξ - 1) / 1) - smoothTransition ((ξ - X) / h)

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff X h) := by unfold cutoff; fun_prop

theorem cutoff_of_le (p : 0 < h) {ξ} (l : ξ ≤ X) : cutoff X h ξ = smoothTransition (ξ - 1) := by
  simpa [cutoff] using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) p.le

theorem cutoff_mem (p : 0 < h) (big : 2 ≤ X) (ξ) : cutoff X h ξ ∈ Icc 0 1 ∧ (ξ ∉ Icc 1 (X + h) → cutoff X h ξ = 0) := by
  obtain l | l := le_total ξ X
  · simp only [cutoff_of_le p l, mem_Icc, smoothTransition.nonneg, smoothTransition.le_one, smoothTransition.zero_iff_nonpos]; grind
  · rw [cutoff, smoothTransition.one_of_one_le (x := _ / 1) (by linarith)]
    exact ⟨by simp [smoothTransition.nonneg, smoothTransition.le_one], fun n => by rw [smoothTransition.one_of_one_le ((one_le_div p).2 (by grind)), sub_self]⟩

theorem tsupport_cutoff (p : 0 < h) (big : 2 ≤ X) : tsupport (cutoff X h) ⊆ Icc 1 (X + h) :=
  closure_minimal (Function.support_subset_iff'.2 fun ξ => (cutoff_mem p big ξ).2) isClosed_Icc

theorem compact_cutoff (p : 0 < h) (big : 2 ≤ X) : HasCompactSupport (cutoff X h) := .intro isCompact_Icc fun ξ => (cutoff_mem p big ξ).2

theorem exists_tilde_le : ∃ C ≥ 0, ∀ X ≥ 2, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t, ‖tilde (cutoff X h) t‖ ≤ C * exp (X / 2) / ((1 + |t|) * (1 + |t| * h)) := by
  have s : ContDiff ℝ ∞ (deriv smoothTransition) := (contDiff_infty_iff_deriv.1 smoothTransition.contDiff).2
  have k : HasCompactSupport (deriv smoothTransition) := .intro (isCompact_Icc (a := 0) (b := 1)) fun ξ n => by
    obtain l | l : ξ < 0 ∨ 1 < ξ := by grind
    exacts [(EventuallyEq.deriv_eq ((eventually_le_nhds l).mono fun _ => smoothTransition.zero_of_nonpos)).trans (deriv_const ..),
      (EventuallyEq.deriv_eq ((eventually_ge_nhds l).mono fun _ => smoothTransition.one_of_one_le)).trans (deriv_const ..)]
  obtain ⟨C, le⟩ := exists_laplace_le s k
  have C₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (le 0 (by simp))
  refine ⟨6 * C, by positivity, fun X big h ⟨p, l⟩ t => ?_⟩
  have i (X) {h} (p : 0 < h) := integrable_laplace (f := fun ξ => deriv smoothTransition ((ξ - X) / h) / h) (by have := s.continuous; fun_prop)
    (k.comp_homeomorph ((Homeomorph.subRight X).trans (.mulRight₀ h⁻¹ (by positivity)))).mul_right (1 / 2 + t * I)
  have D (X h ξ) : HasDerivAt (fun ξ => smoothTransition ((ξ - X) / h)) (deriv smoothTransition ((ξ - X) / h) / h) ξ :=
    (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp ξ (((hasDerivAt_id ξ).sub_const X).div_const h)).congr_deriv (mul_one_div ..)
  have e := laplace_deriv contDiff_cutoff (compact_cutoff p big) (1 / 2 + t * I)
  rw [show deriv (cutoff X h) = _ from deriv_eq fun ξ => (D 1 1 ξ).sub (D X h ξ)] at e
  conv at e => rhs; simp only [laplace, Complex.ofReal_sub, sub_mul]; rw [integral_sub (i 1 one_pos) (i X p), ← laplace, ← laplace]
  have bound {Y g : ℝ} (y : Y ≤ X) (lo : h ≤ g) (hi : g ≤ 1) :
      ‖laplace (fun ξ => deriv smoothTransition ((ξ - Y) / g) / g) (1 / 2 + t * I)‖ ≤ exp (X / 2) * (C / (1 + |t| * h)) := by
    have q := p.trans_le lo
    grw [laplace_scale _ q, norm_mul, Complex.norm_exp, le _ (by simp [abs_of_pos q]; linarith)]
    gcongr exp ?_ * (C / (1 + ?_))
    · simp; linarith
    · simp [abs_of_pos q, mul_comm g]; gcongr
  have big : (1 + |t|) / 3 ≤ ‖(1 / 2 + t * I : ℂ)‖ := by
    have a := Complex.re_le_norm (1 / 2 + t * I); have b := Complex.abs_im_le_norm (1 / 2 + t * I); simp at a b ⊢; linarith
  have := (congrArg norm e).trans_le ((norm_neg _).trans_le (norm_sub_le_of_le (bound (by linarith) l le_rfl) (bound le_rfl le_rfl l)))
  grw [norm_mul, ← big, ← le_div_iff₀' (by positivity)] at this
  exact this.trans_eq (by field_simp; ring)

def error (x : ℝ) : ℝ := √x * log x ^ 2

theorem exists_sum_le (o : Obeys a d r n) : ∃ C, ∀ m : ℕ, 2 ≤ log m →
    ‖∑ q ∈ .Ioc 0 m, vonMangoldt q • (smoothTransition (log q - 1) * a (log q)) - r * m‖ ≤ C * error m := by
  obtain ⟨A, A₀, small⟩ := exists_tilde_le
  obtain ⟨B, few⟩ := exists_log_sq o
  have B₀ : 0 ≤ B := by simpa using few 0 ∅
  have d₀ := (norm_nonneg _).trans (o.bound 0)
  have dens := primeDensity_pos one_pos
  refine ⟨‖r‖ * (2 + exp 2) + A * B * 36 + (1 - exp (-2 * 1))⁻¹ * d * 2, fun m big => ?_⟩
  have m₂ : (2 : ℝ) ≤ m := big.trans (log_le_self m.cast_nonneg)
  have m₀ : (0 : ℝ) < m := by linarith
  have err : log m ≤ error m := by grw [error, ← one_le_sqrt.2 (by linarith : (1 : ℝ) ≤ m)]; nlinarith
  obtain ⟨K, lo, hi⟩ : ∃ K : ℕ, (m + 1 : ℝ) ≤ 2 ^ K ∧ K + 1 ≤ 6 * log m := by
    obtain ⟨K, lo, hi⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ m) one_lt_two
    have := (log_pow ..).ge.trans (log_le_log (by positivity) lo)
    exact ⟨K + 2, by rw [pow_succ]; linarith, by push_cast; nlinarith [log_two_gt_d9, K.cast_nonneg (α := ℝ)]⟩
  set h : ℝ := (2 ^ K)⁻¹ with hh
  have p : 0 < h := by positivity
  have h₁ : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have gap : log m + h ≤ log (m + 1) := by
    grw [← le_sub_iff_add_le', ← log_div (by positivity) m₀.ne', ← one_sub_inv_le_log_of_pos (by positivity), hh, ← lo]; exact le_of_eq (by field_simp; ring)
  have mem := cutoff_mem p big
  have k := compact_cutoff p big
  have c := (contDiff_cutoff (X := log m) (h := h)).continuous
  have sum := o.eq contDiff_cutoff k fun ξ m => one_pos.trans_le (tsupport_cutoff p big m).1
  have zeros := le_of_tendsto' (b := A * B * 36 * error m) (Tendsto.norm sum) fun s => by
    refine (norm_sum_le_of_le s (n := fun t => A * exp (log m / 2) * (n t / ((1 + |t|) * (1 + |t| / 2 ^ K)))) fun t _ => ?_).trans ?_
    · grw [norm_mul, small _ big h ⟨p, h₁⟩, Complex.norm_natCast]; exact le_of_eq (by rw [hh]; ring)
    · grw [← Finset.mul_sum, few, hi, exp_half, exp_log m₀, error]; exact le_of_eq (by ring)
  have upper {g : ℝ → ℝ} (c : Continuous g) (n : ∀ ξ, 0 ≤ g ξ) : ∫ ξ, g ξ * cutoff (log m) h ξ ≤ ∫ ξ in 1..log m + h, g ξ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ m => mul_eq_zero_of_right (g ξ) ((mem ξ).2 m)]
    exact integral_mono (Continuous.integrableOn_Icc (by fun_prop)) c.integrableOn_Icc fun ξ => mul_le_of_le_one_right (n ξ) (mem ξ).1.2
  have mass : ‖∫ ξ, cutoff (log m) h ξ‖ ≤ 2 * error m := by
    rw [norm_of_nonneg (integral_nonneg fun ξ => (mem ξ).1.1)]
    have := upper continuous_const fun _ => zero_le_one; simp at this; linarith
  have main : ‖(∫ ξ, exp ξ * cutoff (log m) h ξ) - m‖ ≤ exp 2 * error m := by
    have hi := upper continuous_exp exp_nonneg
    have lo := setIntegral_le_integral (s := Ioc 2 (log m)) (f := fun ξ => exp ξ * cutoff (log m) h ξ) (μ := volume)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) k.mul_left) (.of_forall fun ξ => mul_nonneg (exp_nonneg _) (mem ξ).1.1)
    rw [setIntegral_congr_fun (g := exp) measurableSet_Ioc fun ξ m => by
      simp only [cutoff_of_le p m.2, smoothTransition.one_of_one_le (by linarith [m.1] : 1 ≤ ξ - 1), mul_one], ← intervalIntegral.integral_of_le big] at lo
    grw [integral_exp, gap, exp_log (by positivity)] at hi
    rw [integral_exp, exp_log m₀] at lo
    exact (abs_le.2 ⟨by linarith, by linarith [exp_pos 1, add_one_le_exp 2]⟩).trans (le_mul_of_one_le_right (exp_nonneg 2) (by linarith))
  have arch : ‖∫ ξ in Ioi 0, (1 - exp (-2 * ξ))⁻¹ • (cutoff (log m) h ξ * a ξ)‖ ≤ (1 - exp (-2 * 1))⁻¹ * d * (2 * error m) := by
    grw [← mass, ← le_norm_self (∫ ξ, cutoff (log m) h ξ), ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine norm_integral_le_of_norm_le ((c.integrable_of_hasCompactSupport k).const_mul _) (.of_forall fun ξ => (norm_indicator_le_norm_self _ _).trans ?_)
    by_cases one : 1 ≤ ξ
    · rw [norm_smul, norm_mul, Complex.norm_of_nonneg (mem ξ).1.1, norm_inv, norm_of_nonneg (primeDensity_pos (by linarith)).le, mul_assoc _ d, mul_comm d]
      have := (mem ξ).1.1
      gcongr (1 - exp ?_)⁻¹ * (_ * ?_); exacts [by linarith, o.bound ξ]
    · simp [(mem ξ).2 fun m => one m.1]
  have i : Integrable (cutoff (log m) h) primeMeasure :=
    (integrableOn_iff_integrable_of_support_subset (subset_closure.trans (tsupport_cutoff p big))).1 (integrableOn_primeMeasure one_pos c.continuousOn)
  rw [integral_primeMeasure (f := fun ξ => cutoff (log m) h ξ * a ξ) (i.ofReal.mul_bdd o.measurable.aestronglyMeasurable (.of_forall o.bound)),
    tsum_eq_sum (s := .Ioc 0 m) fun q n => by
      obtain rfl | l : q = 0 ∨ m + 1 ≤ q := by grind
      · simp
      have := gap.trans (log_le_log (y := q) (by positivity) (mod_cast l))
      rw [cutoff, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le ((one_le_div p).2 (by linarith))]; simp,
    Finset.sum_congr rfl fun q n => by rw [cutoff_of_le p (log_le_log (x := q) (y := m) (mod_cast (Finset.mem_Ioc.1 n).1) (mod_cast (Finset.mem_Ioc.1 n).2))]] at zeros
  convert norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le (le_refl ‖r‖) ((Complex.norm_real _).trans_le (norm_add_le_of_le mass main))) zeros) arch using 1
  · congr 1; push_cast; ring
  · ring

theorem sqrt_isBigO_error : (√·) =O[atTop] error := .of_norm_eventuallyLE <| (tendsto_log_atTop.eventually_ge_atTop 1).mono fun x l =>
  (norm_of_nonneg (sqrt_nonneg x)).trans_le (le_mul_of_one_le_right (sqrt_nonneg x) (one_le_pow₀ l))

theorem sum_isBigO_of_zero {c : ℕ → ℂ} (h : ∀ᶠ p in atTop, c p = 0) : (fun m => ∑ p ∈ .Ioc 0 m, c p) =O[atTop] fun m : ℕ => √m := by
  have s : Summable fun p => ‖c p‖ := (summable_of_hasFiniteSupport (eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ h))).norm
  refine .of_bound (∑' p, ‖c p‖) ((eventually_ge_atTop 1).mono fun m l => ?_)
  grw [norm_sum_le, s.sum_le_tsum _ fun _ _ => norm_nonneg _, ← le_norm_self √m, ← l]; simp

theorem sum_primes (o : Obeys a d r n) {c : ℕ → ℂ} (e : ∀ᶠ p : ℕ in atTop, c p = if p.Prime then log p * a (log p) else 0) :
    (fun m : ℕ => ∑ p ∈ .Ioc 0 m, c p - r * m) =O[atTop] fun m => error m := by
  obtain ⟨C, le⟩ := exists_sum_le o
  obtain ⟨D, rest⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have d₀ := (norm_nonneg _).trans (o.bound 0)
  have big : ∀ᶠ m : ℕ in atTop, 2 ≤ log m := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have powers : (fun m : ℕ => ∑ q ∈ .Ioc 0 m, if ¬q.Prime then vonMangoldt q * a (log q) else 0) =O[atTop] fun m : ℕ => √m :=
    .of_bound (D * d) (.of_forall fun m => by
      grw [← Finset.sum_filter, norm_of_nonneg (sqrt_nonneg _), mul_right_comm, ← rest, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun q _ => norm_mul_le_of_le (Complex.norm_of_nonneg vonMangoldt_nonneg).le (o.bound _))
  have few := sum_isBigO_of_zero
    (c := fun q => c q + (if ¬q.Prime then vonMangoldt q * a (log q) else 0) - vonMangoldt q • (smoothTransition (log q - 1) * a (log q))) (by
    filter_upwards [e, big] with p e l
    by_cases h : p.Prime <;> simp [e, h, smoothTransition.one_of_one_le (by linarith : 1 ≤ log p - 1), ArithmeticFunction.vonMangoldt_apply_prime])
  refine (((few.sub powers).trans (sqrt_isBigO_error.comp_tendsto tendsto_natCast_atTop_atTop)).add
    ((IsBigO.of_norm_eventuallyLE (big.mono le)).trans (isBigO_const_mul_self ..))).congr_left fun m => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

theorem abs_sum_rpow_le {β x : ℝ} (b : 0 ≤ β) (p : 0 ≤ x) : |∑ q ∈ .Ioc 0 ⌊x⌋₊, (q : ℝ) ^ β - x ^ (β + 1) / (β + 1)| ≤ x ^ β := by
  have step {u v : ℝ} (p : 0 ≤ u) (l : u ≤ v) : v ^ (β + 1) / (β + 1) - u ^ (β + 1) / (β + 1) ∈ Icc ((v - u) * u ^ β) ((v - u) * v ^ β) := by
    have i := intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := u) (b := v) (.inl b)
    simp only [← sub_div, ← integral_rpow (.inl (by linarith : -1 < β)), ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact ⟨intervalIntegral.integral_mono_on l (by simp) i fun _ m => rpow_le_rpow p m.1 b,
      intervalIntegral.integral_mono_on l i (by simp) fun _ m => rpow_le_rpow (p.trans m.1) m.2 b⟩
  have whole (m : ℕ) : ∑ q ∈ .Ioc 0 m, (q : ℝ) ^ β - m ^ (β + 1) / (β + 1) ∈ Icc 0 ((m : ℝ) ^ β) := by
    induction m with
    | zero => simp [zero_rpow (by positivity : β + 1 ≠ 0), rpow_nonneg]
    | succ m ih =>
      have := step m.cast_nonneg (lt_add_one (m : ℝ)).le
      rw [Finset.sum_Ioc_succ_top m.zero_le, Nat.cast_succ]; constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  obtain ⟨lo, hi⟩ := step (Nat.cast_nonneg _) (Nat.floor_le p)
  have := rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le p) b
  exact abs_le.2 ⟨by nlinarith [(whole ⌊x⌋₊).1, Nat.lt_floor_add_one x, rpow_nonneg p β], by nlinarith [(whole ⌊x⌋₊).2, Nat.floor_le p, rpow_nonneg ⌊x⌋₊.cast_nonneg β]⟩

theorem sum_rpow {c : ℕ → ℂ} {β : ℝ} (b : 0 ≤ β) (h : (fun m : ℕ => ∑ p ∈ .Ioc 0 m, c p - r * m) =O[atTop] fun m => error m) :
    (fun x : ℝ => ∑ p ∈ .Ioc 0 ⌊x⌋₊, (p ^ β : ℝ) * c p - r * (x ^ (β + 1) / (β + 1) : ℝ)) =O[atTop] fun x => x ^ β * error x := by
  obtain ⟨C, C₀, le⟩ := bound_of_isBigO_nat_atTop h
  let D := C + ‖c 1 - r‖
  refine .trans (.of_norm_eventuallyLE ?_) (isBigO_const_mul_self (2 * D + ‖r‖) ..)
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x one big
  have err : 1 ≤ error x := one_le_mul_of_one_le_of_one_le (one_le_sqrt.2 one) (one_le_pow₀ big)
  have all (m : ℕ) (l : m ≤ x) : ‖∑ p ∈ .Ioc 0 m, c p - r * m‖ ≤ D * error x := by
    obtain rfl | rfl | two : m = 0 ∨ m = 1 ∨ 1 < m := by omega
    · simp; positivity
    · grw [← err]; simp [D, C₀.le]
    · have := log_pos (Nat.one_lt_cast.2 two)
      have p : 0 < error m := by unfold error; positivity
      grw [le p.ne', norm_of_nonneg p.le]; unfold error; gcongr; simp [D]
  have abel (m : ℕ) (l : m ≤ x) : ‖∑ p ∈ .Ioc 0 m, (p ^ β : ℝ) * (c p - r) - (m ^ β : ℝ) * (∑ p ∈ .Ioc 0 m, c p - r * m)‖ ≤ m ^ β * (D * error x) := by
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have s : (m : ℝ) ≤ (m + 1 : ℕ) := by simp
      convert norm_sub_le_of_le (ih (s.trans l))
        (norm_mul_le_of_le (Complex.norm_of_nonneg (sub_nonneg.2 (rpow_le_rpow m.cast_nonneg s b))).le (all m (s.trans l))) using 1
      · simp only [Finset.sum_Ioc_succ_top m.zero_le]; congr 1; push_cast; ring
      · ring
  have l := Nat.floor_le (zero_le_one.trans one)
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (norm_add_le_of_le (abel _ l)
    (norm_mul_le_of_le (Complex.norm_of_nonneg (rpow_nonneg ⌊x⌋₊.cast_nonneg β)).le (all _ l)))
    (norm_mul_le_of_le (le_mul_of_one_le_right (norm_nonneg r) err) ((Complex.norm_real _).trans_le (abs_sum_rpow_le b (zero_le_one.trans one))))).trans ?_)
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; push_cast; ring
  · grw [l]; exact le_of_eq (by ring)

end GaussianFoundations.SlidingFunctions.Consequences
