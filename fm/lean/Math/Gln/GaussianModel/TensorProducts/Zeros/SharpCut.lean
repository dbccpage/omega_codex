import Gln.GaussianModel.TensorProducts.Zeros.OscillatingProfiles

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real Finset MeasureTheory FourierTransform
open GaussianFoundations.HeckeCharacters₂ (primed)
open scoped ContDiff

variable {g h : ℝ → ℂ} {a : ℕ → ℂ} {A : ℝ} {q : ℕ}

def Tame {J : Type} (s : Finset J) (c : J → ℂ) (x : J → ℝ) (δ M : ℝ) (g : ℝ → ℂ) : Prop := ∀ y, ‖∑ j ∈ s, c j * (g (x j) * exponentialCharacter₂ y (x j))‖ ≤ M * (1 + δ * y ^ 2)

theorem exists_tame (d : ContDiff ℝ ∞ h) (k : HasCompactSupport h) :
    ∃ C, ∀ {J} {s : Finset J} {c x δ M g} (L), 0 ≤ δ → δ * L ^ 2 ≤ 1 → Tame s c x δ M g → Tame s c x δ (C * M) fun u => g u * h (L * u) := by
  let F := 𝓕 (k.toSchwartzMap d)
  have inv (u) : h u = ∫ ξ, F ξ * exponentialCharacter₂ (2 * π * ξ) u := by
    rw [show h u = 𝓕⁻ F u by simp [F], SchwartzMap.fourierInv_coe, fourierInv_eq']
    congr with ξ
    simp [exponentialCharacter₂, mul_comm, mul_assoc, mul_left_comm]
  have i : Integrable fun ξ => ‖F ξ‖ * (2 + 2 * (2 * π * ξ) ^ 2) :=
    ((F.integrable.norm.mul_const 2).add ((F.integrable_pow_mul volume 2).mul_const (8 * π ^ 2))).congr (.of_forall fun _ => by simp; ring)
  refine ⟨∫ ξ, ‖F ξ‖ * (2 + 2 * (2 * π * ξ) ^ 2), fun {J s c x δ M g} L z le t y => ?_⟩
  have pos : 0 ≤ M := by simpa using (norm_nonneg _).trans (t 0)
  have : ∑ j ∈ s, c j * (g (x j) * h (L * x j) * exponentialCharacter₂ y (x j)) = ∫ ξ, F ξ * ∑ j ∈ s, c j * (g (x j) * exponentialCharacter₂ (y + L * (2 * π * ξ)) (x j)) := by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun j _ => F.integrable.mul_bdd (c := ‖c j‖ * ‖g (x j)‖) (Continuous.aestronglyMeasurable (by fun_prop)) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    simp only [inv, ← integral_const_mul, ← integral_mul_const, tone_add_left]
    congr with ξ
    unfold exponentialCharacter₂; ring_nf
  rw [this, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const _) (.of_forall fun ξ => ?_)
  grw [norm_mul, t _, mul_assoc ‖F ξ‖, mul_left_comm (2 + _)]
  gcongr
  generalize 2 * π * ξ = w
  nlinarith [mul_nonneg z (sq_nonneg (y - L * w)), mul_nonneg z (sq_nonneg (y * w)), mul_le_mul_of_nonneg_right le (sq_nonneg w)]

theorem exists_narrow (d : ContDiff ℝ ∞ g) (n : g 0 ≠ 0) : ∃ L₀ > (0 : ℝ), ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → (∀ u, 2 ≤ |u| → β u = 0) →
    ∃ C, ∀ {J} {s : Finset J} {c x δ M} (L), 0 ≤ δ → δ ≤ 1 → L₀ ≤ L → δ * L ^ 2 ≤ 1 → Tame s c x δ M g → ‖∑ j ∈ s, c j * β (L * x j)‖ ≤ C * M := by
  obtain ⟨r, pos, ne⟩ := Metric.eventually_nhds_iff.1 (d.continuous.continuousAt.eventually_ne n)
  let κ : ContDiffBump (0 : ℝ) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  obtain ⟨B, b⟩ := exists_tame (h := fun u => κ u • (g u)⁻¹) (contDiff_iff_contDiffAt.2 fun u => by
    by_cases m : u ∈ tsupport κ
    · exact κ.contDiffAt.smul (d.contDiffAt.inv (ne (lt_of_le_of_lt (κ.tsupport_eq.le m) (half_lt_self pos))))
    exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => by simp [e])) κ.hasCompactSupport.smul_right
  refine ⟨6 / r, by positivity, fun β d z => ?_⟩
  obtain ⟨C, k⟩ := exists_tame d (.intro (isCompact_closedBall 0 2) fun u o => z u (le_of_lt (by simpa using o)))
  refine ⟨C * B, fun {J s c x δ M} L lo hi large le t => ?_⟩
  convert k L lo le (b 1 lo (by simpa) t) 0 using 1; swap; · ring
  congr 2 with j
  obtain l | l := le_total 2 |L * x j|; · simp [z _ l]
  have : dist (x j) 0 ≤ r / 3 := by
    rw [abs_mul] at l; rw [dist_zero_right, norm_eq_abs]; nlinarith [(div_le_iff₀ pos).1 (large.trans (le_abs_self L)), abs_nonneg (x j)]
  simp [κ.one_of_mem_closedBall this, ne (this.trans_lt (by linarith))]

def smoothStep₂ (L u : ℝ) : ℂ := smoothTransition (L * u)

theorem ramp_eq_zero_of_neg {L} (h : 0 < L) : ∀ u < 0, smoothStep₂ L u = 0 := fun u l => by simp [smoothStep₂, smoothTransition.zero_of_nonpos (mul_neg_of_pos_of_neg h l).le]

namespace Datum
variable (D : Datum q)

theorem both_sub (F G : ℝ → ℂ) (t) : D.both (fun u => F u - G u) t = D.both F t - D.both G t := by simp [both_apply, mul_sub]

theorem exists_sum (a α t) : ∃ (J : Type) (s : Finset J) (c : J → ℂ) (x : J → ℝ), ∀ g : ℝ → ℂ, (∀ u < α, g u = 0) → D.both (smoothed a g) t = ∑ j ∈ s, c j * g (x j) :=
  ⟨_, univ.sigma fun x => Iic ⌊exp (t + D.gap x - α)⌋₊, fun j => D.weight j.1 * exp (-(t + D.gap j.1)) * primed a j.2, fun j => t + D.gap j.1 - log j.2, fun g z => by
    simp only [both_apply, smoothed, (hasSum_cut _ z _).tsum_eq, sum_sigma, mul_sum, mul_assoc]⟩

theorem norm_both_le {F : ℝ → ℂ} {B t} (h : ∀ x, ‖F (t + D.gap x)‖ ≤ B) : ‖D.both F t‖ ≤ (∑ x, ‖D.weight x‖) * B := by
  rw [both_apply, sum_mul]; exact norm_sum_le_of_le _ fun x _ => norm_mul_le_of_le le_rfl (h x)

variable (l : ∀ p, ‖a p‖ ≤ A) (H : ∀ ε > 0, ∀ᶠ t in atTop, ∀ y θ θ', |y| ≤ exp t → D.Small a (exp (ε * t)) t y θ θ')
include l

include H in
theorem exists_bumps : ∃ L₀ > (0 : ℝ), ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β → (∀ u, 2 ≤ |u| → β u = 0) → (∀ u < 0, β u = 0) → ∀ κ < 1 / 2,
    ∃ C, ∀ᶠ t in atTop, ∀ L, L₀ ≤ L → L ≤ exp (t / 2) → ‖D.both (smoothed a fun u => β (L * u)) t‖ ≤ C * exp (-κ * t) := by
  obtain ⟨L₀, pos, narrow⟩ := exists_narrow D.kernel_smooth D.kernel_zero
  obtain ⟨r, rp, rad⟩ := D.kernel_compact.exists_pos_le_norm
  obtain ⟨B, b⟩ := D.kernel_compact.exists_bound_of_continuous D.kernel_smooth.continuous
  obtain ⟨K, bound⟩ := D.exists_bound
  have zero (y) : ∀ u < -r, D.kernel u * exponentialCharacter₂ y u = 0 := fun u l => by simp [rad u (by rw [norm_eq_abs]; grind)]
  obtain ⟨T, triv⟩ : ∃ T, ∀ y t, ‖D.both (smoothed a fun u => D.kernel u * exponentialCharacter₂ y u) t‖ ≤ T :=
    ⟨_, fun y _ => D.norm_both_le fun _ => norm_smoothed_le_const l (B := B) (by simpa) (zero y) _⟩
  refine ⟨L₀, pos, fun β d z neg κ k => ?_⟩
  obtain ⟨C, narrow⟩ := narrow β d z
  refine ⟨C * max |K| T, ?_⟩
  filter_upwards [bound, H _ (sub_pos.2 k), eventually_ge_atTop 0] with t bound H tp L lo hi
  obtain ⟨J, s, c, x, e⟩ := D.exists_sum a (-r) t
  have lp := pos.trans_le lo
  rw [e _ fun u l => neg _ (by nlinarith), mul_assoc]
  refine narrow L (exp_pos (-t)).le (by simpa) lo (by grw [hi, sq, ← exp_add, ← exp_add]; simp) fun y => ?_
  rw [← e _ (zero y)]
  obtain w | w := le_total |y| (exp t)
  · grw [bound a _ y fun _ _ _ _ => H _ _ _ w, mul_assoc, ← exp_add, ← le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity), ← le_max_left, ← le_abs_self]
    apply le_of_eq; ring_nf
  grw [triv, mul_assoc, ← le_mul_of_one_le_right (by positivity) ?_, ← le_max_right]
  grw [← sq_abs, ← w, ← le_add_of_nonneg_left zero_le_one, sq, ← exp_add, ← exp_add, ← exp_add]
  exact one_le_exp (by nlinarith)

theorem exists_edge {κ : ℝ} (k : κ ∈ Set.Ioo 0 (1 / 2)) : ∃ C, ∀ᶠ t in atTop, ∀ L, 1 ≤ L → exp (κ * t) ≤ L → ‖D.both (sums a) t - D.both (smoothed a (smoothStep₂ L)) t‖ ≤ C * exp (-κ * t) := by
  obtain ⟨K, kp, koch⟩ := (small_cheb κ k).exists_pos
  obtain ⟨r, gap⟩ := Finite.exists_le (-D.gap ·)
  refine ⟨(∑ x, ‖D.weight x‖) * (A * (1 + 2 * K * exp (κ * (r + 1)))), ?_⟩
  filter_upwards [(tendsto_shift (-(r + 1))).eventually (eventually_forall_ge_atTop.2 koch.bound)] with t koch L one large
  have pos := one_pos.trans_le one
  replace koch (u) (h : t - (r + 1) ≤ u) : |cheb u - 1| ≤ K * (exp (κ * (r + 1)) * exp (-κ * t)) := by
    refine (Complex.norm_real _).ge.trans ((koch u h).trans ?_)
    rw [norm_eq_abs, abs_exp, ← exp_add]; gcongr; nlinarith [k.1]
  rw [← both_sub, mul_assoc]
  refine D.norm_both_le fun x => ?_
  rw [sums_eq, ← smoothed_sub (α := 0) (fun u h => by simp [step, h]) (ramp_eq_zero_of_neg pos), mul_assoc]
  refine (norm_smoothed_le l (B := 1) (B' := 1) (α := 0) (β := L⁻¹) (fun u => ?_) _).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (l 0)))
  · rw [smoothStep₂, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, step, step]
    split_ifs with x y y
    · simp [smoothTransition.one_of_one_le ((inv_le_iff_one_le_mul₀' pos).1 y)]
    · have := smoothTransition.nonneg (L * u); have := smoothTransition.le_one (L * u); grind
    · exact (x ((inv_pos.2 pos).le.trans y)).elim
    simp [smoothTransition.zero_of_nonpos (show L * u ≤ 0 by nlinarith)]
  have u := abs_le.1 (koch (t + D.gap x) (by linarith [gap x]))
  have v := abs_le.1 (koch (t + D.gap x - L⁻¹) (by linarith [gap x, inv_le_one_of_one_le₀ one]))
  have i : L⁻¹ ≤ exp (-κ * t) := by rw [neg_mul, exp_neg]; gcongr
  have : exp (-L⁻¹) ≤ 1 := by simp [pos.le]
  simp only [neg_zero, exp_zero, sub_zero, one_mul]
  nlinarith [add_one_le_exp (-L⁻¹), exp_pos (-L⁻¹)]

include H in
theorem small_both : D.both (sums a) ∈ small := by
  obtain ⟨L, pos, bumps⟩ := D.exists_bumps l H
  have smooth : ContDiff ℝ ∞ fun u => (smoothTransition u : ℂ) := Complex.ofRealCLM.contDiff.comp smoothTransition.contDiff
  have bump {φ : ℝ → ℝ} (d : ContDiff ℝ ∞ φ) (neg : ∀ u < 0, φ u ≤ 0) (one : ∀ u ≥ 2, 1 ≤ φ u) :=
    have z : ∀ u < 0, (smoothTransition (φ u) - smoothTransition u : ℂ) = 0 := fun u h => by simp [smoothTransition.zero_of_nonpos, h.le, neg u h]
    bumps (fun u => smoothTransition (φ u) - smoothTransition u) ((smooth.comp d).sub smooth) (fun u h => (le_abs.1 h).elim
      (fun h => by simp [smoothTransition.one_of_one_le, one u h, one_le_two.trans h]) fun h => z u (by linarith)) z
  let G (L) := D.both (smoothed a (smoothStep₂ L))
  have first : G L ∈ small := by
    refine small_of_contracts (μ := exp (-L⁻¹)) (inv_pos.2 pos) (by rw [Complex.norm_real, norm_eq_abs, abs_exp]) (isBigO_one_iff ℝ |>.2 (isBoundedUnder_of
      ⟨_, fun _ => D.norm_both_le fun _ => norm_smoothed_le_const l (B := 1) (by simp [smoothStep₂, abs_of_nonneg, smoothTransition.nonneg, smoothTransition.le_one]) (ramp_eq_zero_of_neg pos) _⟩)) ?_
    suffices (fun t => exp (-L⁻¹) * G L (t + -L⁻¹) - G L t) ∈ small by convert neg_mem (invariant_small L⁻¹ this) using 1; ext; simp
    intro κ k
    obtain ⟨C, h⟩ := bump (φ := (· - 1)) (by fun_prop) (by grind) (by grind) κ k.2
    refine .of_bound C ?_
    filter_upwards [h, (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).eventually_ge_atTop L] with t h le
    rw [norm_eq_abs, abs_exp]
    convert h L le_rfl le using 2
    have (t : ℝ) := smoothed_sub (a := a) (g := fun u => smoothStep₂ L (u + -L⁻¹)) (α := L⁻¹) (fun u h => ramp_eq_zero_of_neg pos _ (by linarith)) (ramp_eq_zero_of_neg pos) t
    simp only [smoothed_shift] at this
    simp only [G, both_apply, mul_sum, ← sum_sub_distrib, mul_left_comm (exp _ : ℂ), ← mul_sub, add_right_comm t (-L⁻¹), ← this]
    simp [smoothStep₂, mul_add, pos.ne', sub_eq_add_neg]
  refine (small.sub_mem_iff_left first).1 fun κ k => ?_
  obtain ⟨κ', lt, k'⟩ := exists_between k.2
  obtain ⟨C, h⟩ := bump (φ := (2 * ·)) (by fun_prop) (by grind) (by grind) κ' k'
  obtain ⟨E, edge⟩ := D.exists_edge l k
  have grow {c : ℝ} (z : 0 < c) (x) := (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop z)).eventually_ge_atTop x
  refine .of_bound (E + |C| * (log 2)⁻¹) ?_
  filter_upwards [h, edge, grow one_half_pos L, grow (sub_pos.2 k.2) 2, eventually_ge_atTop 0, eventually_ge_atTop (-2 * log L),
    (isLittleO_pow_exp_pos_mul_atTop 1 (sub_pos.2 lt)).bound one_pos] with t h edge le two tp late poly
  simp only [Function.comp, id, one_div_mul_eq_div, pow_one, norm_eq_abs, abs_exp, one_mul] at le two poly ⊢
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near ((one_le_div pos).2 le) one_lt_two
  rw [le_div_iff₀ pos] at lo
  rw [div_lt_iff₀ pos, show t / 2 = (1 / 2 - κ) * t + κ * t by ring, exp_add, pow_succ] at hi
  have large : exp (κ * t) ≤ 2 ^ n * L := by nlinarith [exp_pos (κ * t)]
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (edge _ ((one_le_exp (mul_nonneg k.1.le tp)).trans large) large) ?_)
  have count : n ≤ exp ((κ' - κ) * t) / log 2 := by
    have := (log_le_iff_le_exp (by positivity)).2 lo
    rw [log_mul (by positivity) pos.ne', log_pow] at this
    rw [le_div_iff₀ (by positivity)]; linarith [le_abs_self t]
  have := sum_range_sub (fun j => G (2 ^ j * L) t) n
  rw [pow_zero, one_mul] at this
  refine this ▸ (norm_sum_le_of_le (n := fun _ => |C| * exp (-κ' * t)) _ fun j m => ?_).trans ?_
  · grw [← le_abs_self]
    convert h (2 ^ j * L) (le_mul_of_one_le_left pos.le (one_le_pow₀ one_le_two)) (.trans (by gcongr; exacts [one_le_two, (mem_range.1 m).le]) lo) using 2
    simp only [G, ← both_sub, ← smoothed_sub (ramp_eq_zero_of_neg (L := 2 ^ _ * L) (by positivity)) (ramp_eq_zero_of_neg (L := 2 ^ j * L) (by positivity))]
    simp only [smoothStep₂, pow_succ', mul_assoc]
  grw [sum_const, card_range, nsmul_eq_mul, count, show -κ * t = (κ' - κ) * t + -κ' * t by ring, exp_add]; apply le_of_eq; ring

end Datum

theorem irrational_log {p : ℕ} (a : p.Prime) (b : q.Prime) (ne : p ≠ q) : Irrational (log q / log p) := by
  rintro ⟨r, e⟩
  have x := log_pos (Nat.one_lt_cast.2 a.one_lt)
  obtain ⟨n, h⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (le_of_le_of_eq (by positivity) e.symm)))
  rw [Rat.cast_def, h, div_eq_div_iff (by positivity) x.ne', mul_comm (log q), Int.cast_natCast, ← log_pow, ← log_pow] at e
  have : p ^ n = q ^ r.den := mod_cast log_injOn_pos (Set.mem_Ioi.2 (pow_pos (Nat.cast_pos.2 a.pos) _)) (Set.mem_Ioi.2 (pow_pos (Nat.cast_pos.2 b.pos) _)) e
  exact ne (Nat.prime_eq_prime_of_dvd_pow b a (this ▸ dvd_pow_self q r.den_ne_zero)).symm

theorem regular_of_sharp (l : ∀ p, ‖a p‖ ≤ A) (h : {q : ℕ | q.Prime ∧ Sharp a q}.Nontrivial) : a ∈ regular :=
  let ⟨_, ⟨p, D, d⟩, _, ⟨q, E, e⟩, ne⟩ := h; have x := D.isRecurrence p.ne_zero; have y := E.isRecurrence q.ne_zero
  regular_of_two (log_pos (Nat.one_lt_cast.2 p.one_lt)) (irrational_log p q ne) x.1 x.2 y.1 y.2 (sums_slow l) (D.small_both l d) (E.small_both l e)

end GaussianTensorProducts.Zeros
