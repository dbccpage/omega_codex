import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.DiagonalTerms
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Recurrence

noncomputable section
namespace Automorphic.Fourth.Switch
open NumberField Finset Module Filter
open Family (box ball mem_box mem_ball)
open Real (exp log)
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

def total (m : ℝ) : ℝ := ∑ q ∈ box F 1 (m / finrank ℚ F), gate m q

theorem exp_div_pow (m : ℝ) : exp (m / finrank ℚ F) ^ finrank ℚ F = exp m := by
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by linarith [one_le_degree F])]

theorem total_le : ∃ C ≥ 0, ∀ m ≥ 0, total F m ≤ C * exp m := ⟨(3 * exp 1) ^ finrank ℚ F, by positivity, fun m p => by
  grw [total, sum_le_card_nsmul _ (gate m) 1 fun _ _ => (window F).le_one, nsmul_one, Family.box, card_filter_le,
    Family.card_ball (Real.one_le_exp (by positivity)), Real.exp_add, ← mul_assoc, mul_pow, exp_div_pow]⟩

theorem le_total : ∃ c > 0, ∀ᶠ m in atTop, c * exp m ≤ total F m := by
  obtain ⟨c, p, h⟩ := le_card_ball F
  refine ⟨(c / 8) ^ finrank ℚ F, by positivity, ?_⟩
  have t : Tendsto (fun m => exp (m / finrank ℚ F) / 8) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by linarith [one_le_degree F]))).atTop_div_const (by simp)
  filter_upwards [t.eventually h, t.eventually_ge_atTop 1] with m h o
  set Y := exp (m / finrank ℚ F) with e
  have Y0 : 0 < Y := Real.exp_pos _
  have one (μ : 𝓞 F) (b : μ ∈ ball F (Y / 8)) : gate m (μ + ⌊Y⌋₊ : 𝓞 F) = 1 :=
    (window F).one_of_mem_closedBall <| (dist_pi_le_iff (window F).rIn_pos.le).2 fun v => by
      have : scaled m (μ + ⌊Y⌋₊ : 𝓞 F) v - 1 = (v.embedding μ + (⌊Y⌋₊ - Y : ℝ)) / Y := by
        rw [scaled, ← e, div_sub_one (mod_cast Y0.ne')]; simp [add_sub_assoc]
      grw [dist_eq_norm, Pi.one_apply, this, norm_div, norm_add_le, v.norm_embedding_eq, mem_ball.1 b v, Complex.norm_of_nonneg Y0.le,
        Complex.norm_real, Real.norm_eq_abs, Nat.abs_floor_sub_le Y0.le, div_le_iff₀ Y0]
      simp only [window]; linarith
  grw [← exp_div_pow F m, ← mul_pow, ← e, div_mul_eq_mul_div, mul_div_assoc, h, cast_card]
  exact sum_le_sum_of_injOn (· + ⌊Y⌋₊) (add_left_injective _).injOn (image_subset_iff.2 fun μ b => mem_box_of_cutoff_ne_zero (by simp [one μ b]))
    (fun μ b => (one μ b).ge) fun _ _ _ => (window F).nonneg

variable {F} (a : Ideal (𝓞 F) → ℂ) (𝔞 : Ideal (𝓞 F)) (g : ℝ → ℂ)

def whole (m y : ℝ) : ℂ := ∑ q ∈ box F 1 (m / finrank ℚ F), gate m q * variance a 𝔞 g y (𝔞 * .span {q})

theorem off_eq_sub (m y) : off a 𝔞 g m y = whole a 𝔞 g m y - total F m * variance a 𝔞 g y ⊥ := by
  simp only [off, whole, total, mul_sub, sum_sub_distrib, Complex.ofReal_sum, sum_mul]

variable {a 𝔞 g}

theorem whole_le (h : Long a 𝔞 g) : ∃ C ≥ 0, ∀ (m : ℕ) (J : Finset ℕ),
    ∑ j ∈ J, exp j * ‖whole a 𝔞 g m (m + j)‖ ≤ C * (1 + mass a (1.505 * (m + finrank ℚ F))) := by
  obtain ⟨C, h⟩ := h
  refine ⟨#(ball F (exp (2 * 1))) * exp (finrank ℚ F) ^ 3 * |C|, by positivity, fun m J => ?_⟩
  have le (y) : ‖whole a 𝔞 g m y‖ ≤ exp (finrank ℚ F - m) * (#(ball F (exp (2 * 1))) *
      ∑ 𝔮 ∈ ideals F (exp (m + finrank ℚ F)), 𝔮.absNorm * ‖variance a 𝔞 g y (𝔞 * 𝔮)‖) := by
    have z {q} (b : q ∈ box F 1 (m / finrank ℚ F)) : Ideal.span {q} ≠ ⊥ := by simpa using (mem_box.1 b).1
    grw [← sum_fibres_le (s := box F 1 (m / finrank ℚ F)) (fun q => Ideal.span {q}) (fun _ => by positivity)
      (fun q b => mem_ideals.2 ⟨z b, Real.le_exp_of_log_le (show pos q ≤ _ by linarith [abs_le.1 (abs_pos_sub b)])⟩)
      fun 𝔮 => Nat.cast_le.2 (card_generators 1 _ 𝔮), mul_sum]
    refine norm_sum_le_of_le _ fun q b => ?_
    rw [norm_mul, ← mul_assoc, ← Real.exp_log (absNorm_pos (z b)), ← pos, ← Real.exp_add, gate, Complex.norm_of_nonneg (window F).nonneg]
    gcongr
    exact (window F).le_one.trans (Real.one_le_exp (by linarith [abs_le.1 (abs_pos_sub b)]))
  have p := zero_le_mass a (1.505 * (m + finrank ℚ F))
  specialize h (m + finrank ℚ F) (by positivity) (J.map (addLeftEmbedding m))
  grw [le_abs_self C, sum_map] at h
  replace h := mul_le_mul_of_nonneg_left h (a := #(ball F (exp (2 * 1))) * exp (finrank ℚ F) / exp m ^ 2) (by positivity)
  rw [mul_sum] at h
  refine (sum_le_sum fun j _ => ?_).trans (h.trans_eq (by simp only [two_mul (_ + _ : ℝ), Real.exp_add]; field_simp))
  grw [le]
  exact le_of_eq (by simp only [variance, addLeftEmbedding_apply, Nat.cast_add, Real.exp_add m j, Real.exp_sub]; field_simp)

theorem window_le (w : Weight a g) (n : 𝔞 ≠ ⊥) (lo : Long a 𝔞 g) (sh : Short a 𝔞 g) :
    ∃ C, ∀ᶠ u : ℕ in atTop, ∑ k ∈ Ico (603 * u) (604 * u), diagonal a 𝔞 g k ≤ C * (1 + mass a (603 * u)) := by
  obtain ⟨l, kills, S, S1, stable⟩ := exists_kills
  obtain ⟨R, R0, recur⟩ := recurrence sh w.compact n kills
  obtain ⟨W, W0, wh⟩ := whole_le lo
  obtain ⟨D, D0, d, di⟩ := sum_diagonal_le 𝔞 w
  obtain ⟨T, T0, up⟩ := total_le F
  obtain ⟨c, c0, low⟩ := le_total F
  refine ⟨(W + S * (6 * (W + T * D) + 10 * R)) / c, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (r := (400 : ℝ)) (by simp)).eventually low,
    eventually_ge_atTop (d + 2 * finrank ℚ F + 5)] with u low big
  set X := 1 + mass a (603 * u) with eX
  have X1 : 1 ≤ X := by linarith [zero_le_mass a (603 * u)]
  let J := Ico (203 * u) (204 * u)
  have nt (m j : ℝ) : exp j * ‖total F m * variance a 𝔞 g (m + j) ⊥‖ = total F m / exp m * diagonal a 𝔞 g (m + j) := by
    rw [norm_mul, Complex.norm_of_nonneg (r := total F m) (sum_nonneg fun _ _ => (window F).nonneg), diagonal, Real.exp_add]; field_simp
  have d0 (y) : 0 ≤ diagonal a 𝔞 g y := by unfold diagonal; positivity
  replace wh (m : ℕ) (le : m ≤ 400 * u) : ∑ j ∈ J, exp j * ‖whole a 𝔞 g m (m + j)‖ ≤ W * X := by
    grw [wh, monotone_mass a (b := 603 * u) (by rify at le big; linarith [d.cast_nonneg (α := ℝ), one_le_degree F])]
  have first (m : ℕ) (le : m ≤ 390 * u + 5) : ∑ j ∈ J, exp j * ‖off a 𝔞 g m (m + j)‖ ≤ W * X + T * (D * X) := by
    have : ∑ j ∈ J, diagonal a 𝔞 g (m + j) ≤ D * X := by
      simp only [← Nat.cast_add]
      grw [sum_Ico_add (fun k : ℕ => diagonal a 𝔞 g k), sum_le_sum_of_subset_of_nonneg (t := range (602 * u)) (by grind) fun _ _ _ => d0 _, di,
        monotone_mass a (b := 603 * u) (by norm_cast; omega)]
      gcongr; linarith
    grw [← wh m (by omega), ← this, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := d0 (m + j)
    grw [off_eq_sub, norm_sub_le, mul_add, nt, up m (by simp), mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  have next (j) (m : j ∈ J) : exp j * ‖off a 𝔞 g (400 * u) (400 * u + j)‖ ≤
      S * (∑ i ∈ range 6, exp j * ‖off a 𝔞 g (390 * u + i : ℕ) ((390 * u + i : ℕ) + j)‖ + 10 * R / u) := by
    have j0 : (203 * u : ℝ) ≤ j := mod_cast (mem_Ico.1 m).1
    have j1 : (j : ℝ) < 204 * u := mod_cast (mem_Ico.1 m).2
    have u0 : (0 : ℝ) < u := by norm_cast; omega
    let f (i : ℕ) := off a 𝔞 g (390 * u + i : ℕ) ((390 * u + i : ℕ) + j)
    have := stable f (10 * u) (∑ i ∈ range 6, ‖f i‖) (by positivity) (R * exp (-1.04 * j)) (by positivity)
      (fun i le => single_le_sum (fun i _ => norm_nonneg (f i)) (by grind)) fun k => by
        convert recur j (by simp) (390 * u + k) (by linarith [k.cast_nonneg (α := ℝ)]) using 4
        simp only [f]; push_cast; ring_nf
    have small : exp j * (u * exp (-1.04 * j)) ≤ 1 / u := by
      rw [le_div_iff₀ u0]
      have : (u : ℝ) ≤ exp u := by linarith [Real.add_one_le_exp (u : ℝ)]
      refine le_trans (b := exp j * (exp u * exp (-1.04 * j)) * exp u) (by gcongr) ?_
      simp only [← Real.exp_add, Real.exp_le_one_iff]; linarith
    rw [show f (10 * u) = off a 𝔞 g (400 * u) (400 * u + j) by simp only [f]; push_cast; ring_nf] at this
    grw [this, ← mul_sum, Nat.cast_mul]
    linear_combination 10 * mul_le_mul_of_nonneg_left small (a := S * R) (by positivity)
  have last : ∑ j ∈ J, exp j * ‖off a 𝔞 g (400 * u) (400 * u + j)‖ ≤ S * (6 * (W * X + T * (D * X)) + 10 * R * X) := by
    grw [sum_le_sum next, ← mul_sum, sum_add_distrib, sum_comm, sum_le_sum (s := range 6) fun i m => first (390 * u + i) (by grind),
      sum_const, sum_const, show #J = u by simp only [J, Nat.card_Ico]; omega, nsmul_eq_mul, nsmul_eq_mul,
      mul_div_cancel₀ _ (by norm_cast; omega), ← le_mul_of_one_le_right (a := 10 * R) (by positivity) X1]
    simp
  have : c * ∑ k ∈ Ico (603 * u) (604 * u), diagonal a 𝔞 g k ≤
      ∑ j ∈ J, (exp j * ‖whole a 𝔞 g (400 * u) (400 * u + j)‖ + exp j * ‖off a 𝔞 g (400 * u) (400 * u + j)‖) := by
    rw [show 603 * u = 203 * u + 400 * u by ring, show 604 * u = 204 * u + 400 * u by ring, ← sum_Ico_add, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := d0 (400 * u + j)
    grw [← mul_add, ← norm_sub_le, off_eq_sub, sub_sub_cancel, nt, ← low]; simp
  specialize wh _ le_rfl
  rw [sum_add_distrib] at this
  push_cast at wh
  rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith

theorem le_pow_of_doubling {f : ℝ → ℝ} (mono : Monotone f) (p : ∀ x, 0 ≤ f x) {C} (h : ∀ᶠ x in atTop, f x ≤ C * f (0.999 * x)) :
    ∃ (C : ℝ) (B : ℕ), ∀ x ≥ 1, f x ≤ C * x ^ B := by
  obtain ⟨y, h⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1000))
  obtain ⟨B, le⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (0.999 : ℝ)) (by norm_num) (by norm_num)).const_mul |C|).eventually_le_const
    (u := 1) (by simp) |>.exists
  suffices ∀ n : ℕ, ∀ x ≥ (1 : ℝ), x ≤ n → f x ≤ f y * x ^ B from ⟨_, B, fun x o => this _ x o (Nat.le_ceil x)⟩
  intro n
  induction n with intro x o l <;> push_cast at l
  | zero => linarith
  | succ n ih =>
    obtain s | s := _root_.le_total x y
    · exact (mono s).trans (le_mul_of_one_le_right (p y) (one_le_pow₀ o))
    obtain ⟨h, s⟩ := h x s
    have := p (0.999 * x)
    have := p y
    grw [h, le_abs_self C, ih _ (by linarith) (by linarith), mul_pow]
    linear_combination f y * x ^ B * le

theorem mass_le_pow (w : Weight a g) (h : ∀ 𝔞 ≠ ⊥, Long a 𝔞 g ∧ Short a 𝔞 g) : ∃ (C : ℝ) (B : ℕ), ∀ x ≥ 1, mass a x ≤ C * x ^ B := by
  obtain ⟨D, le⟩ := mass_le_diagonal w
  choose! C ev using fun 𝔞 n => window_le w n (h 𝔞 n).1 (h 𝔞 n).2
  have t : Tendsto (fun x : ℝ => ⌊0.999 * x / 603⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_id.const_mul_atTop (by norm_num)).atTop_div_const (by simp))
  obtain ⟨C, B, h⟩ := le_pow_of_doubling ((monotone_mass a).const_add 1) (fun x => by linarith [zero_le_mass a x])
    (C := |1 + exp D * ∑ 𝔞 ∈ ideals F (exp D), C 𝔞|) <| by
      filter_upwards [t.eventually ((eventually_all_finset (ideals F (exp D))).2 fun 𝔞 m => ev 𝔞 (mem_ideals.1 m).1), eventually_ge_atTop 0,
        eventually_ge_atTop (2000 * (D + 605))] with x ev p big
      have l := Nat.floor_le (a := 0.999 * x / 603) (by positivity)
      have r := Nat.lt_floor_add_one (0.999 * x / 603)
      generalize ⌊0.999 * x / 603⌋₊ = u at *
      have := zero_le_mass a (603 * u)
      grw [← monotone_mass a (show 603 * u ≤ 0.999 * x by linarith), ← le_abs_self,
        monotone_mass a (show x ≤ (604 * u : ℕ) - D - 1 by push_cast; linarith), le (603 * u), sum_le_sum ev, ← sum_mul]
      push_cast; linarith
  exact ⟨C, B, fun x o => by linarith [h x o]⟩

end Automorphic.Fourth.Switch
