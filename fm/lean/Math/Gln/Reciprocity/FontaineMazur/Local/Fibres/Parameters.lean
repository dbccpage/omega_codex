import Gln.Reciprocity.FontaineMazur.Local.Fibres.BaseDivisorFibres
import Gln.Reciprocity.FontaineMazur.Local.Fibres.BaseDivisors

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Core

open Cover FontaineMazurTheory.Fibres Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {z : Marking G g} {N : ℝ → ℝ} {U : G.Sub}
  {𝒞 : T.Curves G g} {M M' d W R e e' u u' : ℝ}

theorem mul_pow_le (two : 2 ≤ M) {a : ℝ} (m k : ℕ) (h : a ≤ 2 ^ k := by norm_num) : a * M ^ m ≤ M ^ (k + m) := by
  grw [h, pow_add, two]

theorem avoids_smul (h : z.Avoids (base N)) (a : ℝ) : z.Avoids (base (a • N)) := fun i x =>
  (h i x).imp_right (mul_eq_zero_of_right a)

section

variable (bounded : 𝒞.BoundedBy M) (size : z.HasSize M)
include bounded size

theorem exists_setup (hd : M ^ 2 ≤ d) (hW : 32 * d ≤ W) (levels : z.HasLevels U d R (𝒞.curve d)) (hR : R ≤ W ^ 2)
    (null : NearlyNull (W ^ 20)⁻¹ e N) (avoids : z.Avoids (base N)) (he : e ≤ e') (high : exp z.high ≤ e') :
    ∃ V, Setup 𝒞 z M d W⁻¹ (W ^ 170 * e') N U V := by
  have two := bounded.two_le
  have Md : M ≤ d := by nlinarith
  have d2 := two.trans Md; have e0 := (exp_pos _).trans_le high
  have dW : d ≤ W := by linarith
  have W1 : 1 ≤ W := by linarith
  have pow (m n : ℕ) (h : m ≤ n) := pow_le_pow_right₀ W1 h
  have (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    have t0 : 0 ≤ t * d := mul_nonneg ht.1 (by positivity)
    have t1 : t * d ≤ W := by nlinarith [ht.2]
    levels (R' := W ^ 24) (θ := W⁻¹) (e := W ^ 2 * e') (hR.trans (pow _ _ (by simp))) (null.isTest.smul (t * d))
      (smul_nonneg t0 null.nonneg) (avoids_smul avoids _)
      (by rw [Weil.deg_smul, null.deg_eq]; linarith [pow 1 24 (by simp)]) ⟨by positivity, inv_le_one_of_one_le₀ W1⟩
      (high.trans (le_mul_of_one_le_left e0.le (one_le_pow₀ W1))) (by grw [Weil.Q_smul, null.Q_le, he, t1]) fun u => by
        grw [Weil.zeroTerm_smul, null.zeroTerm_le, he, t1, ← pow 2 20 (by simp), mul_add]
        exact add_le_add (le_of_eq (by field_simp)) (by gcongr; nlinarith)
  choose! V le level val_le using this
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, W ^ 23 ≤ m ∧ m ≤ 2 * W ^ 23 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith [pow 0 23 (by simp)])⟩
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m₁
  refine ⟨V, bounded, size, hd, by positivity, (div_le_one (by positivity)).2 (by linarith), by positivity, null.isTest,
    null.nonneg, null.deg_eq, fun t ht => by convert level t ht using 1; ring, m,
    (one_le_div (by positivity)).2 (by linarith [pow 1 23 (by simp)]), fun u => ?_,
    fun t ht => ⟨le_inf (level t ht).le (le t ht), le_of_mul_le_mul_left ((val_le t ht).trans ?_) (by positivity)⟩⟩
  · grw [(inv_mul_le_one₀ (by positivity)).1 (null.mul_le u), dW, ← m₁]; exact le_of_eq (by field_simp)
  · grw [mul_add, add_le_add_iff_left, ← d2, m₂]; exact le_of_eq (by field_simp)

theorem exists_setup_sq (hW : M ^ 7 ≤ W) (null : NearlyNull (W ^ 20)⁻¹ e N) (avoids : z.Avoids (base N)) (he : e ≤ e')
    (high : exp z.high ≤ e') :
    ∃ U V, Setup 𝒞 z M (M ^ 2) W⁻¹ (W ^ 170 * e') N U V ∧ 1 + z.mean / M ^ 2 - W⁻¹ ≤ val U := by
  have two := bounded.two_le
  replace hW : 32 * M ^ 2 ≤ W := (mul_pow_le two 2 5).trans hW
  have four : 4 ≤ W := by nlinarith
  have d0 : 0 < M ^ 2 := by positivity
  obtain ⟨U, levels, le⟩ := z.exists_hasLevels (𝒞.isCurve d0) bounded.conductor size two (R := 4 * W) (by nlinarith)
  obtain ⟨V, H⟩ := exists_setup bounded size le_rfl hW levels (by nlinarith) null avoids he high
  exact ⟨U, V, H, le_of_mul_le_mul_left (le_of_eq_of_le (by field_simp) le) d0⟩

theorem limitAbove_le (hd : M ^ 2 ≤ d) (levels : z.HasLevels U d R (𝒞.curve d)) (test : Weil.IsTest N) (nonneg : 0 ≤ N)
    (avoids : z.Avoids (base N)) (pos : 0 < Weil.deg N) (le : Weil.deg N ≤ d) :
    z.limitAbove T (Weil.deg N - d) + d * val U ≤ d * val (G.tensor.left (𝒞.curve d (base N)) ⊓ U) + d + z.mean := by
  have d0 := pos.trans_le le
  have lim := (tendsto_inv_atTop_zero.const_mul (78 * d)).const_add
    (d * val (G.tensor.left (𝒞.curve d (base N)) ⊓ U) + d + z.mean)
  rw [mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_inv_pow.eventually (eventually_nearlyNull (test.smul (Weil.deg N)⁻¹)
    (smul_nonneg (by positivity) nonneg) (by rw [Weil.deg_smul, inv_mul_cancel₀ pos.ne'])), eventually_ge_atTop (32 * d),
    (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop R] with W ⟨e, null⟩ hW hR
  obtain ⟨V, H⟩ := exists_setup bounded size hd hW levels hR null (avoids_smul avoids _) le_sup_left le_sup_right
  have := H.limitAbove_le ⟨div_pos pos d0, (div_le_one d0).2 le⟩
  rwa [div_mul_cancel₀ _ d0.ne', smul_inv_smul₀ pos.ne', mul_sub_one, mul_div_cancel₀ _ d0.ne'] at this

end

theorem radius_le (two : 2 ≤ M) : 8 * M * (2 / M ^ 10) ≤ 1 ∧ (M ^ 12)⁻¹ ≤ 2 / M ^ 10 / 2 ∧
    40 * M ^ 2 * (2 / M ^ 10) ≤ M⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two two _)

theorem eventually_far : ∀ᶠ W : ℝ in atTop, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M M' u : ℝ}, 𝒞.BoundedBy M → z.HasSize M →
    M ≤ M' → M' ^ 38 ≤ W → W ^ 600 * exp z.high ≤ exp u →
    volume {x ∈ strip u (u + 1) | ¬z.IsFibre T 𝒞.bad x (z.eta T x) (M ^ 12)⁻¹ (exp u) (exp u / M ^ 12) M⁻¹ M'⁻¹} ≤
      .ofReal M'⁻¹ := by
  obtain ⟨B, c, c0, wide⟩ := exists_wide_bounded
  obtain ⟨c', c0', primes⟩ := abs_integral_mean_eta_sub_le
  filter_upwards [tendsto_inv_pow.eventually wide, eventually_ge_atTop 1, eventually_ge_atTop (c' * B),
    eventually_ge_atTop ((100 / c) ^ 2)] with W ⟨N, null, supp, large, sup, var⟩ W1 hB hc
  intro K _ _ Λ G g T 𝒞 z M M' u bounded size le hW far
  have two := bounded.two_le; have two' := two.trans le
  have B0 := (abs_nonneg _).trans (sup 0)
  have pow (n : ℕ) (h : n ≤ 38) : M' ^ n ≤ W := (pow_le_pow_right₀ (by linarith) h).trans hW
  have powM (n : ℕ) (h : n ≤ 38) : M ^ n ≤ W := by grw [le, pow n h]
  have low (v) (ne : N (v - u) ≠ 0) : exp u / W ^ 400 ≤ exp v := by
    have := (supp (v - u) ne).trans (exp_le_exp.2 (sub_le_self _ zero_le_one))
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at this
    exact le_of_eq_of_le (by ring) this
  have low' (v) (ne : N (v - u) ≠ 0) : W ^ 200 * exp z.high ≤ exp v := by
    grw [← low v ne, ← far]; exact le_of_eq (by field_simp)
  have beyond (v) (ne : N (v - u) ≠ 0) : M * exp z.high < exp v := by
    grw [← low' v ne, ← le_self_pow₀ W1 (by simp), ← powM 2 (by simp)]; gcongr; nlinarith
  obtain ⟨U, V, H, hU⟩ := exists_setup_sq bounded size (powM 7 (by simp)) (null.translate u) (e' := exp u / W ^ 600)
    (fun i x => by
      by_contra! h
      nlinarith [beyond _ h.2, exp_le_exp.2 (z.mem_range h.1).2, exp_pos z.high])
    (le_of_eq (by ring)) ((le_div_iff₀' (by positivity)).2 far)
  obtain ⟨r₁, r₂, r₃⟩ := radius_le two
  refine (H.far (e := (M' ^ 18)⁻¹) hU c0 (fun v hv => large (v - u) (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩))
    (fun v ne => ⟨beyond v ne, ?_⟩) ?_ ?_ ?_ r₁ r₂ (by positivity) (le_of_eq (by field_simp)) ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · grw [← low v ne, pow_le_pow_right₀ W1 (show 170 ≤ 199 by simp)]; exact le_of_eq (by field_simp)
  · have := le_of_abs_le (primes T size.toHasOrder H.isTest (fun v => sup (v - u)) (by
      change ∫ v, |deriv (fun v => N (v - u)) v| ≤ B
      simpa only [deriv_comp_sub_const, integral_sub_right_eq_self fun v => |deriv N v|] using var)
      (u₀ := (200 : ℕ) * log W + z.high) fun v ne => by
        rw [← exp_le_exp, exp_add, exp_nat_mul, exp_log (by positivity)]; exact low' v ne)
    rw [show (z.high - ((200 : ℕ) * log W + z.high)) / 20 = -((10 : ℕ) * log W) by push_cast; ring, exp_neg, exp_nat_mul,
      exp_log (by positivity), H.deg_eq, one_mul, sub_le_iff_le_add'] at this
    grw [this, size.span_le, hB, ← pow_le_pow_right₀ W1 (show 2 ≤ 10 by simp)]
    exact le_of_eq (by field_simp)
  · grw [← pow 23 (by simp), ← mul_pow_le two' (a := 18) 18 5]; exact le_of_eq (by field_simp)
  · grw [← one_div, ← pow_le_pow_right₀ (one_le_two.trans two') (show 10 ≤ 18 by simp)]; gcongr; simp
  · have : 3 * M * exp z.high ≤ exp u / M ^ 12 * M⁻¹ / 2 := by
      grw [← far, ← le_self_pow₀ W1 (n := 600) (by simp), ← powM 17 (by simp), ← mul_pow_le two (a := 6) 14 3]
      exact le_of_eq (by field_simp; norm_num)
    linear_combination this + exp u / M ^ 12 / 2 * r₃
  · grw [← mul_pow_le two' (a := 6) 15 3]
    calc _ ≤ 6 * M' ^ 2 * (6 * M' ^ 15)⁻¹ * exp u := by gcongr
      _ = exp u / M' ^ 12 * M'⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  · have : 100 / c * M' ^ 19 ≤ W := by linear_combination (hc + hW + sq_nonneg (100 / c - M' ^ 19)) / 2
    grw [← this]; exact le_of_eq (by field_simp)

theorem eventually_near : ∀ᶠ W : ℝ in atTop, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M u u' : ℝ}, 𝒞.BoundedBy M → z.HasSize M →
    M ^ 38 ≤ W → u' ≤ u + 1 → (∀ i x, x.u ∈ Icc (u - M⁻¹) (u' + M⁻¹) → z.divisor i x = 0) →
    volume {x ∈ strip u u' | ¬∃ h : RealFiltration G.Sub, h.IsBounded (M ^ 2) ∧ z.mean - M⁻¹ ≤ h.mean ∧
      HtLE h (W ^ 600 * (exp u + exp z.high)) ∧ z.IsFibre T 𝒞.bad x h (M ^ 12)⁻¹ (W ^ 600 * (exp u + exp z.high))
        (exp u / M ^ 12) M⁻¹ (W ^ 600 * (1 + exp (z.high - u)))} ≤ .ofReal M⁻¹ := by
  filter_upwards [eventually_exists_plateau, eventually_ge_atTop 8] with W plateau W8
  intro K _ _ Λ G g T 𝒞 z M u u' bounded size hW short avoids
  rcases le_total u' u with le | le
  · exact (measure_mono (sep_subset _ _)).trans (by simp [volume_strip, ENNReal.ofReal_of_nonpos (sub_nonpos.2 le)])
  have two := bounded.two_le
  have W1 : 1 ≤ W := by linarith
  have pow (n : ℕ) (h : n ≤ 38) : M ^ n ≤ W := (pow_le_pow_right₀ (by linarith) h).trans hW
  have inv : W⁻¹ ≤ M⁻¹ := by gcongr; simpa using pow 1
  obtain ⟨N, null, supp, large⟩ := plateau (u' - u) ⟨by linarith, by linarith⟩
  rw [show 1 + exp (z.high - u) = (exp u + exp z.high) / exp u by rw [exp_sub]; field_simp]
  have b₁ : exp u ≤ exp u + exp z.high := by simp [exp_nonneg]
  have b₂ : exp z.high ≤ exp u + exp z.high := by simp [exp_nonneg]
  generalize exp u + exp z.high = b at b₁ b₂
  have b0 := (exp_pos u).trans_le b₁
  obtain ⟨U, V, H, hU⟩ := exists_setup_sq bounded size (pow 7 (by simp)) (null.translate u) (e' := b * W ^ 28)
    (fun i x => or_iff_not_imp_right.2 fun ne => avoids i x
      ⟨by linarith [(supp (x.u - u) ne).1], by linarith [(supp (x.u - u) ne).2]⟩) (by gcongr)
    (b₂.trans (le_mul_of_one_le_right b0.le (one_le_pow₀ W1)))
  refine le_trans (measure_mono fun x hx => ?_) ((H.volume_le (u := u) (u' := u') (f := fun _ => z.mean / M ^ 2)
    (c := 2⁻¹) (ε := (M ^ 3)⁻¹) hU continuous_const (by simp) (by positivity)
    (fun v hv => large (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩) (by rw [H.integral_const]; linarith [H.pos])
    (fun _ _ _ => by linarith [H.pos]) fun x _ => (H.exists_holds_law x 0).imp fun _ h => ⟨h.1, h.2.1⟩).trans
    (ENNReal.ofReal_le_ofReal ?_))
  swap
  · grw [← pow 12 (by simp), ← mul_pow_le two (a := 100 * 2) 4 8]; exact le_of_eq (by field_simp)
  obtain ⟨h, holds, bdd, ht, fibre⟩ := H.exists_fibre x
  obtain ⟨r₁, r₂, r₃⟩ := radius_le two
  have coe := coe_toNNReal _ (sq_nonneg M)
  have up : x.freq ≤ 3 * b := by grw [Pt.freq, hx.1.2, short, exp_add, exp_one_lt_three.le, mul_comm, b₁]
  have total : 2 * M ^ 2 * x.freq + 2 * (W ^ 170 * (b * W ^ 28)) ≤ W ^ 598 * b := by
    grw [up, (pow 2 (by simp)).trans (le_self_pow₀ W1 (n := 198) (by simp)), ← pow_le_pow_right₀ W1 (show 199 ≤ 598 by simp)]
    linear_combination W ^ 198 * b * W8
  have wr : 4 * W⁻¹ ≤ 2 / M ^ 10 := by
    grw [← pow 11 (by simp), ← mul_pow_le two (a := 2) 10 1]; exact le_of_eq (by field_simp; norm_num)
  refine ⟨hx.1, h, holds, lt_of_not_ge fun mean => hx.2 ⟨(M ^ 2).toNNReal • h, (bdd.smul _).mono (by rw [coe, mul_one]), ?_,
    (ht.smul _).mono ?_, fibre ?_ ?_ wr r₁ r₂ (by positivity) ?_ (le_trans (by gcongr; norm_num) r₃) ?_⟩⟩
  · grw [mean_smul, coe, ← mean]; exact le_of_eq (by field_simp)
  · grw [coe, total, pow 2 (by simp)]; exact le_of_eq (by field_simp)
  · grw [b₂, ← le_self_pow₀ W1 (by simp), ← pow 2 (by simp)]; gcongr; nlinarith only [two]
  · grw [← show W⁻¹ ≤ 2 / M ^ 10 by linarith only [wr, H.pos], pow_le_pow_right₀ W1 (show 170 ≤ 571 by simp)]
    exact le_of_eq (by field_simp)
  · grw [Pt.freq, ← hx.1.1]; exact le_of_eq (by field_simp)
  · grw [total, (pow 12 (by simp)).trans (le_self_pow₀ W1 two_ne_zero)]; exact le_of_eq (by field_simp)

end FontaineMazurTheory.Local.Core
