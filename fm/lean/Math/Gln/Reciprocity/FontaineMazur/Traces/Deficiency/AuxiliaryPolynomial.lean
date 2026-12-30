import Mathlib

noncomputable section

open Finset Real Filter Topology

namespace FontaineMazurTheory.Traces.Deficiency

variable {J : Type}

theorem abs_mul_rpow_le {x y Q ε : ℝ} (hx : x ∈ Set.Icc 1 Q) (hy : |y| ≤ ε) (a : ℝ) :
    |y * x ^ a| ≤ Q ^ ⌈a⌉₊ * ε := by
  obtain ⟨one, le⟩ := hx
  have := one.trans le
  rw [mul_comm, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  grw [rpow_le_rpow_of_exponent_le one (Nat.le_ceil a), rpow_natCast, le]

theorem exists_coeff_le (s : Finset J) (e : J → ℝ) (e₀ : ℝ) (ne : ∀ i ∈ s, e i ≠ e₀) :
    ∃ m C : ℕ, ∀ {Q ε : ℝ} (c₀ : ℝ) (c : J → ℝ) (x : ℕ → ℝ), 2 ≤ Q → (∀ k ≤ m, x k ∈ Set.Icc 1 Q) →
      (∀ k < m, x k + 1 ≤ x (k + 1)) → (∀ k ≤ m, |c₀ * x k ^ e₀ + ∑ i ∈ s, c i * x k ^ e i| ≤ ε) →
      |c₀| ≤ Q ^ C * ε := by
  induction s using Finset.cons_induction generalizing e e₀ with
  | empty =>
    refine ⟨0, ⌈-e₀⌉₊, fun c₀ c x _ mem _ small => ?_⟩
    simpa [mul_assoc, ← rpow_add (one_pos.trans_le (mem 0 le_rfl).1)] using
      abs_mul_rpow_le (mem 0 le_rfl) (small 0 le_rfl) (-e₀)
  | cons a s ha ih =>
    obtain ⟨m, C, ih⟩ := ih (fun i => e i - e a - 1) (e₀ - e a - 1) fun i hi => by
      simpa using ne i (mem_cons_of_mem hi)
    obtain ⟨C', hC'⟩ := pow_unbounded_of_one_lt (2 / |e₀ - e a|) one_lt_two
    refine ⟨2 * m + 1, C' + C + ⌈-e a⌉₊, fun {Q ε} c₀ c x two mem apart small => ?_⟩
    let g (t : ℝ) := c₀ * t ^ (e₀ - e a) + ∑ i ∈ s, c i * t ^ (e i - e a) + c a
    let g' (t : ℝ) := c₀ * (e₀ - e a) * t ^ (e₀ - e a - 1) + ∑ i ∈ s, c i * (e i - e a) * t ^ (e i - e a - 1)
    have deriv (t : ℝ) (one : 1 ≤ t) : HasDerivAt g (g' t) t := by
      have (c p : ℝ) := (hasDerivAt_rpow_const (x := t) (p := p) (.inl (by positivity))).const_mul c
      simp only [← mul_assoc] at this
      exact ((this _ _).fun_add (.fun_sum fun _ _ => this _ _)).add_const _
    have bound (k) (hk : k ≤ 2 * m + 1) : |g (x k)| ≤ Q ^ ⌈-e a⌉₊ * ε := by
      convert abs_mul_rpow_le (mem k hk) (small k hk) (-e a) using 2
      simp only [g, sum_cons, add_mul, sum_mul, mul_assoc, ← rpow_add (one_pos.trans_le (mem k hk).1),
        ← sub_eq_add_neg, sub_self, rpow_zero]
      ring
    have between (k) (hk : k ≤ m) :
        ∃ t ∈ Set.Ioo (x (2 * k)) (x (2 * k + 1)), |g' t| ≤ 2 * (Q ^ ⌈-e a⌉₊ * ε) := by
      have gap := apart (2 * k) (by omega)
      have one := (mem (2 * k) (by omega)).1
      obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope g g' ((lt_add_one _).trans_le gap)
        (fun t ht => (deriv t (one.trans ht.1)).continuousAt.continuousWithinAt)
        fun t ht => deriv t (one.trans ht.1.le)
      refine ⟨t, ht, ?_⟩
      rw [slope, abs_div]
      refine (div_le_self (abs_nonneg _) (le_abs.2 (.inl (by linarith)))).trans ((abs_sub _ _).trans ?_)
      linarith [bound (2 * k) (by omega), bound (2 * k + 1) (by omega)]
    choose! t ht slope using between
    have le := ih (c₀ * (e₀ - e a)) (fun i => c i * (e i - e a)) t two
      (fun k hk => ⟨(mem _ (by omega)).1.trans (ht k hk).1.le, (ht k hk).2.le.trans (mem _ (by omega)).2⟩)
      (fun k hk => by
        have : x (2 * k + 1 + 1) < t (k + 1) := (ht (k + 1) hk).1
        linarith [(ht k hk.le).2, apart (2 * k + 1) (by omega)]) slope
    have pos : 0 ≤ ε := (abs_nonneg _).trans (small 0 (by omega))
    rw [abs_mul, ← le_div_iff₀ (abs_sub_pos.2 (ne a (mem_cons_self _ _)).symm)] at le
    calc _ ≤ 2 / |e₀ - e a| * Q ^ C * Q ^ ⌈-e a⌉₊ * ε := le.trans_eq (by ring)
      _ ≤ _ := by rw [pow_add, pow_add]; gcongr; exact hC'.le.trans (by gcongr)

variable [Fintype J]

theorem exists_forall_coeff_le {e : J → ℝ} (injective : e.Injective) :
    ∃ C : ℕ, ∀ i₀, ∀ {Q ε : ℝ} (c : J → ℝ) (s : Finset ℕ), 2 ≤ Q → C < #s →
      (∀ x ∈ s, (x : ℝ) ∈ Set.Icc 1 Q ∧ |∑ i, c i * (x : ℝ) ^ e i| ≤ ε) → |c i₀| ≤ Q ^ C * ε := by
  classical
  refine Eventually.exists (f := atTop) (eventually_all.2 fun i₀ => ?_)
  obtain ⟨m, C, h⟩ := exists_coeff_le (univ.erase i₀) e (e i₀) (by simp [injective.eq_iff])
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop C] with C' hm hC Q ε c s two many small
  have lt {k} (hk : k ≤ m) (finite : {x | x ∈ s}.Finite) : k < #finite.toFinset := by simp; omega
  have mem {k} (hk : k ≤ m) := small _ (Nat.nth_mem k (lt hk))
  have pos : 0 ≤ ε := (abs_nonneg _).trans (mem le_rfl).2
  refine (h (ε := ε) (c i₀) c (fun k => Nat.nth (· ∈ s) k) two (fun k hk => (mem hk).1)
    (fun k hk => mod_cast Nat.nth_lt_nth' k.lt_succ_self (lt hk)) fun k hk => ?_).trans ?_
  · simpa using (mem hk).2
  · gcongr; linarith

theorem eventually_exists_near {e η : ℝ} {L : ℕ} (he : e ≤ L) (pos : 0 < η) (T : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∃ a : Fin T → ℤ, (∀ t, |(a t : ℝ)| ≤ η * n ^ (T + 2 * L + 1)) ∧
      ∀ y ∈ Set.Icc 0 (3 / n),
        |n ^ T * (n ^ 2 * (1 + y)) ^ e - ∑ t, a t * y ^ (t : ℕ)| ≤ η * n ^ (2 * L + 1) := by
  obtain ⟨K, Kpos, taylor⟩ := ((one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := e)).hasFPowerSeriesAt.isBigO_sub_partialSum_pow T).exists_pos
  generalize binomialSeries ℝ e = series at taylor
  obtain ⟨δ, δpos, taylor⟩ := Metric.eventually_nhds_iff.1 taylor.bound
  have large (B : ℝ) : ∀ᶠ n : ℝ in atTop, B ≤ η * n := (tendsto_id.const_mul_atTop pos).eventually_ge_atTop B
  filter_upwards [eventually_ge_atTop 3, eventually_gt_atTop (3 / δ), large (K * 3 ^ T + T),
    eventually_all.2 fun t : Fin T => large (|series.coeff t| + 1)] with n three short total each
  have one : 1 ≤ n := by linarith
  have power : (n ^ 2) ^ e ≤ n ^ (2 * L) := by
    grw [rpow_le_rpow_of_exponent_le (one_le_pow₀ one) he, rpow_natCast, pow_mul]
  have rounding (x : ℝ) : |x - round x| ≤ 1 := (abs_sub_round x).trans (by norm_num)
  refine ⟨fun t => round (n ^ T * (n ^ 2) ^ e * series.coeff t), fun t => ?_, fun y ⟨ypos, yle⟩ => ?_⟩
  · have (x : ℝ) : |(round x : ℝ)| ≤ |x| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (round x : ℝ) x, abs_sub_comm x (round x), rounding x]
    grw [this, abs_mul, abs_of_nonneg (by positivity), power, ← pow_add, pow_succ', ← mul_assoc, ← each t]
    linarith [one_le_pow₀ (n := T + 2 * L) one]
  · have near := @taylor y (by
      rw [dist_zero_right, norm_of_nonneg ypos]
      exact yle.trans_lt ((div_lt_comm₀ δpos (by positivity)).1 short))
    simp only [zero_add, norm_eq_abs, abs_pow, abs_of_nonneg ypos] at near
    have yone : y ≤ 1 := yle.trans (div_le_one_of_le₀ three (by positivity))
    calc _ = |n ^ T * (n ^ 2) ^ e * ((1 + y) ^ e - series.partialSum T y) + ∑ t : Fin T,
          (n ^ T * (n ^ 2) ^ e * series.coeff t - round (n ^ T * (n ^ 2) ^ e * series.coeff t)) *
            y ^ (t : ℕ)| := by
          have : series.partialSum T y = ∑ t : Fin T, series.coeff t * y ^ (t : ℕ) := by
            simp [FormalMultilinearSeries.partialSum, sum_range, mul_comm]
          rw [mul_rpow (by positivity) (by positivity), this]
          simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
          congr 1; ring
      _ ≤ n ^ T * n ^ (2 * L) * (K * (3 / n) ^ T) + ∑ _t : Fin T, 1 * 1 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
          · grw [abs_mul, abs_of_nonneg (by positivity), near, power, yle]
          · refine sum_le_sum fun t _ => ?_
            grw [abs_mul, rounding, abs_of_nonneg (by positivity), pow_le_one₀ ypos yone]
      _ = K * 3 ^ T * n ^ (2 * L) + T * 1 := by simp [div_pow]; field_simp
      _ ≤ _ := by
          grw [pow_succ', ← mul_assoc, ← total, add_mul]
          gcongr
          exact one_le_pow₀ one

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem eventually_exists_small (e : J → ℝ) {L T B : ℕ} (he : ∀ i, e i ≤ L) (pos : 0 < T)
    (room : (T + 2 * L + 1) * T + B * T ≤ B * Fintype.card J) :
    ∀ᶠ n : ℝ in atTop, ∃ c : J → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ n ^ B) ∧
      ∀ x ∈ Set.Icc (n ^ 2) ((n + 1) ^ 2), |∑ i, c i * x ^ e i| ≤ n ^ (B + 2 * L + 1) / n ^ T := by
  have lt : T < Fintype.card J :=
    Nat.lt_of_mul_lt_mul_left ((lt_add_of_pos_left _ (by positivity)).trans_le room)
  have card : (1 : ℝ) ≤ Fintype.card J := mod_cast pos.trans lt
  filter_upwards [eventually_all.2 fun i => eventually_exists_near (he i)
    (η := (Fintype.card J)⁻¹) (by positivity) T, eventually_ge_atTop (Fintype.card J : ℝ)] with n h large
  have one := card.trans large
  choose a bound near using h
  obtain ⟨c, ne, zero, le⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (.of fun t i => a i t)
    (by simpa) (by simpa)
  have short (i) : |(c i : ℝ)| ≤ n ^ B := by
    have gap : (0 : ℝ) < Fintype.card J - T := sub_pos.2 (mod_cast lt)
    have : Fintype.card J * max 1 ‖Matrix.of fun t i => a i t‖ ≤ n ^ (T + 2 * L + 1) := by
      rw [← le_inv_mul_iff₀ (by positivity)]
      refine max_le ?_ ((Matrix.norm_le_iff (by positivity)).2 fun t i => bound i t)
      rw [one_le_inv_mul₀ (by positivity)]
      exact large.trans (le_self_pow₀ one (by simp))
    rw [Fintype.card_fin] at le
    grw [← Int.norm_eq_abs, norm_le_pi_norm c i, le, this, ← rpow_natCast_mul (by positivity),
      ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le one ?_
    rw [← mul_div_assoc, div_le_iff₀ gap, mul_sub, le_sub_iff_add_le]
    exact_mod_cast room
  refine ⟨c, ne, short, fun x ⟨ge, le⟩ => ?_⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Set.Icc 0 (3 / n), x = n ^ 2 * (1 + y) :=
    ⟨(x - n ^ 2) / n ^ 2, ⟨div_nonneg (by linarith) (by positivity), by field_simp; linarith⟩,
      by field_simp; ring⟩
  have vanish : ∑ i, c i * ∑ t, a i t * y ^ (t : ℕ) = 0 := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have : ∑ i, c i * a i t = 0 := by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun zero t
    rw [← sum_mul]
    exact mul_eq_zero_of_left (mod_cast this) _
  rw [le_div_iff₀' (by positivity)]
  calc _ = |∑ i, c i * (n ^ T * (n ^ 2 * (1 + y)) ^ e i - ∑ t, a i t * y ^ (t : ℕ))| := by
        simp only [mul_sub, sum_sub_distrib, vanish, sub_zero, mul_left_comm _ (n ^ T), ← mul_sum, abs_mul,
          abs_of_pos (show 0 < n ^ T by positivity)]
    _ ≤ ∑ _i : J, n ^ B * ((Fintype.card J : ℝ)⁻¹ * n ^ (2 * L + 1)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by grw [abs_mul, short, near i y hy])
    _ = _ := by simp; field_simp; ring

theorem frequently_many_primes :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 : ℝ) < #{p ∈ Ico (n ^ 2) ((n + 1) ^ 2) | p.Prime} := by
  by_contra! few
  apply not_summable_one_div_on_primes
  set f := Set.indicator {p : ℕ | p.Prime} fun n => (1 : ℝ) / n with hf
  have nonneg : ∀ p, 0 ≤ f p := Set.indicator_nonneg fun _ _ => by positivity
  have summable : Summable fun n : ℕ => ∑ p ∈ Ico (n ^ 2) ((n + 1) ^ 2), f p := by
    refine (summable_nat_rpow (p := 1 / 2 - 2) |>.2 (by norm_num)).of_norm_bounded_eventually_nat ?_
    filter_upwards [few, eventually_gt_atTop 0] with n few pos
    rw [norm_of_nonneg (sum_nonneg fun p _ => nonneg p), rpow_sub (by positivity), rpow_two]
    simp only [hf, Set.indicator_apply, Set.mem_setOf, ← sum_filter]
    refine (sum_le_card_nsmul _ _ (1 / (n : ℝ) ^ 2) fun p hp => ?_).trans ?_
    · gcongr; exact_mod_cast (mem_Ico.1 (mem_filter.1 hp).1).1
    · rw [nsmul_eq_mul, mul_one_div]; gcongr
  refine summable_of_sum_range_le nonneg fun n =>
    le_trans ?_ (summable.sum_le_tsum (range n) fun _ _ => sum_nonneg fun p _ => nonneg p)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_self_pow two_ne_zero n))
    fun p _ _ => nonneg p).trans_eq ?_
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih, sum_range_add_sum_Ico _ (Nat.pow_le_pow_left n.le_succ 2)]

end FontaineMazurTheory.Traces.Deficiency
