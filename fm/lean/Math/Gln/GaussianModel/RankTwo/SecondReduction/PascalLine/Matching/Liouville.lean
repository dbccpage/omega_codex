import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.UniformTests

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching.Test
open GaussianFoundations GaussianFoundations.Places Maass Planes Points.Levels Lin.Sub Filter Topology Real MeasureTheory Finset

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {O : Θ.Over} {Λ : Levels W} {ν : Type} [Finite ν]
  (T : Test ν O Λ) (same : ∀ p, Θ.primes.div p = W.primes.div p) {ε : ℝ}

include same

theorem exists_shallow (e : 0 < ε) : ∃ h > 0, ∀ᶠ p : RayPrime in cofinite, ∀ (G : Finset ℤ) (w θ : ℤ → ℝ), (∀ k, 0 < θ k ∧ θ k ≤ h) →
    ∑ k ∈ G, θ k / exp (w k) ≤ h → ∀ᶠ t in atBot, t ∈ logs → ∃ g, 0 ≤ g ∧ Integrable g (placesOver Θ.primes p) ∧ ∫ v, g v ∂placesOver Θ.primes p ≤ 7 * ε ∧
      ∀ k ∈ G, ∀ᵐ v ∂placesOver Θ.primes p,
        testAt (Θ.primes.div p) v (θ k * exp t * log p) T.mat (T.block (t + w k) t) ≤ rk ((val v (T.block (t + w k) t)).map T.mat) + g v := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (4 * Nat.card T.ι * classDeg)
  obtain ⟨h, cong, o, lt⟩ := ((eventually_distAt_tr Θ T.mem ε e).and (Ioo_mem_nhdsGT d)).exists
  obtain ⟨η, rat, pos, mesh⟩ := T.exists_mesh e
  refine ⟨h, o, cong.mono fun p cong G w θ depth sum => ?_⟩
  have law := placeLaw Θ.primes p; have lp := log_prime_pos p
  have q (k t) : 0 < θ k * exp t * log p := by have := (depth k).1; positivity
  let gap (k t) (Y : L.Sub (T.ι ⊕ T.μ)) (v) := testAt (Θ.primes.div p) v (θ k * exp t * log p) T.mat Y - rk ((val v Y).map T.mat)
  have nonneg (k t Y v) : 0 ≤ gap k t Y v := by simp [gap]
  have bound (k t Y v) : ‖gap k t Y v‖ ≤ rk Y := (abs_of_nonneg (nonneg ..)).trans_le ((sub_le_self _ (rk_nonneg _)).trans (by simp))
  have int (k t Y) : Integrable (gap k t Y) (placesOver Θ.primes p) := .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall (bound k t Y))
  have lim (k Y) : Tendsto (fun t => ∫ v, gap k t Y v ∂placesOver Θ.primes p) atBot (𝓝 (∫ _, (0 : ℝ) ∂placesOver Θ.primes p)) :=
    tendsto_integral_filter_of_norm_le_const (.of_forall fun _ => (int ..).1) ⟨_, .of_forall fun t => .of_forall (bound k t Y)⟩ <|
      (law.ae_of (ae_tendsto_testAt_zero T.mat (Θ.primes.div p) Y)).mono fun _ h => tendsto_sub_nhds_zero_iff.2 <| h.comp <|
        tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_exp_atBot.const_mul (θ k)).mul_const (log p), .of_forall (q k)⟩
  let N := G ×ˢ Iic ⌊log p / η⌋₊
  filter_upwards [(tendsto_finsetSum N fun i _ => lim i.1 (T.block (i.2 * η + w i.1) (i.2 * η))).eventually_lt_const (u := ε) (by simpa),
    eventually_lt_atBot 0] with t net neg r
  obtain ⟨j, one, a, b⟩ : ∃ j ≥ (1 : ℕ), 0 ≤ t + j * log p ∧ t + j * log p ≤ log p := have z := div_pos (neg_pos.2 neg) lp
    ⟨⌈-t / log p⌉₊, Nat.ceil_pos.2 z, by grw [← Nat.le_ceil, div_mul_cancel₀ _ lp.ne', add_neg_cancel], by grw [(Nat.ceil_lt_add_one z.le).le]; field_simp; linarith⟩
  let X (v) := (testAt (Θ.primes.div p) v).dist (h * exp t * log p) (Θ.trNorm t T.X) (Θ.trNorm (t + j * log p) T.X)
  let E (k v) := (testAt (Θ.primes.div p) v).dist (θ k * exp t * log p) (kernels Λ T.s T.y (exp (t + w k))) (kernels Λ T.s T.y (exp (t + j * log p + w k)))
  have x : Integrable X (placesOver Θ.primes p) := integrable_testAt_dist ..
  have y (k) : Integrable (E k) (placesOver Θ.primes p) := integrable_testAt_dist ..
  have y' := integrable_finsetSum G fun k _ => y k
  have z := integrable_finsetSum N fun i _ => int i.1 t (T.block (i.2 * η + w i.1) (i.2 * η))
  refine ⟨fun v => 2 * (ε + X v + ∑ k ∈ G, E k v) + ∑ i ∈ N, gap i.1 t (T.block (i.2 * η + w i.1) (i.2 * η)) v, fun v => ?_, by fun_prop, ?_, fun k m => ?_⟩
  · exact add_nonneg (mul_nonneg two_pos.le (add_nonneg (add_nonneg e.le (by simp [X])) (sum_nonneg (by simp [E])))) (sum_nonneg fun _ _ => nonneg ..)
  · have this (k) : ∫ v, E k v ∂placesOver Θ.primes p ≤ 4 * Nat.card T.ι * classDeg * (θ k / exp (w k)) := by
      rw [law.integral_dist (q k t), same, add_right_comm, exp_add (t + w k), exp_nat_mul, exp_log (prime_pos p), mul_comm (exp _)]
      have := classDeg_pos; have := (depth k).1
      rw [show (θ k * exp t * log p) • W.primes.div p = power W p (θ k * exp t * classDeg) by rw [power_eq]; congr 1; field_simp]
      exact (distAt_kernels_le Λ _ _ p (exp_pos _) (by positivity) j).trans_eq (by rw [exp_add]; field_simp)
    replace cong : distAt ((h * exp t * log p) • Θ.primes.div p) (Θ.trNorm t T.X) (Θ.trNorm (t + j * log p) T.X) ≤ ε := by
      simpa [O.tr_eq_trNorm (_ + _) T.old] using cong (t, 0) j one
    grw [integral_add (by fun_prop) z, integral_const_mul, integral_add (by fun_prop) y', integral_add (by fun_prop) x, integral_finsetSum _ fun _ _ => y _,
      integral_finsetSum _ fun _ _ => int .., net.le, sum_le_sum fun k _ => this k, ← mul_sum, sum, law.integral_dist (by positivity), cong, lt.le, small.le]
    simp; linarith
  let n := ⌊(t + j * log p) / η⌋₊
  have fib (Y) := law.ae_of (ae_tendsto_testAt_zero T.mat (Θ.primes.div p) Y)
  filter_upwards [law.ae_ord_pos, fib (T.block (n * η + w k) (n * η)), fib (T.block (t + j * log p + w k) (t + j * log p))] with v o f f'
  have near {θ} (l : 0 < θ) := mesh (w k) (t := n * η) (t' := t + j * log p) law.1.1 o l
    (by simpa using sub_mem (add_mem r (nsmul_mem (log_mem_logs p) j)) (nsmul_mem rat n))
    ⟨sub_nonneg.2 ((le_div_iff₀ pos).1 (Nat.floor_le (by positivity))), by linarith [(div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((t + j * log p) / η))]⟩
  have cong : (testAt (Θ.primes.div p) v).dist (θ k * exp t * log p) (T.block (t + w k) t) (T.block (t + j * log p + w k) (t + j * log p)) ≤ ∑ k ∈ G, E k v + X v :=
    (testAt_dist_prod ..).trans_le (add_le_add (single_le_sum (f := (E · v)) (by simp [E]) m) (by grw [(depth k).2]))
  have net := single_le_sum (s := N) (a := (k, n)) (fun i _ => nonneg i.1 t (T.block (i.2 * η + w i.1) (i.2 * η)) v)
    (mem_product.2 ⟨m, mem_Iic.2 (Nat.floor_mono (by gcongr))⟩)
  grw [← net]; simp only [gap]
  linarith [(abs_le.1 (near (q k t))).1, (abs_le.1 (le_of_tendsto (f.sub f').abs (eventually_nhdsWithin_of_forall fun _ => near))).2,
    (abs_le.1 ((abs_testAt_sub_le_testAt_dist _ _ _ T.mat ..).trans cong)).2,
    (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le T.mat ..).trans ((dist_val_le_testAt ..).trans cong)))).1]

theorem exists_prime {η} (e : 0 < ε) (pos : 0 < η) : ∃ᶠ p : RayPrime in cofinite, ∃ n : ℕ, log p ≤ 2 * (n * η) ∧ ∃ t ∈ logs, ∃ g, 0 ≤ g ∧
    Integrable g (placesOver Θ.primes p) ∧ ∫ v, g v ∂placesOver Θ.primes p ≤ 9 * ε ∧ ∀ k ∈ Icc (-n : ℤ) n, ∀ᵐ v ∂placesOver Θ.primes p,
      rk ((T.block (t + k * η) t).map T.mat) ≤ rk ((val v (T.block (t + k * η) t)).map T.mat) + g v := frequently_iff_forall_eventually_exists_and.2 fun {P} good => by
  obtain ⟨h, o, shallow⟩ := T.exists_shallow same e
  obtain ⟨a, far⟩ := ((eventually_cofinite.1 (good.and shallow)).image fun p : RayPrime => log p).bddAbove
  obtain ⟨B, ⟨mem, bdl⟩, near⟩ := exists_subbundle_mem_field_dist_lt Θ T.mem e
  obtain ⟨b, ⟨C, c⟩, -⟩ := scales_kernels Λ T.s T.y
  replace b (t) : Bdl (kernels Λ T.s T.y (exp t)) := b (t, 0)
  replace c (t) : ht (kernels Λ T.s T.y (exp t)) ≤ C * exp t := c (t, 0)
  have top : Tendsto (fun n : ℕ => 2 * (n * η) + -3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).const_mul_atTop two_pos)
  obtain ⟨n, one, ⟨large, S, window, total⟩, small⟩ := ((eventually_ge_atTop 1).and <| (top.eventually ((eventually_ge_atTop a).and (exists_primes zero_le_one))).and <|
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_exp_iff.2 pos)).const_mul (9 * (|C| + ht B) / h)).eventually_lt_const (u := ε * exp (-3)) (by simp; positivity)).exists
  have good (p) (m : p ∈ S) := not_not.1 fun k => (large.trans_lt (window p m).1).not_ge (far ⟨p, k, rfl⟩)
  replace one : (1 : ℝ) ≤ n := mod_cast one
  have card : (#(Icc (-n : ℤ) n) : ℝ) ≤ 3 * n := by norm_cast at one ⊢; simp; omega
  let θ (k : ℤ) := h / (3 * n) * exp (min (k * η) 0)
  obtain ⟨t₀, H⟩ := eventually_atBot.1 <| S.eventually_all.2 fun p m => (good p m).2 (Icc (-n) n) (· * η) θ
    (fun k => ⟨by positivity, (mul_le_of_le_one_right (by positivity) (by simp)).trans (div_le_self o.le (by linarith))⟩) <| by
      grw [sum_le_card_nsmul _ _ (h / (3 * n)) fun k _ => by simp only [θ]; grw [min_le_left, mul_div_cancel_right₀ _ (exp_ne_zero _)], nsmul_eq_mul, card,
        mul_div_cancel₀ _ (by positivity)]
  obtain ⟨t, rat, -, l⟩ := exists_mem_logs (sub_one_lt t₀)
  let Y (k : ℤ) := (kernels Λ T.s T.y (exp (t + k * η))).prod (Θ.trNorm t B)
  let loss (p : RayPrime) (k v) := rk ((Y k).map T.mat) - testAt (Θ.primes.div p) v (θ k * exp t * log p) T.mat (Y k)
  have int (p k) : Integrable (loss p k) (placesOver Θ.primes p) := (integrable_const _).sub (integrable_testAt ..)
  have := ht_nonneg bdl
  have liouville (k) (m : k ∈ Icc (-n : ℤ) n) : ∑ p ∈ S, log p * ∫ v, loss p k v ∂placesOver Θ.primes p ≤ 3 * n * (|C| + ht B) / h * exp (n * η) := by
    have := sum_integral_loss_le T.mat Θ.primes S (fun p => θ k * exp t * log p) (X := Y k) (Bdl.prod (b _) (Θ.bundle_transport (t, 0) mem bdl))
    refine le_of_mul_le_mul_left (a := θ k * exp t) (le_trans (by rw [mul_sum]; simp only [← mul_assoc]; rfl) (this.trans ?_)) (by positivity)
    have u : |k * η| ≤ n * η := by rw [abs_mul, abs_of_pos pos]; gcongr; exact mod_cast abs_le.2 (mem_Icc.1 m)
    have w : max (k * η) 0 ≤ min (k * η) 0 + n * η := by rwa [← sub_le_iff_le_add', max_sub_min_eq_abs', sub_zero]
    calc _ ≤ (|C| + ht B) * exp (t + max (k * η) 0) := by
          grw [ht_prod (b _) (Θ.bundle_transport (t, 0) mem bdl), c, Θ.ht_tr (t, 0) mem bdl, add_mul, mul_comm (exp t)]; gcongr <;> simp [le_abs_self]
      _ ≤ _ := by grw [w]; simp only [θ, exp_add]; field_simp; rfl
  have heavy : exp (2 * (n * η) + -3) ≤ ∑ p ∈ S, log p := by
    grw [← one_mul (exp _), total, sum_mul]; gcongr with p m
    have := prime_pos p; grw [(window p m).1.le, exp_log this, div_mul_cancel₀ _ this.ne']
  obtain ⟨p, m, mean⟩ := exists_le_of_sum (ε := ε) (e := fun p => ∑ k ∈ Icc (-n : ℤ) n, ∫ v, loss p k v ∂placesOver Θ.primes p)
    (fun p _ => log_prime_pos p) ((exp_pos _).trans_le heavy) <| by
      grw [← heavy]; simp only [mul_sum]
      grw [sum_comm, sum_le_card_nsmul _ _ _ liouville, nsmul_eq_mul, card, exp_add, mul_left_comm ε, ← small.le, two_mul, exp_add, exp_nat_mul]
      field_simp; linarith
  obtain ⟨g, z, i, le, H⟩ := H t l.le p m rat
  have i' := integrable_finsetSum (Icc (-n : ℤ) n) fun k _ => int p k
  refine ⟨p, ⟨n, by linarith [(window p m).2], t, rat, fun v => g v + ε + ∑ k ∈ Icc (-n : ℤ) n, loss p k v,
    fun v => add_nonneg (add_nonneg (z v) e.le) (sum_nonneg (by simp [loss])), by fun_prop, ?_, fun k m => (H k m).mono fun v H => ?_⟩, (good p m).1⟩
  · grw [integral_add (by fun_prop) i', integral_add i (by fun_prop), integral_finsetSum _ fun _ _ => int .., mean, le]; simp; linarith
  have d : dist (T.block (t + k * η) t) (Y k) < ε := by simpa [block, Y, (Θ.trNorm t).dist_eq T.mem mem]
  beta_reduce; grw [← single_le_sum (f := (loss p · v)) (by simp [loss]) m]; simp only [loss]
  linarith [loss_testAt_le_add T.mat (Θ.primes.div p) v (θ k * exp t * log p) (T.block (t + k * η) t) (Y k)]

theorem exists_place (Q : Square Θ) [Q.Crossings] (e : 0 < ε) : ∃ p, ∃ᵐ v ∂placesOver Θ.primes p, 0 < Q.unit (p, v) ∧ ∀ ω, ∃ a ∈ logs, ∃ k : ℤ,
    rk ((T.block a (ω + k * log p + a)).map T.mat) - rk ((val v (T.block a (ω + k * log p + a))).map T.mat) ≤ 21 * ε := by
  obtain ⟨δ, d, cont⟩ := T.exists_dist_le e
  obtain ⟨η, rat, pos, lt⟩ := exists_mem_logs d
  obtain ⟨c, o, half⟩ := Square.Crossings.comparable (Q := Q) (.ofReal 2⁻¹) (by simp)
  obtain ⟨p, ⟨n, size, t, r, g, z, i, mean, H⟩, half⟩ := ((T.exists_prime same e pos).and_eventually half).exists
  have : ∃ᵐ v ∂placesOver Θ.primes p, 0 < Q.unit (p, v) ∧ g v < 19 * ε := fun h => by
    have a := mul_meas_ge_le_integral_of_nonneg (.of_forall z) i (19 * ε)
    have b : (placesOver Θ.primes p).real _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by simp) half
    have : (placesOver Θ.primes p).real .univ ≤ 2⁻¹ + (placesOver Θ.primes p).real {v | 19 * ε ≤ g v} := by
      grw [← b, ← measureReal_union_le]
      refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae (h.mono fun v h _ => (Square.Crossings.unit_nonneg (Q := Q) (p, v)).eq_or_lt.imp ?_ ?_))
      · exact fun u m => by simpa [← u] using o.trans_le m.1
      · exact fun u => not_lt.1 fun l => h ⟨u, l⟩
    rw [probReal_univ] at this; nlinarith
  refine ⟨p, (this.and_eventually ((eventually_all_finset _).2 H)).mono fun v ⟨⟨u, l⟩, H⟩ => ⟨u, fun ω => ?_⟩⟩
  obtain ⟨k, ⟨a, b⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (log_prime_pos p) ω (-(n * η)); rw [zsmul_eq_mul] at a b
  let j := ⌊-(ω + k * log p) / η⌋
  replace H := H j (mem_Icc.2 ⟨Int.le_floor.2 (by rw [le_div_iff₀ pos]; push_cast; linarith), Int.floor_le_iff.2 (by rw [div_lt_iff₀ pos]; push_cast; linarith)⟩)
  have d := cont (t + j * η) t (ω + k * log p + (t + j * η)) <| abs_le.2 ⟨by linarith [Int.sub_floor_div_mul_nonneg (-(ω + k * log p)) pos],
    by linarith [Int.sub_floor_div_mul_lt (-(ω + k * log p)) pos]⟩
  exact ⟨t + j * η, by simpa using add_mem r (zsmul_mem rat j), k, by linarith [(abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le T.mat ..).trans d))).1,
    (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le T.mat ..).trans (((val v).dist_le ..).trans d)))).2]⟩

end RankTwoForms.Integers.Pascal.Matching.Test
