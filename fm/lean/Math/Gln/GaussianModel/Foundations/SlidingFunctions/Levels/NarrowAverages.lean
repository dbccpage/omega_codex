import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.BlindWideInvariance
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J N n j k : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
  {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} {A A' : Style M Z} {B : ℝ}

theorem weights_real_biUnion (I : Finset ℝ) (f : ℝ → ℝ) {a ε : ℝ} {E : Set (PrimePlace L)} (p : 0 ≤ ε) (h : ∀ ξ ∈ I, window D a (f ξ) E ≤ .ofReal ε)
    (s : ∀ ω ∈ E, ∃ ξ ∈ I, log ω.1 ∈ Ico (f ξ) (f ξ + a)) : weights D E ≤ .ofReal (I.card * ε) := by
  grw [show E ⊆ ⋃ ξ ∈ I, E ∩ {ω | log ω.1 ∈ Ico (f ξ) (f ξ + a)} from fun ω m => let ⟨_, a, b⟩ := s ω m; mem_biUnion a ⟨m, b⟩,
    measure_biUnion_finset_le, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ξ m => le_of_eq_of_le ?_ (h ξ m)
  rw [window_eq_restrict, Measure.restrict_apply' (measurableSet_prime fun p => log p ∈ Ico _ _)]

theorem load_le (h : A.Fits B n) (z) : T.load A z ≤ 4 * B ^ 2 := by
  obtain ⟨I, card, few⟩ := h.few
  have p := h.nonneg
  have w := weights_real_biUnion (D := D) I (· + Z.pos z) (a := 1) (E := {ω | A.strength (T.θ ω * z⁻¹) ≠ 0}) zero_le_four
    (fun _ _ => (measure_mono (subset_univ _)).trans (by simpa using window_one_le D _)) fun ω m => (few _ m).imp fun ξ ⟨a, b, c⟩ => by
      rw [T.pos_θ_mul_inv] at b c; exact ⟨a, by linarith, by linarith⟩
  rw [Tower.load, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω | A.strength (T.θ ω * z⁻¹) ≠ 0}) (by simp)]
  refine le_of_abs_le ((norm_setIntegral_le_of_norm_le_const (f := fun ω => A.strength (T.θ ω * z⁻¹)) (w.trans_lt ENNReal.ofReal_lt_top)
    fun _ _ => (abs_of_nonneg (A.nonneg _)).trans_le (h.le _)).trans ?_)
  grw [Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) w, card]; linarith

theorem marked (A : Style M Z) (p : 0 < N) (l : N + M.slack ≤ n) : Marked (A.marks c N n T.galois) :=
  let ⟨_, _, h⟩ := A.exists_isMarking c p l T.galois.2; h.marked

omit [Sheaves L] [Places L] in
theorem exists_tiny_slip_le : ∃ ε, Tiny ε ∧ ∀ᶠ J : ℕ in atTop, ∀ k : ℕ, log J ^ 3 ≤ k → markDigitError c k ≤ ε J := by
  have := tiny_exp_sq
  refine ⟨fun J => c.C * (2 * exp (-log J ^ 2)) ^ (3⁻¹ : ℝ), by tiny, (eventually_log_ge 2).mono fun J h k l => ?_⟩
  have := c.C_pos
  dsimp only [markDigitError]; gcongr
  grw [← exp_le_pow k, ← exp_neg, exp_le_exp]; nlinarith [sq_nonneg (log J)]

variable (R) in
theorem exists_wide (l : Large M J) (h : Serves J n) (gap : N + 2 * √n ≤ j) (le : j ≤ n) {κ : ℝ} (m : κ ∈ Icc 0 (log J)) {S : Set ℝ} (ne : S.Nonempty)
    (near : ∀ x ∈ S, |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ)) : ∃ (k : ℕ) (φ : ℝ → ℝ), (⟨n, N + k, j, φ⟩ : Wide T R M).Fits J ∧ log J ^ 3 ≤ k ∧
      (∀ x ∈ S, φ x = κ) ∧ (∀ x, φ x ≤ κ) ∧ ∀ x, φ x ≠ 0 → ∃ y ∈ S, |x - y| < 1 := by
  obtain ⟨p, q⟩ := m
  let φ x := κ * max (1 - Metric.infDist x S) 0
  have top (x) : φ x ≤ κ := mul_le_of_le_one_right p (by simp [Metric.infDist_nonneg])
  have supp (x) (e : φ x ≠ 0) : ∃ y ∈ S, |x - y| < 1 := (Metric.infDist_lt_iff ne).1 (by simpa using right_ne_zero_of_mul e)
  refine ⟨⌈log J ^ 3⌉₊, φ, ⟨l, h.upper, ?_, le, fun x => ⟨by positivity, (top x).trans q⟩, fun x y => ?_, fun {x} e => ?_⟩, Nat.le_ceil _,
    fun x m => by simp [φ, Metric.infDist_zero_of_mem m], top, supp⟩
  · push_cast; linarith [h.gap, Nat.ceil_lt_add_one (show 0 ≤ log J ^ 3 by positivity)]
  · dsimp only [φ]
    grw [← mul_sub, abs_mul, abs_max_sub_max_le_abs, abs_of_nonneg p, q, sub_sub_sub_cancel_left, abs_sub_comm]
    gcongr _ * ?_; simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt S).dist_le_mul x y
  · obtain ⟨y, m, d⟩ := supp x e
    linarith [near y m, h.near, abs_sub_abs_le_abs_sub x y]

variable (R) in
theorem exists_full (l : Large M J) (h : Serves J n) (gap : N + 2 * √n ≤ j) (le : j ≤ n) (p : 0 < N) (b : B ≤ log J) :
    ∃ (k : ℕ) (φ : ℝ → ℝ), (⟨n, N + k, j, φ⟩ : Wide T R M).Fits J ∧ log J ^ 3 ≤ k ∧
      ∀ A : Style M Z, A.Fits B n → ∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ) := by
  obtain ⟨k, φ, f, a, e, -⟩ := exists_wide T R l h gap le (κ := log J) ⟨by positivity, le_rfl⟩ (S := {x | |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ)})
    ⟨0, by simp [rpow_nonneg]⟩ fun _ => id
  refine ⟨k, φ, f, a, fun A h ζ => ?_⟩
  by_cases z : A.strength ζ = 0
  · simpa [z] using (f.mem _).1
  · rw [e _ (h.near z)]; exact (div_le_self (A.nonneg ζ) (by simpa)).trans ((h.le ζ).trans b)

variable [Averaging L]

theorem centred_narrow (A : Style M Z) (p : 0 < N) (l : N + M.slack ≤ n) (t z) :
    Centred (R.site '' (block 0 M.s 0 n ∪ range .inr)) (T.narrow c N n A t z) :=
  ⟨T.on_avg (marked T c A p l) t z fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _, by simp [T.mean_avg (marked T c A p l)]⟩

variable (M) in
theorem le_wide (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ N > 0, ∀ (n j k : ℕ) (φ), let W : Wide T R M := ⟨n, N + k, j, φ⟩
    W.Fits J → log J ^ 3 ≤ k → ∀ d Φ, Pairs d Φ → ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n → (∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ)) →
      (∀ ζ, A'.strength ζ / √N ≤ φ (Z.pos ζ)) → ∀ t z z',
        Φ (T.narrow c N n A t z) (T.narrow c N n A' t z') (R.low M.s j n) ≤ Φ (W.avg t z) (W.avg t z') W.low + ε J := by
  obtain ⟨ε, hε, small⟩ := exists_tiny_slip_le c
  refine ⟨fun J => 4 * B ^ 2 * ε J * J, by tiny, small.mono ?_⟩
  intro J small N p n j k φ W h big d Φ P A A' f f' s s' t z z'
  have l : N + k + M.slack ≤ n := h.ample.trans h.le
  have l' : N + M.slack ≤ n := by omega
  have ε0 := (markDigitError_nonneg c k).trans (small k big)
  have out : R.site '' block 1 M.s 0 n ⊆ (R.site '' (block 0 M.s 0 n ∪ range .inr))ᶜ :=
    (R.disjoint_sites (disjoint_left.2 (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual))).subset_compl_right
  have wide (z) := (h.inner t z).mono out
  have fix (A : Style M Z) (f : A.Fits B n) (s : ∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ)) (z) :
      d2 (R.gate (mix ℓ M.s n) • (T.narrow c N n A t z + W.avg t z)) (T.narrow c N n A t z + W.avg t z) ≤ 4 * B ^ 2 * ε J := by
    have a := marked T c A p l'
    have m := a.add h.marked
    have := A.narrow.confined
    have := markDigitError_nonneg c k
    rw [← T.avg_add_apart a h.marked t z (fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _)
      fun _ τ => On.mono ((R.on_flag (h.reads _) (dependsOn_wide M)).smul (isLat_class _) _ τ) out, ← T.avg_aut m]
    grw [T.d2_avg_le (m.aut _) m, ← small k big, ← load_le T f z]
    exact (T.total_mono ((m.aut _).d2 m) (by fun_prop) (fun ζ => d2_mix_mark M _ c _ p l (A.finitary_shift ζ) (A.nonneg ζ) (s ζ)) z).trans_eq
      (T.total_mul_const ..)
  dsimp only; grw [← h.low_tests.norm]
  exact P.le_wide (centred_narrow T c A p l' t z) (centred_narrow T c A' p l' t z') (wide z) (wide z') ⟨centred_q R (by simp), R.neutral_q _⟩
    ⟨centred_q R (subset_union_of_subset_left (by simpa only [support_ones, Finset.coe_subset] using! block_mono j.zero_le le_rfl) _), R.neutral_q _⟩
    ⟨(centred_q R (by simpa using block_mono j.zero_le le_rfl)).mono out, R.neutral_q _⟩ (low_add_mix R) (fix A f s z) (fix A' f' s' z')

variable [Values T]

theorem eventually_pair_narrow_low_le (I : T.MostlyIntegral M) (B : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ A : Style M Z, A.Fits B n → ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ 1 + ε * n / √N := by
  obtain ⟨C, most⟩ := I
  obtain ⟨α, hα, wide⟩ := Wide.pair_le T R M C
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (2 * M.s * √(M.t + 1) * ((B + 1) * B))
  obtain ⟨P, rare⟩ := eventually_atTop.1 ((most 3).eventually_le_const (ENNReal.ofReal_pos.2 δ0))
  filter_upwards [eventually_serves (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and <| (eventually_log_ge P).and
    ((hα.add hβ).eventually_le one_pos))] with n ⟨J, _, s, wide, mix, large, hB, hP, one⟩ N N0 j gap le A f t z high
  have B0 := f.nonneg
  have near : ∀ x ∈ insert 0 (Z.pos '' {ζ | A.strength ζ ≠ 0}), |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    forall_mem_insert.2 ⟨by simp [rpow_nonneg], forall_mem_image.2 fun _ => f.near⟩
  obtain ⟨k, φ, h, big, e, top, supp⟩ := exists_wide T R large s gap le (κ := B / √N) ⟨by positivity, (div_le_self B0 (by simpa)).trans hB⟩
    (insert_nonempty ..) near
  have cover (ζ) : A.strength ζ / √N ≤ φ (Z.pos ζ) := by
    by_cases z : A.strength ζ = 0
    · simpa [z] using (h.mem _).1
    · grw [e _ (.inr ⟨ζ, z, rfl⟩), f.le]
  replace mix := mix N N0 n j k φ h big _ _ pairs_pair A A f f cover cover t z z
  replace wide := wide _ h ((B + 1) * δ * (B / √N)) (by positivity) ?_ t z (s.far high)
  · have := mul_le_mul_of_nonneg_right small.le (show 0 ≤ n / √N by positivity)
    simp only [add_self_div_two] at mix
    simp only [div_eq_mul_inv] at *; linarith
  obtain ⟨I, card, few⟩ := f.few
  let E := {ω : PrimePlace L | ¬M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C) ∧ φ (log ω.1 - log J ^ 2) ≠ 0}
  have w := weights_real_biUnion (D := D) (insert 0 I) (fun ξ => max (ξ + log J ^ 2 - 1) P) (E := E) δ0.le
    (fun _ _ => (measure_mono fun _ => And.left).trans (rare _ (le_max_right ..))) fun ω m => by
      obtain ⟨y, a, b⟩ := supp _ m.2
      obtain ⟨ξ, a, c, d⟩ : ∃ ξ ∈ insert 0 I, y ∈ Ico ξ (ξ + 1) := by
        obtain rfl | ⟨ζ, a, rfl⟩ := a; exacts [by simp, (few ζ a).imp fun _ => .imp_left Finset.mem_insert_of_mem]
      have := neg_le_of_abs_le (h.support m.2)
      rw [abs_lt] at b
      exact ⟨ξ, a, max_le (by linarith) (by nlinarith [s.large]), by linarith [le_max_left (ξ + log J ^ 2 - 1) P]⟩
  rw [← measure_toMeasurable] at w
  have ms := measurableSet_toMeasurable (weights D) E
  refine ⟨(toMeasurable (weights D) E).indicator fun _ => B / √N,
    (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top w)).integrable_indicator ms, ?_, .of_forall fun ω => ?_⟩
  · grw [integral_indicator_const _ ms, smul_eq_mul, Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) w, Finset.card_insert_le,
      Nat.cast_succ, card]
  have pos := indicator_nonneg (s := toMeasurable (weights D) E) (f := fun _ => B / √N) (fun _ _ => by positivity) ω
  refine ⟨pos, or_iff_not_imp_left.2 fun bad => ?_⟩
  by_cases z : φ (log ω.1 - log J ^ 2) = 0
  · exact z.trans_le pos
  · rw [indicator_of_mem (subset_toMeasurable _ E ⟨bad, z⟩)]; exact top _

variable (I : M.Integral)
include I

theorem pair_narrowAverage_low_le (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n → ∀ A : Style M Z, A.Fits B n →
    ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ ε n := by
  obtain ⟨α, hα, wide⟩ := Wide.pair_wideAverage_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (hα.add hβ) (wide.and <| mix.and <| (eventually_large M).and (eventually_log_ge B))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB⟩ N p j gap le A f t z high => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  linarith [mix N p n j k φ h big _ _ pairs_pair A A f f (cover A f) (cover A f) t z z, wide _ h t z (s.far high)]

omit [Averaging L] [Values T] I in
theorem eventually_pow_le (C : ℕ) : ∀ᶠ J in atTop, ∀ n, Serves J n → 0 < (n : ℝ) ^ C ∧ (n : ℝ) ^ C ≤ J :=
  (eventually_log_pow_le 1 (9 * C)).mono fun J h n s =>
    have := s.large; ⟨pow_pos (lt_of_lt_of_le (by positivity) s.lower) _, by grw [s.upper, ← pow_mul]; simpa using h⟩

theorem narrow_mul_theta_low_le (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ h ∈ Icc ((n : ℝ) ^ C)⁻¹ (n ^ C), ∀ t z P, High n (Z.pos z) → High n P → InMean (window D 1 P) (ε n) fun ω η =>
      ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n →
        midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N n A t z) (T.narrow c N n A' t (z * T.θ ω)) (R.low M.s j n) ≤ η := by
  obtain ⟨α, hα, wide⟩ := Wide.eventually_wide_midMean_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (ε := fun J => α J + 4 * |β J|) (by tiny)
    (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and (eventually_pow_le C))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB, pow⟩ N p j gap le b hb t z P high hP => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  obtain ⟨pos, pow⟩ := pow n s
  have i := h.integrable_mid t b P (low R 1 M.s j n) z
  refine ⟨_, i.fun_add (integrable_const |β J|), ?_, ae_window fun q => (ae_liesOver D q).mono fun v r A A' f f' =>
    (mix N p n j k φ h big _ _ (pairs_mid r.regular _) A A' f f' (cover A f) (cover A' f') t _ _).trans (add_le_add le_rfl (le_abs_self _))⟩
  grw [integral_add i (integrable_const _), integral_const, smul_eq_mul, window_mass, ← small, add_le_add_iff_right]
  exact wide _ h t b (Icc_subset_Icc (by gcongr) pow hb) z (s.far high) P (s.far hP)

theorem midRampPairing_narrow_low_le (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ → 2 * log p ≤ ξ → InMean (placesOver D p) (ε n) fun v η =>
      ∀ a ≥ exp (ξ - t) / n ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n → ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p →
        midRampPairing v a (T.narrow c N n A t z) (T.narrow c N n A' t z) (R.low M.s j n) ≤ η := by
  obtain ⟨α, hα, wide⟩ := Wide.wide_response_avg_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (hα.add hβ) (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and (eventually_pow_le C))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB, pow⟩ N p j gap le t ξ q g high l => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  obtain ⟨pos, pow⟩ := pow n s
  refine (wide _ h t ξ (s.far high) q g l).affine 1 (β J) zero_le_one (by simpa) ?_
  filter_upwards [ae_liesOver D q, ae_ord_pos D q] with v r o η wide a la A A' f f' z e
  grw [mix N p n j k φ h big _ _ (pairs_mid r.regular _) A A' f f' (cover A f) (cover A' f'), midRampPairing_self,
    wide z e a (le_trans (by gcongr) la), one_mul]

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
