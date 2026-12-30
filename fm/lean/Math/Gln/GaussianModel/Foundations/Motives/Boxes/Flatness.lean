import Gln.GaussianModel.Foundations.Motives.Boxes.Comparison
import Gln.GaussianModel.Foundations.Motives.Boxes.MeanErrors

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Function Filter Real
open Integers (PrimePlace placesOver window primesIn mem_primesIn)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (R : Readings L ℓ Digit) (S : System ℓ r)

theorem eventually_good : ∀ᶠ j in atTop, ∀ p : Nat.Primes, Far j (log p) → S.Good p := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 S.pure
  filter_upwards [(eventually_ge_atTop (p₀ : ℝ)).far] with j k p f
  exact h p (Nat.cast_le.1 ((k _ f).trans (log_le_self (by positivity)))) p.2

theorem bounded_mono {m : Marking L} {a b : ℝ} (h : m.Bounded a) (l : a ≤ b) : m.Bounded b :=
  ⟨h.genus.trans l, momentLE_mono h.moment l, fun p k => h.good p (l.trans_lt k)⟩

theorem bounded_wide : ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ≤ 2 * j, (wide R S N n).Bounded (j ^ 10) := by
  filter_upwards [eventually_bounded L S, eventually_cast_ge 1] with j h l N f n hn
  refine (h N f).2.2 n hn _ rfl (momentLE_mono (momentLE_wide ..) (mul_le_mul_of_nonneg_right ?_ gauss4_nonneg))
  exact le_trans (by gcongr; omega) (pow_le_pow_right₀ l (show 2 ≤ 9 by omega))

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) {ι : ℝ}

omit [Averages L] in
theorem isMarks_upper (m : Marking L) (ι t ξ k) : IsMarks D fun ω => m.upper F ι t ξ ω k :=
  (isMarks_act F m).map₂ (.of_prime fun p => m.avg F ι t (ξ + k * log p)) (· ^ k • ·)

theorem integrable_mid (m : Marking L) (ι t h ξ P z) :
    Integrable (fun ω => midRampPairing ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) z) (window D 1 P) :=
  Marks.window_eq_loads (D := D) ▸ (IsMarks.const _).integrable_midRampPairing (isMarks_upper F m ι t ξ 1) (.const z) (Marks.measurable_thick _ _)

theorem integrable_rampDist₂ (m : Marking L) (ι t h ξ P) :
    Integrable (fun ω => rampDist ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1)) (window D 1 P) :=
  Marks.window_eq_loads (D := D) ▸ (IsMarks.const _).integrable_rampDist (isMarks_upper F m ι t ξ 1) (Marks.measurable_thick _ _)

theorem test_fixes (hι : ι ≤ 1) (C : ℕ) {K : ℝ} (hK : 0 < K) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ ε j ∧ ∀ N : ℕ, N ≤ log j ^ 2 → ∀ m ≤ j, ∀ i ≤ N,
    ∀ (c : ℤ) (e : S.V N (j + m)) (t ξ), e.1 = S.term N i (c / ℓ ^ (j + m)) → Far j ξ → ξ + 1 ≤ K * (N + 2) ^ C * √j →
      |(c : ℝ)| ≤ exp (K * (N + 2) ^ C * √j) → let Y := (wide R S N (j + m)).avg F ι t ξ; d2 (R.gate (test m S N (j + m) e) • Y) Y ≤ ε j := by
  have l1 : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have lp := log_pos l1
  have T := Tiny.rpow_neg l1 (c := 16⁻¹) (by simp)
  refine ⟨fun j => 2 * √(2 * j + 6) * ((ℓ : ℝ) ^ (-(16⁻¹ * j : ℝ))) ^ (3⁻¹ : ℝ), by tiny, ?_⟩
  filter_upwards [eventually_good S, eventually_ge_atTop 16, eventually_log_pow_le (C + 1) (c := log ℓ / 8 / (K * (r + |S.β| + 1))) (by positivity)]
    with j good hj small
  refine ⟨by positivity, fun N hN m hm i hi c e t ξ he far hξ hc => ?_⟩
  have a := avg_wide R S F ι t ξ 1 N (j + m)
  have w := wideBox_eq R S F ι t ξ 1 N (j + m)
  simp only [wideBox, map_one, one_smul, inv_one, mul_one] at a w
  dsimp only
  rw [w, ← average_aut a]
  refine ((a.map (R.gate (test m S N _ e) • ·)).d2_le_of_le a.marks (ae_loads.2 fun q hq => ?_)).trans
    (mul_le_of_le_one_left (by positivity) (degree_windowLoads_le ι ξ))
  have hq := mem_primesIn.1 (support_windowLoads ▸ Finsupp.mem_support_iff.2 hq.ne')
  have g := good q (far.mono hq.1)
  have ξ0 := far.nonneg
  have tr : |(S.intTrace q 1 : ℝ)| ≤ exp ((r + |S.β|) * (ξ + 1)) := by
    grw [g.abs_intTrace_le, rpow_def_of_pos (Integers.prime_pos q), add_mul, exp_add, Nat.cast_one, one_mul]
    gcongr ?_ * exp ?_
    · exact le_trans (by nlinarith) (add_one_le_exp _)
    · nlinarith [le_abs_self S.β, abs_nonneg S.β, hq.1, hq.2]
  have size : |(c : ℝ)| * |(S.intTrace q 1 : ℝ)| ^ i < ℓ ^ (j / 4) := calc
    _ ≤ exp ((1 + N * (r + |S.β|)) * (K * (N + 2) ^ C * √j)) := by grw [tr, hc, hξ, ← exp_nat_mul, hi, ← exp_add]; ring_nf; rfl
    _ ≤ exp ((N + 2) * (r + |S.β| + 1) * (K * (N + 2) ^ C * √j)) := by gcongr exp (?_ * _); nlinarith [abs_nonneg S.β]
    _ = exp ((N + 2) ^ (C + 1) * (K * (r + |S.β| + 1)) * √j) := by ring_nf
    _ ≤ exp (j / 8 * log ℓ) := by grw [hN, small, exp_le_exp]; field_simp; simp
    _ < exp ((j / 4 : ℕ) * log ℓ) := by gcongr; rw [div_lt_iff₀ (by simp)]; norm_cast; omega
    _ = _ := by rw [exp_nat_mul, exp_log (by linarith)]
  filter_upwards [F.isFrobenius q] with v fr
  refine (d2_test_wide R (k := j / 8) (by omega) ?_).trans ?_
  · have := g.value_term (N := N) (i := i) fr 1 c (j + m)
    rw [pow_one] at this
    grw [he, this, QuotientAddGroup.norm_mk_le_norm]
    simp only [norm_mul, norm_div, norm_pow, norm_eq_abs, Nat.abs_cast, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [div_lt_one (by positivity)]
    exact (mul_lt_mul_of_pos_left size (by positivity)).trans_le (by rw [← pow_add]; exact pow_le_pow_right₀ l1.le (by omega))
  · gcongr
    · norm_cast; omega
    · rw [rpow_neg (by positivity), Nat.cast_pow, ← rpow_natCast]; gcongr
      · exact l1.le
      · rw [inv_mul_le_iff₀ (by simp)]; norm_cast; omega

variable {S} {N j m n : ℕ} {v : L.Place} {a ε η : ℝ}

theorem test_fixes_upper {σ : GalQ} {d : ℕ} (e : ℕ → S.V N n) (Y : ℕ → L.SubspaceFlag) (Z : L.SubspaceFlag) (kill : ∑ k ∈ .range (d + 1), σ ^ k • e k = 0)
    (fix : ∀ k ≤ d, d2 (R.gate (test m S N n (e k)) • Y k) (Y k) ≤ ε)
    (near : ∀ k, rampDist v a Z ((wide R S N n).act (σ ^ (k + 1)) • Y (k + 1)) ≤ η) :
    rampDist v a (R.gate (test m S N n (e 0)) • Z) Z ≤ d * (ε + 2 * η) := by
  rw [Finset.sum_range_succ', pow_zero, one_smul] at kill
  rw [eq_neg_of_add_eq_zero_right kill, AddChar.map_neg_eq_inv, map_inv, ← rampDist_aut v a (R.gate _), smul_inv_smul, rampDist_comm]
  refine (Finset.le_sum_of_subadditive (fun e => rampDist v a (R.gate (test m S N n e) • Z) Z) (by simp) (fun e e' => ?_) _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (ε + 2 * η) fun k l => ?_).trans (by simp only [Finset.card_range, nsmul_eq_mul, le_rfl]))
  · rw [AddChar.map_add_eq_mul, map_mul, mul_smul, add_comm]
    exact (rampDist_triangle v a _ (R.gate (test m S N n e) • Z) _).trans (by simp)
  set τ := R.gate (test m S N n (σ ^ (k + 1) • e (k + 1)))
  set X := (wide R S N n).act (σ ^ (k + 1)) • Y (k + 1)
  have : rampDist v a (τ • X) X ≤ ε := by
    have : τ * (wide R S N n).act (σ ^ (k + 1)) = (wide R S N n).act (σ ^ (k + 1)) * R.gate (test m S N n (e (k + 1))) := by
      simp only [τ, wide_act, ← map_mul, test, Register.act_mul_push]
    rw [smul_smul, this, mul_smul, rampDist_aut]
    exact (rampDist_le_l2Dist ..).trans (fix _ (Finset.mem_range.1 l))
  linarith [rampDist_triangle v a (τ • Z) (τ • X) Z, rampDist_triangle v a (τ • X) X Z, rampDist_aut v a τ Z X, rampDist_comm v a X Z, near k]

theorem stair_le {y y' : L.SubspaceFlag} (o : R.From (block (S.rank N) true 0 (j + m)) y) (o' : R.From (block (S.rank N) true 0 (j + m)) y')
    (b) {c : ℤ} (unit : ¬(ℓ : ℤ) ∣ c) {e : S.V N (j + m)} (he : e.1 = S.term N (S.basisDeg N b) (c / ℓ ^ (j + m))) :
    midRampPairing v a y y' (R.q (stair (S.rank N) j m 1 0)) -
      midRampPairing v a y y' ((wide R S N (j + m)).act (S.translateBasisElement N b)⁻¹ • R.q (stair (S.rank N) j m (update 1 b 0) 0)) ≤
        (rampDist v a (R.gate (test m S N _ e) • y) y + rampDist v a (R.gate (test m S N _ e) • y') y') / 2 * √m := by
  have d : Disjoint (block (S.rank N) true 0 (j + m) : Set Digit) (spares m) := disjoint_right.2 (by simp)
  have s := R.from_neg_ones (spares m)
  rw [← stair_add_test j m b unit (e := S.translateBasisElement N b • e) (by rw [S.vec_apply, ← he]; rfl), aut_add, wide_act, act_stair j m le_rfl (.inl rfl),
    smul_smul, ← map_mul, test, Register.act_mul_push, inv_smul_smul, map_mul, mul_smul, s.fix (Register.act_on _ _) d, ← test]
  have zero : midRampPairing v a y y' (R.q (-ones (spares m))) = 0 := by
    simpa [show midRampPairing v a y y' 0 = 0 by simpa using abs_midRampPairing_le v a y y' 0] using
      R.midRampPairing_add_right d v a o o' (R.isLat_isMadeWithAuxDigits _).zero s
  generalize R.gate (test m S N _ e) = τ
  have := abs_midRampPairing_sub_left v a (τ • y) (τ • y') y y' (τ • R.q (-ones (spares m)))
  rw [midRampPairing_aut, zero, norm_aut, norm_opposite (R.q_add_neg _), R.norm_ones, card_spares] at this
  linarith [le_of_abs_le this, le_midRampPairing_add v a y y' (R.neutral_q (stair (S.rank N) j m 1 0)) ((in_neutral_aut τ).2 (R.neutral_q (-ones (spares m))))]

theorem low_le_sum (y y' : L.SubspaceFlag) : midRampPairing v a y y' (lowWide R S N j (j + m)) ≤ ∑ b : Fin (S.rank N),
    (midRampPairing v a y y' (R.q (stair (S.rank N) j m 1 0)) - midRampPairing v a y y' (R.q (stair (S.rank N) j m (update 1 b 0) 0))) := by
  have add (c c') := R.q_add c c' ▸ le_midRampPairing_add v a y y' (R.neutral_q c) (R.neutral_q c')
  have h := Finset.le_sum_of_subadditive (fun c => -midRampPairing v a y y' (R.q c))
    (by simp [show midRampPairing v a y y' 0 = 0 by simpa using abs_midRampPairing_le v a y y' 0]) (fun c c' => by linarith [add c c'])
    .univ fun b : Fin (S.rank N) => stair (S.rank N) j m (update 1 b 0) 0
  have := (add _ _).trans_eq (congrArg (fun c => midRampPairing v a y y' (R.q c)) (sum_stair (S.rank N) j m))
  rw [R.q_smul _ (by positivity), midRampPairing_smul_right _ _ _ _ _ (by positivity)] at this
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h ⊢
  linarith

variable (S) [PrimeWeights] [GaloisMarks F S.Good] (hι : ι ∈ Ioc 0 (1 / 2)) {M : ℕ → ℝ}
include hι

theorem midMean_stair (hM : Moderate M) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ m ≤ j, ∀ t, ∀ h ∈ Ioc 0 (M j), ∀ b,
    let Λ := (wide R S N (j + m)).midMean F ι t h (√j) (3 * √j)
    Λ (R.q (stair (S.rank N) j m 1 0)) - Λ ((wide R S N (j + m)).act (S.translateBasisElement N b)⁻¹ • R.q (stair (S.rank N) j m (update 1 b 0) 0)) ≤ ε j := by
  obtain ⟨C, coeff⟩ := S.exists_coeff_chi_le
  obtain ⟨ε, hε, fix⟩ := test_fixes R S F (show ι ≤ 1 by linarith [hι.2]) (2 * r + 1) (K := 4 * C + 6) (by positivity)
  obtain ⟨δ, hδ, cross⟩ := GaloisMarks.ramp_bound_small (F := F) (ok := S.Good) hι (Moderate.index.pow 10)
  refine ⟨fun j => 2 * |j * √j * δ j + (1 + j) * √j * ε j|, by tiny, ?_⟩
  filter_upwards [fix, cross, bounded_wide R S, eventually_good S, eventually_window D, eventually_far one_pos one_half_pos, eventually_cast_ge 1,
    eventually_log_pow_le (2 * r + 1) one_pos, (show Moderate fun j => M j * (4 * √j) by moderate).le_exp one_pos]
    with j ⟨ε0, fix⟩ cross bounded good mass far j1 small big N hN m hm t h ⟨h0, h1⟩ b
  rw [one_mul, ← sqrt_eq_rpow] at far
  have s1 : 1 ≤ √j := one_le_sqrt.2 j1
  dsimp only [Marking.midMean]
  rw [← integral_sub (integrable_mid ..) (integrable_mid ..)]
  refine (integral_window_le ((integrable_mid ..).sub (integrable_mid ..)) fun p hp => ?_).trans
    (mul_le_mul_of_nonneg_right (mass _ (far.mono (by linarith))).2 (abs_nonneg _))
  obtain ⟨p3, p4⟩ := mem_primesIn.1 hp
  replace p4 : log p ≤ 4 * √j := by linarith
  have p0 := Integers.log_prime_pos p
  have g := good p (far.mono (by linarith))
  have hi := S.basisDeg_le N b
  set χ := S.chi p (S.basisDeg N b)
  have deg : (χ.natDegree : ℝ) ≤ (N + 2) ^ (2 * r + 1) := mod_cast (g.natDegree_chi _).trans (by gcongr ?_ ^ ?_ <;> omega)
  let e (k) : S.V N (j + m) := ⟨_, S.term_mem hi (χ.coeff k) _⟩
  have fix (k) (l : k ≤ χ.natDegree) := fix N hN m hm _ hi _ (e k) t (√j + k * log p) rfl (far.mono (le_add_of_nonneg_right (by positivity)))
    (by grw [l, deg, p4]; nlinarith [one_le_pow₀ (n := 2 * r + 1) (show (1 : ℝ) ≤ N + 2 by linarith), show 0 ≤ C * (N + 2) ^ (2 * r + 1) * √j by positivity])
    (calc _ ≤ (p : ℝ) ^ (C * (S.basisDeg N b + 1) ^ (2 * r + 1)) := mod_cast coeff p g _ k
      _ ≤ exp (C * (N + 2) ^ (2 * r + 1) * (4 * √j)) := by
        rw [← exp_log (Integers.prime_pos p), ← exp_nat_mul]; push_cast; gcongr; simp
      _ ≤ _ := exp_le_exp.2 (by nlinarith [show 0 ≤ (N + 2) ^ (2 * r + 1) * √j by positivity]))
  refine withError_affine (cross _ (bounded N hN (j + m) (by omega)) t p ⟨g.inertia_le N _, g⟩ (√j + log p) (far.mono (by linarith))) _ _
    (by positivity) (le_abs_self _) ?_
  filter_upwards [F.isFrobenius p, ae_ord_pos D p] with v fr o η near
  replace near (k) := near k (D.thick h (√j - t) (p, v)) (by unfold PrimeDivisors.thick; positivity) (by
    refine mul_le_mul_of_nonneg_right ?_ o.le
    dsimp only
    grw [p4, h1, big _ far, ← exp_add, exp_le_exp]; linarith)
  have η0 := (rampDist_nonneg ..).trans (near 0)
  have up := test_fixes_upper R (v := v) (a := D.thick h (√j - t) (p, v)) (σ := F (p, v)) (η := η) e _ ((wide R S N (j + m)).upper F ι t √j (p, v) 1)
    (Subtype.ext (by simpa [e, smul_comm (χ.coeff _), χ, div_eq_mul_inv, ← map_zsmul] using g.sum_chi_term fr N (S.basisDeg N b) (ℓ ^ (j + m))⁻¹)) fix fun k => by
      rw [Marking.upper, pow_one, map_pow, pow_succ', mul_smul, rampDist_aut]
      convert near k using 2 <;> simp only [Marking.upper, Nat.cast_one, Nat.cast_add] <;> ring_nf
  refine (stair_le R (by simpa [wideBox] using from_wideBox R S F ι t √j 1 N (j + m))
    (by simpa only [Marking.upper, pow_one] using from_wideBox R S F ι t _ _ N _) b (g.not_dvd_chi _) (e := e 0) rfl).trans ?_
  have down := fix 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_mul, add_zero] at down
  grw [up, rampDist_le_l2Dist, down, deg, hN, small, one_mul, show √m ≤ √j by gcongr,
    show √j * (ε j + 2 * η) ≤ j * (ε j + 2 * η) by gcongr; exact sqrt_le_left j.cast_nonneg |>.2 (by nlinarith)]
  nlinarith [show 0 ≤ (1 + j) * √j * ε j by positivity]

theorem midMean_flat (hM : Moderate M) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), ∀ t ξ P, ∀ h ∈ Ioc 0 (M j),
    h⁻¹ ≤ M j → Far j ξ → Far j P → (wide R S N n).midMean F ι t h ξ P (lowWide R S N j n) ≤ ε j := by
  obtain ⟨ε, hε, low⟩ := midMean_stair R S F hι hM
  obtain ⟨δ, hδ, alike⟩ := GaloisMarks.alike_of_fixed (F := F) (ok := S.Good) hι ((Moderate.index.pow 10).max hM)
  refine ⟨fun j => j * |ε j + 2 * δ j| + 2 * δ j, by tiny, ?_⟩
  filter_upwards [low, alike, bounded_wide R S, eventually_bounded L S, eventually_far one_pos one_half_pos, eventually_cast_ge 16, eventually_cast_ge gauss4]
    with j low alike bounded size far j1 j4 N hN n ⟨l, hm⟩ t ξ P h hh inv hξ hP
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨rank, index, -⟩ := size N hN
  have rank : (S.rank N + 1 : ℝ) ≤ j := by have := S.rank_pos N; norm_cast; omega
  have mj : m ≤ j := by omega
  rw [one_mul, ← sqrt_eq_rpow] at far
  have far' : Far j (3 * √j) := far.mono (by linarith [sqrt_nonneg j])
  replace alike (c : Digit →₀ ℝ) (l : c.sum (fun _ a => a ^ 2) ≤ (S.rank N * m + m) * (2 * j) ^ 2) :=
    alike _ (bounded_mono (bounded N hN _ hm) le_sup_left) t h hh.1 (le_sup_of_le_right hh.2) (le_sup_of_le_right inv) _ (R.neutral_q c) (R.mean_q c) <| by
      rw [MomentLE, R.law_q, lintegral_gauss4]
      refine ENNReal.ofReal_le_ofReal (le_sup_of_le_left ?_)
      have := gauss4_nonneg
      grw [l, coe_toNNReal _ (by positivity), ← add_one_mul, rank, mj, j4]
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 9]
  obtain ⟨c, move⟩ := alike (ones (block (S.rank N) true j (j + m)))
    (le_trans (by simp) (le_mul_of_one_le_right (by positivity) (by nlinarith))) ⊤ (by simp)
    (le_sup_of_le_left (by simpa using one_le_pow₀ (by linarith))) fun g _ => act_low ..
  replace move (ξ P a b) := abs_le.1 (move ξ P a b 1)
  simp only [map_one, one_smul] at move
  suffices (wide R S N (j + m)).midMean F ι t h (√j) (3 * √j) (lowWide R S N j (j + m)) ≤ j * |ε j + 2 * δ j| by
    linarith [(move _ _ hξ hP).2, (move _ _ far far').1]
  have I (z z') := (integrable_mid F (wide R S N (j + m)) ι t h √j (3 * √j) z).sub' (integrable_mid F (wide R S N (j + m)) ι t h √j _ z')
  refine (integral_mono (integrable_mid ..) (integrable_finsetSum _ fun _ _ => I _ _) fun _ => low_le_sum R _ _).trans ?_
  rw [integral_finsetSum _ fun _ _ => I _ _]
  refine (Finset.sum_le_card_nsmul _ _ |ε j + 2 * δ j| fun b _ => le_trans ?_ (le_abs_self _)).trans (by rw [Finset.card_fin, nsmul_eq_mul]; gcongr; linarith)
  have le : update (1 : ℕ → ℕ) b 0 ≤ 1 := by simp
  obtain ⟨c, move⟩ := alike _ ((sum_stair_sq (S.rank N) j m le).trans (by gcongr)) (S.kernel N 1) (S.finrank_field N 1 ▸ Module.finrank_pos.ne')
    (le_sup_of_le_left ((Nat.cast_le.2 index).trans (le_self_pow₀ (by linarith) (by simp)))) fun g k => act_stair j m le (.inr k)
  have one := move _ _ far far' 1
  rw [map_one, one_smul] at one
  have other := move _ _ far far' (S.translateBasisElement N b)⁻¹
  have := low N hN m mj t h hh b
  rw [integral_sub (integrable_mid ..) (integrable_mid ..)]
  simp only [Marking.midMean, abs_le] at this one other
  linarith

theorem wideBox_flat : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), ∀ t ξ g, Far j ξ →
    pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) ≤ ε j := by
  obtain ⟨ε, hε, flat⟩ := midMean_flat R S F hι (.const 1)
  refine ⟨fun j => 4 * ε j, by tiny, ?_⟩
  filter_upwards [flat, eventually_window D] with j flat mass N hN n hn t ξ g far
  have pos (ξ g) := pair_wideBox_low R S F ι t ξ g N (j := j) (n := n) (by grind)
  have e : pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) = pair ((wide R S N n).avg F ι t ξ) (lowWide R S N j n) := by
    rw [← pair_aut ((wide R S N n).act g) (Marking.avg ..), wideBox, wide_act, act_low]
  have := (integral_mono (integrable_const (pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) / 2)) (integrable_mid ..) fun ω => ?_).trans
    (flat N hN n hn t ξ ξ 1 (by simp) (by simp) far far)
  · rw [integral_const, smul_eq_mul] at this; nlinarith [(mass ξ far).1, pos ξ g]
  · dsimp only
    grw [div_le_iff₀' two_pos, ← le_midRampPairing, ← pair_le_rampPairing, ← pair_le_rampPairing, e, Marking.upper, pow_one, ← pos, add_zero]

end GaussianFoundations.Motives.Boxes
