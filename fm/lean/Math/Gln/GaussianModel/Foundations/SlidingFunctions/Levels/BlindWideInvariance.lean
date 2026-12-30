import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Comparison
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Product

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology Matrix MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z}
  {R : Digits L ℓ} {M : Coefs ℓ}

theorem pairs_mid {v : L.Place} (r : RegularPlace v) (a : ℝ) : Pairs (rampDist v a) (midRampPairing v a) where
  le_d2 := rampDist_le_l2Dist v a
  zero := by simp
  smul y y' z _ := midRampPairing_smul_right v a y y' z
  aut := midRampPairing_aut v a
  le_add := le_midRampPairing_add v a
  four _ _ _ _ _ _ := le_of_abs_le (midResponse_four_point ..)
  apart b b' c e e' f _ _ := by simp [r.midRampPairing_add_add a b.on b'.on c.on e.on e'.on f.on, c.mean, f.mean]

variable (T) in
theorem ae_frobenius {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ :=
  (T.isFrobenius p).mono fun v ⟨σ, f, m⟩ => ⟨σ, f, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ m, mul_one]⟩

variable (M) in
theorem eventually_good : ∀ᶠ J : ℕ in atTop, ∀ p : Nat.Primes, log J ≤ log p → M.Good p := by
  filter_upwards [eventually_forall_ge_atTop.2 M.unramified, eventually_gt_atTop ℓ] with J h l p k
  have : J ≤ p := Nat.cast_le.1 ((log_le_log_iff (Nat.cast_pos.2 (by omega)) (Integers.prime_pos p)).1 k)
  exact ⟨p.2, by omega, h p this p.2⟩

theorem exp_le_pow (k : ℕ) : exp (k / 2) ≤ ℓ ^ k := by
  rw [div_eq_mul_inv, exp_nat_mul]; gcongr
  exact le_trans ((le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])) (mod_cast hℓ.out.two_le)

namespace Wide
variable (W : Wide T R M)

def Bad (C : ℕ) (ξ β : ℝ) : Prop := InMean (weights D) β fun ω η => 0 ≤ η ∧ (M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C) ∨ W.φ (log ω.1 - ξ) ≤ η)

abbrev test (e : Fin M.s → ℤ_[ℓ]) : Aut L := R.gate (BlindLevelPairingComparison.test W.j W.n e)

variable {W} in
theorem Fits.sqrt_le (h : W.Fits J) : √(W.n - W.j : ℕ) ≤ J := by
  grw [Nat.sub_le, h.level, h.pow_le 9, sqrt_le_left J.cast_nonneg]; nlinarith [h.one_le]

variable (T R M)

variable {M} in
theorem exists_no_bad (I : M.Integral) : ∃ C, ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ ξ ≥ log J ^ 2, W.Bad C ξ 0 := by
  obtain ⟨C, small⟩ := I.trace
  refine ⟨C, (eventually_good M).mono fun J good W h ξ far => ⟨0, integrable_zero .., by simp, ae_weights.2 fun p => ?_⟩⟩
  by_cases e : W.φ (log p - ξ) = 0
  · simp [e]
  have g := good p (by nlinarith [neg_le_of_abs_le (h.support e), h.large])
  filter_upwards [ae_frobenius T g] with v ⟨σ, f, e⟩
  exact ⟨le_rfl, .inl (by unfold Coefs.Small Coefs.int Coefs.form; rw [e]; exact small p σ g f)⟩

variable [Averaging L]

theorem test_fixes (C K : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, 0 ≤ ε J ∧ ∀ W : Wide T R M, W.Fits J → ∀ (t z) (a : ℤ) (β), Z.pos z ≤ K * log J ^ 2 →
    |(a : ℝ)| ≤ exp (K * log J ^ 2) → W.Bad C (Z.pos z) β →
      d2 (W.test (a • M.act (T.galois z) *ᵥ M.f) • W.avg t z) (W.avg t z) ≤ ε J + 2 * √(W.m * (M.t + 1) : ℕ) * β := by
  let ε (J : ℕ) := 2 * √(log J ^ 10 + 6) * ((M.t + 1) * exp (-log J ^ 2)) ^ (3⁻¹ : ℝ)
  have := tiny_exp_sq
  refine ⟨fun J => log J * (8 * log J + 4) * ε J, by simp only [ε]; tiny, ?_⟩
  filter_upwards [eventually_log_ge (2 * (K + C * (K + 1)) + 5)] with J big
  refine ⟨by positivity, fun W h t z a β hz ha ⟨η, int, mean, bad⟩ => ?_⟩
  have large := h.large
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, 2 * log J ^ 2 ≤ k ∧ k < 2 * log J ^ 2 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have sq : log J ≤ log J ^ 2 := by nlinarith
  have gap : W.m + k + 1 + log J + 2 * ((K + C * (K + 1)) * log J ^ 2) < W.j := by
    linarith [h.gap, mul_le_mul_of_nonneg_right big (sq_nonneg (log J))]
  have room : W.m + k + 1 + M.slack ≤ W.j := by rify; linarith [h.slack, show 0 ≤ (K + C * (K + 1)) * log J ^ 2 by positivity]
  have m := h.marked
  have φ : Confined fun ζ : Z => W.φ (Z.pos ζ) := ⟨⟨(LipschitzWith.of_dist_le' h.lipschitz).continuous.measurable.comp Z.measurable_pos, _,
    fun _ => (abs_of_nonneg (h.mem _).1).trans_le (h.mem _).2⟩, _, fun _ => h.support⟩
  grw [← T.avg_aut m, T.d2_avg_le (m.aut _) m, ← mean, ← T.total_le (f := fun ζ => W.φ (Z.pos ζ)) (ξ := log J)
    (fun _ => (abs_of_nonneg (h.mem _).1).trans_le (h.mem _).2) (by positivity) (fun _ => h.support) z]
  rw [Frobenius.total, Frobenius.total, ← integral_mul_const, ← integral_const_mul,
    ← integral_add ((T.integrable_total φ z).mul_const _) (int.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (((T.integrable_total φ z).mul_const _).add (int.const_mul _)) ?_
  filter_upwards [bad] with ω ⟨η0, bad⟩
  have φ0 := (h.mem (log ω.1 - Z.pos z)).1
  simp only [mark, aut_smul, T.pos_θ_mul_inv, d2_smul _ _ φ0]
  obtain small | bad := bad
  swap
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    grw [d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, norm_aut, flag, R.norm_flag (h.reads _), bad]; linarith
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases e : W.φ (log ω.1 - Z.pos z) = 0
  · simp [e]
  refine mul_le_mul_of_nonneg_left ((d2_test_wide M (k := k) (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) k1)) (by linarith [h.le]) h.le fun i =>
    ⟨a * M.int M.f i (T.galois (T.θ ω)), ?_, ?_⟩).trans ?_) φ0
  · rw [dotProduct_smul, Int.cast_mul, ← (small i).1, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul]; simp [Coefs.form]
  · obtain ⟨g, e'⟩ := exists_add_of_le (le_self_add.trans room)
    have : log ω.1 ≤ (K + 1) * log J ^ 2 := by linarith [le_of_abs_le (h.support e)]
    rw [e', pow_add _ _ g]; refine mul_lt_mul_of_pos_left ?_ (mod_cast NeZero.pos _)
    grw [Int.cast_mul, abs_mul, ha, (small i).2, ← exp_le_pow g, ← exp_log (Integers.prime_pos ω.1), this, ← exp_nat_mul, ← exp_add, exp_lt_exp]
    rw [e'] at gap; push_cast at gap; linarith
  · simp only [ε]; gcongr
    · exact h.entropy
    · grw [← exp_le_pow k, ← exp_neg, exp_le_exp]; linarith

variable [Values T]

theorem pair_le (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ β ≥ 0, W.Bad C (log J ^ 2) β → ∀ t z, log J ^ 2 ≤ Z.pos z →
    pair (W.avg t z) W.low ≤ ε J + 2 * M.s * √(M.t + 1) * W.n * β := by
  obtain ⟨ε, hε, fix⟩ := test_fixes T R M C 1
  obtain ⟨α, hα, alike⟩ := pair_alike T R M
  refine ⟨fun J => M.s * (ε J * J + α J) + α J, by tiny, ?_⟩
  filter_upwards [fix, alike] with J ⟨ε0, fix⟩ alike W h β β0 bad t z far
  have low := (Z.pos_real (log J ^ 2)).ge
  replace fix := fix W h t (Z.real (log J ^ 2)) 1 β (by simp [Z.pos_real]) (by simp [sq_nonneg]) (by rwa [Z.pos_real])
  simp only [galois_real, map_one, one_mulVec, one_smul] at fix
  obtain ⟨g, basis⟩ := exists_basis M
  have := (pairs_pair.low_le R (j := W.j) (n := W.n) g (W.avg t (Z.real (log J ^ 2))) (W.avg t (Z.real (log J ^ 2)))).trans
    (Finset.sum_le_card_nsmul _ _ (ε J * J + α J + 2 * √(M.t + 1) * W.n * β) fun b _ => ?_)
  · have k := alike W h t _ h.low_tests z _ 1 far low
    simp only [add_self_div_two, Finset.card_fin, nsmul_eq_mul, gal_low] at this k; linarith
  obtain ⟨σ, e⟩ := basis b
  have k := alike W h t _ (h.tests_gate_smul_short g b) _ _ σ low low
  have := pairs_pair.short_le (j := W.j) (h.inner t (Z.real (log J ^ 2))) (h.inner t (Z.real (log J ^ 2))) d2_aut
    (M.act.toMonoidHom.toHomUnits σ * g) b isUnit_one
  rw [show (M.act.toMonoidHom.toHomUnits σ * g).1.col b = M.f from e] at this
  simp only [add_self_div_two, one_smul, map_mul, mul_smul, ← gal_eq] at this ⊢
  have size : 2 * √(W.m * (M.t + 1) : ℕ) * β * √(W.n - W.j : ℕ) ≤ 2 * √(M.t + 1) * W.n * β := by
    grw [Nat.sub_le, show W.m ≤ W.n by linarith [h.ample, h.le]]; push_cast
    rw [sqrt_mul (by positivity)]; linear_combination 2 * √(M.t + 1) * β * mul_self_sqrt W.n.cast_nonneg
  grw [fix] at this
  linarith [mul_le_mul_of_nonneg_left h.sqrt_le ε0]

variable {M} (I : M.Integral)
include I

theorem pair_wideAverage_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t z, log J ^ 2 ≤ Z.pos z → pair (W.avg t z) W.low ≤ ε J := by
  obtain ⟨C, good⟩ := exists_no_bad T R I
  obtain ⟨ε, hε, k⟩ := pair_le T R M C
  exact ⟨ε, hε, by filter_upwards [good, k] with J good k W h using by simpa using k W h 0 le_rfl (good W h _ le_rfl)⟩

theorem test_fixes_pair : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ h ∈ Ioc (0 : ℝ) J, ∀ p : Nat.Primes,
    log p ∈ Icc (log J ^ 2) (2 * log J ^ 2) → InMean (placesOver D p) (ε J) fun v η => ∃ c : ℤ_[ℓ], IsUnit c ∧
      let δ (z) := rampDist v (D.thick h (log J ^ 2 - t) (p, v)) (W.test (c • M.f) • W.avg t z) (W.avg t z)
      δ (Z.real (log J ^ 2)) + δ (Z.real (log J ^ 2) * T.θ (p, v)) ≤ η := by
  obtain ⟨C, none⟩ := exists_no_bad T R I
  obtain ⟨d, poly⟩ := I.poly
  obtain ⟨ε, hε, fix⟩ := test_fixes T R M C (2 * d + 1)
  obtain ⟨δ, hδ, thin⟩ := agrees_tiny T R M
  refine ⟨fun J => 2 * (d * δ J) + (d + 1) * ε J, by tiny, ?_⟩
  filter_upwards [fix, thin, none, eventually_good M] with J ⟨ε0, fix⟩ thin none good W h t b ⟨b0, b1⟩ p ⟨p1, p2⟩
  have P := Integers.log_prime_pos p
  have g := good p (by nlinarith [h.large])
  obtain ⟨Q, deg, coeff, unit, kills⟩ := poly p g
  refine (InMean.sum d (thin W h t (log J ^ 2 + log p) (by linarith) p g)).affine 2 ((d + 1) * ε J) two_pos.le (by simp) ?_
  filter_upwards [ae_frobenius T g, ae_ord_pos D p] with v ⟨σ, fr, act⟩ o _ ⟨η, e, near⟩
  subst e
  refine ⟨Q.coeff 0, not_not.1 (by rwa [PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd]), ?_⟩
  have pos (k : ℕ) : Z.pos (Z.real (log J ^ 2) * T.θ (p, v) ^ k) = log J ^ 2 + k * log p := by simp [Z.pos_mul, Z.pos_real, T.pos_θ]
  let e (k) := Q.coeff k • M.act σ ^ k *ᵥ M.f
  replace fix (k) (l : k ≤ d) := fix W h t (Z.real (log J ^ 2) * T.θ (p, v) ^ k) (Q.coeff k) 0 (by grw [pos, l, p2]; push_cast; linarith)
    (calc _ ≤ (p : ℝ) ^ d := mod_cast coeff k
      _ ≤ _ := by grw [← exp_log (Integers.prime_pos p), p2, ← exp_nat_mul, exp_le_exp]; push_cast; linarith)
    (none W h _ (by rw [pos]; exact le_add_of_nonneg_right (by positivity)))
  simp only [map_mul, galois_real, one_mul, map_pow, act, mul_zero, add_zero] at fix
  replace near (k) := near k (Z.real (log J ^ 2) * T.θ (p, v)) (by simpa using pos 1) (D.thick b (log J ^ 2 - t) (p, v))
    (by unfold PrimeDivisors.thick; positivity) (by
      refine mul_le_mul_of_nonneg_right ?_ o.le
      grw [show log J ^ 2 - t ≤ -log J ^ 2 + (log J ^ 2 + log p - t) by linarith, b1, exp_add]; linarith)
  simp only [mul_assoc, ← pow_succ'] at near
  have kill : ∑ k ∈ .range (d + 1), e k = 0 := by
    simpa only [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le deg), sum_mulVec, smul_mulVec, zero_mulVec] using congrArg (· *ᵥ M.f) (kills σ fr)
  rw [show (Q.coeff 0 : ℤ_[ℓ]) • M.f = e 0 by simp only [e, pow_zero, one_mulVec, Int.cast_smul_eq_zsmul]]
  generalize D.thick b (log J ^ 2 - t) (p, v) = a, Z.real (log J ^ 2) = z, T.θ (p, v) = θ at *
  have down : rampDist v a (W.test (e 0) • W.avg t (z * θ ^ 0)) (W.avg t (z * θ ^ 0)) ≤ ε J := (rampDist_le_l2Dist ..).trans (fix 0 d.zero_le)
  rw [pow_zero, mul_one] at down
  dsimp only
  set Y := W.avg t (z * θ)
  have up : rampDist v a (W.test (e 0) • Y) Y ≤ ∑ k ∈ .range d, (ε J + 2 * η k) := by
    rw [Finset.sum_range_succ'] at kill
    rw [eq_neg_of_add_eq_zero_right kill, test, AddChar.map_neg_eq_inv, map_inv, ← rampDist_aut v a (R.gate _), smul_inv_smul, rampDist_comm]
    refine (Finset.le_sum_of_subadditive (fun e => rampDist v a (W.test e • Y) Y) (by simp [test]) (fun e e' => ?_) _ _).trans
      (Finset.sum_le_sum fun k l => ?_)
    · rw [test, AddChar.map_add_eq_mul, map_mul, mul_smul, add_comm]
      exact (rampDist_triangle v a _ (W.test e • Y) _).trans (by simp [test])
    have n := near k
    have := (rampDist_le_l2Dist v a ..).trans (fix (k + 1) (Finset.mem_range.1 l))
    set τ := W.test (e (k + 1)); set X := W.avg t (z * θ ^ (k + 1))
    linarith [rampDist_triangle v a (τ • Y) (τ • X) Y, rampDist_triangle v a (τ • X) X Y, rampDist_aut v a τ Y X, rampDist_comm v a X Y]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at up
  linarith

theorem eventually_wide_midMean_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ h ∈ Icc (J : ℝ)⁻¹ J, ∀ z, log J ^ 2 ≤ Z.pos z →
    ∀ P ≥ log J ^ 2, W.midMean t h P W.low z ≤ ε J := by
  obtain ⟨ε, hε, fix⟩ := test_fixes_pair T R I
  obtain ⟨α, hα, alike⟩ := mid_alike T R M
  refine ⟨fun J => M.s * (4 * |J * ε J| + α J) + α J, by tiny, ?_⟩
  filter_upwards [fix, alike] with J fix alike W h t b hb z far P hP
  have low := (Z.pos_real (log J ^ 2)).ge
  have one := h.one_le
  obtain ⟨g, basis⟩ := exists_basis M
  have i (y) := h.integrable_mid t b (log J ^ 2) y (Z.real (log J ^ 2))
  grw [← W.gal_low 1, alike W h t _ h.low_tests b hb z _ 1 far low P hP _ le_rfl, add_le_add_iff_right]
  refine (integral_mono_ae (i _) (integrable_finsetSum _ fun _ _ => (i _).sub' (i _))
    (ae_window fun p => (ae_liesOver D p).mono fun v r => (pairs_mid r.regular _).low_le R g _ _)).trans ?_
  rw [integral_finsetSum _ fun _ _ => (i _).sub' (i _)]
  refine (Finset.sum_le_card_nsmul _ _ (4 * |J * ε J| + α J) fun k _ => ?_).trans (by rw [Finset.card_fin, nsmul_eq_mul])
  obtain ⟨σ, e⟩ := basis k
  have move := alike W h t _ (h.tests_gate_smul_short g k) b hb _ _ σ low low _ le_rfl _ le_rfl
  have := Boxes.integral_window_le (ε := |J * ε J|) ((i (full R M.s W.j W.n)).sub' (i (W.gal σ • R.gate (linear 1 W.n g) • short R M.s W.j W.n k)))
    fun p m => ?_
  · grw [integral_sub (i _) (i _), window_mass] at this
    rw [integral_sub (i _) (i _)]; unfold midMean at move; linarith
  obtain ⟨p1, p2⟩ := Integers.mem_primesIn.1 m
  refine (fix W h t b ⟨lt_of_lt_of_le (by positivity) hb.1, hb.2⟩ p ⟨p1, by nlinarith [h.large]⟩).affine J 0 J.cast_nonneg
    (by simpa [-abs_mul] using le_abs_self (J * ε J)) ?_
  filter_upwards [ae_liesOver D p] with v r η ⟨c, u, near⟩
  have := (pairs_mid r.regular (D.thick b (log J ^ 2 - t) (p, v))).short_le (j := W.j) (h.inner t (Z.real (log J ^ 2)))
    (h.inner t (Z.real (log J ^ 2) * T.θ (p, v))) (rampDist_aut _ _) (M.act.toMonoidHom.toHomUnits σ * g) k u
  rw [show (M.act.toMonoidHom.toHomUnits σ * g).1.col k = M.f from e, map_mul, map_mul, mul_smul] at this
  have η0 : 0 ≤ η := (add_nonneg (by simp) (by simp)).trans near
  rw [Z.pos_real]
  refine this.trans ?_
  dsimp only at near
  grw [near, h.sqrt_le]; nlinarith

theorem wide_response_avg_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → 2 * log p ≤ ξ →
    InMean (placesOver D p) (ε J) fun v η => ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p → ∀ a ≥ exp (ξ - t) / J * D.ord p v,
      response v a (W.avg t z) W.low ≤ η := by
  refine (exists_tiny (P := fun J ε => ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → 2 * log p ≤ ξ →
    InMean (placesOver D p) ε fun v η => ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p → ∀ a ≥ exp (ξ - t) / J * D.ord p v,
      response v a (W.avg t z) W.low ≤ η) fun A => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  obtain ⟨C, thin⟩ := agrees T R M (A + 2)
  obtain ⟨ε, hε, flat⟩ := pair_wideAverage_low_le T R I
  have small : Tiny fun J => 2 * (ε J + 2 * √(√(ε J)) * J + √(ε J) * J ^ 2 * J ^ (C + 1)) := by tiny
  filter_upwards [thin, flat, small A, eventually_cast_ge 2] with J thin flat small two W h t ξ far p g l
  have P : 2⁻¹ ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  have mean := T.avg_unmarked (p := p) (Δ := exp (ξ - t) / J ^ (C + 1)) h.marked t (Z.real ξ) (R.neutral_q _) h.pair_mark
    (fun v => by_contra fun e => by
      have := neg_le_of_abs_le (h.isMarking.support e)
      rw [T.pos_θ_mul_inv, Z.pos_real] at this; nlinarith [h.large]) (by positivity) (flat W h t _ (by rwa [Z.pos_real]))
  have n0 := W.low.norm_nonneg
  grw [Z.pos_real, div_div_cancel₀ (exp_ne_zero _), h.norm_avg, h.low_tests.norm] at mean
  have same {z z'} (e : Z.pos z = Z.pos z') (v a) : response v a (W.avg t z) W.low = response v a (W.avg t z') W.low := by
    rw [← rampPairing_aut v a (W.gal (T.galois (z / z'))) (W.avg t z'), ← h.avg_mul (by simp [e]), gal_low, div_mul_cancel]
  obtain ⟨η, int, le, near⟩ := thin W h t ξ far p g 1
  have i : Integrable (fun v => response v (exp (ξ - t) / J ^ (C + 1) * D.ord p v) (W.avg t (Z.real ξ)) W.low) (placesOver D p) :=
    BddReal.integrable (by fun_prop)
  refine ⟨_, i.fun_add (int.mul_const J), ?_, ?_⟩
  · grw [integral_add i (int.mul_const _), mean, integral_mul_const, le,
      show ((J : ℝ) ^ (A + 2))⁻¹ * J ≤ ((J : ℝ) ^ A)⁻¹ / 2 by rw [pow_add]; field_simp; exact two]
    linarith [le_of_abs_le small]
  filter_upwards [near, ae_ord_pos D p] with v near o z e a la
  replace near := near _ (Z.pos_real ξ) (exp (ξ - t) / J ^ (C + 1) * D.ord p v) (by positivity)
    (mul_le_mul_of_nonneg_right (by dsimp only; grw [← P, pow_succ]; field_simp; exact two) o.le)
  refine (rampPairing_anti v (a := exp (ξ - t) / J ^ (C + 1) * D.ord p v) _ _ (by positivity)
    (le_trans (by gcongr; exact le_self_pow₀ h.one_le (by simp)) la)).trans ?_
  have η0 := (rampDist_nonneg ..).trans near
  obtain e | e := e
  · rw [same (e.trans (Z.pos_real ξ).symm)]; exact le_add_of_nonneg_right (by positivity)
  · rw [same (z' := Z.real ξ * T.θ (p, v) ^ 1) (by simp [e, Z.pos_mul, Z.pos_real, T.pos_θ])]
    linarith [neg_le_of_abs_le ((abs_rampPairing_sub_left ..).trans (mul_le_mul near h.low_tests.norm n0 η0))]

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide
