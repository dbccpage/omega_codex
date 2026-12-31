import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.NarrowAverages
import Gln.GaussianModel.Foundations.Motives.Boxes.Comparison

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {ℓ N n j k : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} {A A' : Style M Z} {B κ : ℝ}

namespace BlindLevelPairingComparison

variable (M) in
theorem eventually_room : ∀ᶠ j : ℕ in atTop, ∀ N, 10 * N ≤ j → N + M.slack ≤ j ∧ ∀ n ≤ 2 * j, N + 2 * √n ≤ j := by
  filter_upwards [M.eventually_slack, eventually_cast_ge 32] with j h big N l
  refine ⟨h N l, fun n k => ?_⟩
  rify at l k
  linarith [show √n ≤ j / 4 from (sqrt_le_left (by positivity)).2 (by nlinarith)]

section
variable (A) (p : 0 < N) (l : N + M.slack ≤ j)
include p l

theorem norm_le_load (t z) : ‖T.narrow c N j A t z‖ ≤ T.load A z :=
  (T.norm_avg_le (marked T c A p l) t z).trans (T.total_mono (marked T c A p l).norm A.narrow.confined (A.norm_marks_le c _ _ _) z)

omit [Averaging L] in
theorem pair_marks (le : j ≤ n) (ζ) : 0 ≤ pair (A.marks c N n T.galois ζ) (R.low M.s j n) := by
  rw [Style.marks, pair_smul_left _ _ (A.nonneg ζ), Digits.low, ← R.flag_digits]
  exact mul_nonneg (A.nonneg ζ) (c.pair_mark_nonneg (M.ample p l _ _) le (A.finitary_shift ζ) (.digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right))

theorem pair_narrow (le : j ≤ n) (t z) : 0 ≤ pair (T.narrow c N n A t z) (R.low M.s j n) :=
  (T.total_nonneg (pair_marks T c A p l le) z).trans (T.le_pair_avg (marked T c A p (l.trans le)) t z (R.neutral_q _))

end

omit [Sheaves L] [Places L] [Averaging L] hℓ in
theorem on_low (s) (κ : ℝ) : (κ • R.low s j n).In (On (R.site '' (block 0 s 0 j ∪ range .inr))ᶜ ·) :=
  ((centred_q R subset_rfl).mono (R.disjoint_sites (disjoint_left.2 (by
    rintro (⟨_, _, _⟩ | _) <;> simp +contextual))).subset_compl_right).on.smul (isLat_class _) _

theorem d2_narrow_low (p : 0 < N) (l : N + k + M.slack ≤ j) (le : j ≤ n) (t) {z} (load : T.load A z ≤ κ) :
    d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤
      √(2 * κ * pair (T.narrow c N n A t z) (R.low M.s j n)) + κ * markDigitError c k := by
  have l' : N + M.slack ≤ j := by omega
  have a := marked T c A p l'
  have b := marked T c A p (l'.trans le)
  have s := A.narrow.confined
  have r := s.marked (.const (R.low M.s j n))
  have up := T.d2_avg_add_le (R := R.low M.s j n) b s t z A.nonneg (R.neutral_q _) (pair_marks T c A p l' le)
  have down := (T.d2_avg_le (b.add r) (a.add r) t z).trans (T.total_mono ((b.add r).d2 (a.add r)) (by fun_prop)
    (fun ζ => d2_mark_low M _ c _ p l le (A.finitary_shift ζ) (A.nonneg ζ)) z)
  rw [T.avg_add_apart a r t z (fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _) fun _ => on_low _ _,
    T.avg_const (y := R.low M.s j n) s A.nonneg (R.neutral_q _), T.total_mul_const] at down
  have e (y : L.SubspaceFlag) := Boxes.add_smul_add_smul y (R.low M.s j n) (T.total_nonneg A.nonneg z) (sub_nonneg.2 (show T.total A.strength z ≤ κ from load))
  rw [add_sub_cancel] at e
  have := pair_narrow T c A p l' le t z
  have := markDigitError_nonneg c k
  rw [← e, ← e]
  exact (d2_add_le ..).trans ((d2_triangle ..).trans ((add_le_add ((d2_comm ..).trans_le up) down).trans (by gcongr <;> exact load)))

theorem load_le_norm (M : Coefs ℓ) (B K : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∃ j : ℕ, N + 2 * √n ≤ j ∧ j ≤ n ∧
    ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z,
      T.load A z / √M.s - (C + pair (T.narrow c N n A t z) (R.low M.s j n)) / √N ≤ ‖T.narrow c N n A t z‖ := by
  refine ⟨4 * B ^ 2 * (√K + 1 + c.C * √K), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (M.slack ^ 2)] with N p big n l top
  obtain ⟨g, g1, g2⟩ : ∃ g : ℕ, 2 * √n ≤ g ∧ g < 2 * √n + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have le : N + g ≤ n := by rify at l p ⊢; linarith [show √n ≤ n / 3 from (sqrt_le_left (by positivity)).2 (by nlinarith)]
  have room : N + M.slack ≤ N + g := by rify; linarith [le_sqrt_of_sq_le (show (M.slack : ℝ) ^ 2 ≤ n from mod_cast by omega), sqrt_nonneg n]
  refine ⟨N + g, by simpa, le, fun A f e t z => ?_⟩
  have m := marked T c A p (room.trans le)
  have := A.narrow.confined
  have C0 := c.C_pos
  have s1 : 1 ≤ √M.s := by simpa using le_trans (by simp) M.independent.fintype_card_le_finrank
  have root : √n ≤ √K * √N := by rw [← sqrt_mul' _ (by positivity)]; gcongr
  have one (ζ) : A.strength ζ * (√N - c.C * √K * √M.s) ≤ pair (A.marks c N n T.galois ζ) (low R 0 M.s 0 n) := by
    rw [Style.marks, pair_smul_left _ _ (A.nonneg ζ)]
    refine mul_le_mul_of_nonneg_left ?_ (A.nonneg ζ)
    simp only [Lead.mark, e, Pi.zero_apply, add_zero]
    have v : IsVariable N (coefficient 0 n _) := (M.ample p room (A.type ζ) (T.galois ζ)).variesOn le fun _ _ _ => rfl
    have := (abs_pair_sub_le _ _ (low R 0 M.s 0 n)).trans (mul_le_mul_of_nonneg_right (c.near v) (by simp))
    grw [pair_smul_left _ _ (by positivity), R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul, sqrt_mul (by positivity), root] at this
    nth_rw 2 [low] at this
    rw [← R.flag_digits, R.pair_flag_of_factors v.reads_lead (.digits _) fun _ _ e => congrArg _ (dependsOn_coefficient _ _ _ (restrict_eq_iff_eqOn.1 e)),
      inv_mul_eq_div, div_sqrt, show c.C / √N * (√M.s * (√K * √N)) = c.C * √K * √M.s by field_simp] at this
    linarith [neg_le_of_abs_le this]
  have all : T.load A z * _ ≤ _ := (T.total_mul_const ..).ge.trans ((T.total_mono (by fun_prop) (by fun_prop) one z).trans (T.le_pair_avg m t z (R.neutral_q _)))
  have near : d2 (low R 0 M.s 0 n) (R.low M.s (N + g) n) ≤ √M.s * (√N + (√K + 1)) := by
    rw [Digits.low, ← block, R.d2_q, show _ - _ = ones (block 0 M.s 0 (N + g)) by ext (⟨_, _, _⟩ | _) <;> simp [ones_apply]; clear * - le; grind,
      R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul, sqrt_mul (by positivity)]
    gcongr; rw [sqrt_le_left (by positivity)]; push_cast
    linarith [sq_sqrt N.cast_nonneg, sqrt_nonneg N, sqrt_nonneg K, sq_nonneg √K]
  have d := le_of_abs_le ((abs_pair_sub_le _ _ (T.narrow c N n A t z)).trans (mul_le_mul_of_nonneg_right near (by simp)))
  simp only [Flag.pair_comm _ (T.narrow c N n A t z)] at d
  have a := mul_le_mul_of_nonneg_right ((norm_le_load T c A p (room.trans le) t z).trans (load_le T f z)) (show 0 ≤ √M.s * (√K + 1) by positivity)
  have b := mul_le_mul_of_nonneg_right (load_le T f z) (show 0 ≤ c.C * √K * √M.s by positivity)
  rw [sub_le_iff_le_add, add_div' _ _ _ (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [le_mul_of_one_le_right (pair_narrow T c A p room le t z) s1]

variable [Values T] (I : M.Integral)
include I

theorem pair_narrow_low_le (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ ε j := by
  obtain ⟨α, hα, flat⟩ := pair_narrowAverage_low_le T c I B
  obtain ⟨ε, hε, above⟩ := exists_tiny_above hα
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 flat, above, eventually_room M] with j flat above room N p l n hn A f t z high
  exact (flat n hn.1 N p j ((room N l).2 n hn.2) hn.1 A (f.mono le_rfl hn.1) t z high).trans (above.2 n hn.1)

theorem lower (big : 4 * B ^ 2 ≤ κ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤ ε j := by
  obtain ⟨α, hα, flat⟩ := pair_narrow_low_le T c I B
  obtain ⟨β, hβ, small⟩ := exists_tiny_slip_le c
  have : 0 ≤ κ := le_trans (by positivity) big
  refine ⟨fun j => √(2 * κ * α j) + κ * β j, by tiny, ?_⟩
  filter_upwards [flat, small, eventually_log_pow_le 4 3, eventually_ge_atTop (4 * M.slack + 4)] with j flat small a b N p l n hn A f t z high
  grw [d2_narrow_low T c (k := j / 2) p (by omega) hn.1 t ((load_le T f z).trans big), flat N p l n hn A f t z high,
    small _ (by linarith [show (j : ℝ) ≤ 4 * (j / 2 : ℕ) from mod_cast by omega])]

theorem norm_step (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j := by
  obtain ⟨κ, big⟩ := exists_ge_ge (4 * B ^ 2) 0
  obtain ⟨big, κ0⟩ := big
  obtain ⟨α, hα, flat⟩ := pair_narrow_low_le T c I B
  obtain ⟨β, hβ, down⟩ := lower T c I big
  refine ⟨fun j => 2 * (κ + κ * √(M.s * j)) * β j + 2 * κ * α j, by tiny, ?_⟩
  filter_upwards [flat, down, eventually_room M] with j flat down room N p l n hn A f t z high
  replace room := (room N l).1
  have size (m) (k : j ≤ m) : ‖T.narrow c N m A t z + κ • R.low M.s j n‖ ≤ κ + κ * √(M.s * j) := by
    have := d2_add_add_le (T.narrow c N m A t z) 0 (κ • R.low M.s j n) 0
    simp only [add_zero, d2_zero] at this
    grw [this, norm_le_load T c A p (room.trans k), load_le T f, big, Flag.norm_smul _ κ0, Digits.low, ← block, R.norm_ones, card_block,
      show n - j ≤ j by grind, Nat.cast_mul]
  have d : |‖T.narrow c N n A t z + κ • R.low M.s j n‖ ^ 2 - ‖T.narrow c N j A t z + κ • R.low M.s j n‖ ^ 2| ≤ 2 * (κ + κ * √(M.s * j)) * β j := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (by simp) (by simp))]
    exact mul_le_mul (by linarith [size n hn.1, size j le_rfl])
      (le_trans (by simpa using abs_dist_sub_le (Sq.mk _) (Sq.mk _) (Sq.mk 0)) (down N p l n hn A f t z high)) (abs_nonneg _) (by positivity)
  have o := centred_narrow T c A p room t z
  rw [Flag.norm_add_sq, Flag.norm_add_sq, (factors_on disjoint_compl_right).pair_eq o.on (on_low _ κ), o.mean, pair_smul_right _ _ κ0, abs_le] at d
  rw [abs_le]; constructor <;>
    linarith [mul_le_mul_of_nonneg_left (flat N p l n hn A f t z high) κ0, mul_nonneg κ0 (pair_narrow T c A p room hn.1 t z), d.1, d.2]

theorem ramp_level_bound (B : ℝ) : ∃ κ > (0 : ℝ), ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A A' : Style M Z, A.Fits B j →
    A'.Fits B j → ∀ t z z', High n (Z.pos z) → High n (Z.pos z') → ∀ v a η, ∀ s > 0,
      let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
      (midRampPairing v a (T.narrow c N n A t z) (T.narrow c N n A' t z') (R.low M.s j n) ≤ η → |δ n - δ j| ≤ 2 * κ / s * η + (s + |ε j|)) ∧
      (response v a (T.narrow c N n A t z) (R.low M.s j n) ≤ η → response v a (T.narrow c N n A' t z') (R.low M.s j n) ≤ η →
        δ j ≤ δ n + (2 * κ / s * η + (s + |ε j|))) := by
  obtain ⟨κ, big⟩ := exists_gt (4 * B ^ 2)
  have κ0 : 0 < κ := lt_of_le_of_lt (by positivity) big
  obtain ⟨ε, hε, down⟩ := lower T c I big.le
  refine ⟨κ, κ0, fun j => 2 * ε j, by tiny, ?_⟩
  filter_upwards [down, eventually_room M] with j down room N p l n hn A A' f f' t z z' high high' v a η s s0
  replace room := (room N l).1
  have d := (rampDist_le_l2Dist v a ..).trans (down N p l n hn A f t z high)
  have d' := (rampDist_le_l2Dist v a ..).trans (down N p l n hn A' f' t z' high')
  have e := rampDist_add_apart v a (centred_narrow T c A p room t z).on (centred_narrow T c A' p room t z').on (on_low (n := n) _ κ)
  have q := mul_nonneg κ0.le (pair_narrow T c A p room hn.1 t z)
  have q' := mul_nonneg κ0.le (pair_narrow T c A' p room hn.1 t z')
  rw [← pair_smul_right _ _ κ0.le] at q q'
  have root {x} (h : x ^ 2 ≤ 8 * (κ * η)) : |x| ≤ 2 * κ / s * η + s := by
    rw [div_mul_eq_mul_div, div_add' _ _ _ s0.ne', le_div_iff₀ s0]; linarith [sq_nonneg (|x| - 2 * s), sq_abs x]
  simp only [← mul_le_mul_iff_right₀ (c := η) κ0, ← midRampPairing_smul_right _ _ _ _ _ κ0.le, ← rampPairing_smul_right _ _ _ _ κ0.le]
  generalize T.narrow c N n A t z = y, T.narrow c N n A' t z' = y', T.narrow c N j A t z = w, T.narrow c N j A' t z' = w', κ • R.low M.s j n = r at *
  have k (y y' w w' : L.SubspaceFlag) : rampDist v a y y' ≤ rampDist v a y w + (rampDist v a w w' + rampDist v a y' w') := by
    grw [rampDist_comm v a y', ← rampDist_triangle, ← rampDist_triangle]
  have up := k (y + r) (y' + r) (w + r) (w' + r)
  replace down := k (w + r) (w' + r) (y + r) (y' + r)
  rw [rampDist_comm v a (w + r) (y + r), rampDist_comm v a (w' + r)] at down
  have := le_abs_self (2 * ε j)
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have := abs_le.1 (root ((sq_rampDist_sub_le v a q q').trans (by linarith)))
    rw [abs_le]; constructor <;> linarith
  · have one {y} (q : 0 ≤ pair y r) (h : response v a y r ≤ κ * η) := le_of_abs_le <| root (x := 2 * √(2 * (response v a y r - pair y r))) <| by
      rw [mul_pow, sq_sqrt (by linarith [pair_le_rampPairing v a y r])]; linarith
    linarith [one q h, one q' h', rampDist_add_le v a y y' r]

theorem ladder_window (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t z P,
    High n (Z.pos z) → High n P → InMean (window D 1 P) (ε j) fun ω η => ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      let δ (l) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω)); |δ n - δ j| ≤ η := by
  obtain ⟨κ, κ0, ε, hε, step⟩ := ramp_level_bound T c I B
  obtain ⟨α, hα, flat⟩ := narrow_mul_theta_low_le T c I B C
  obtain ⟨β, hβ, above⟩ := exists_tiny_above hα
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hβ
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * κ * s j + 4 * (s j + |ε j|)) (by tiny)
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 flat, eventually_forall_ge_atTop.2 ((eventually_room M).and (step.and (above.and sq))), eventually_gt_atTop 0]
    with j sum flat H j0 N p hN n hn h hh t z P high hP
  let δ (A A' : Style M Z) (ω : PrimePlace L) (l) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω))
  let Q (l m ω η) := ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j → |δ A A' ω m - δ A A' ω l| ≤ η
  refine sum n hn (fun l x => InMean (window D 1 P) x (Q l n)) (fun x h => .zero h (by simp [Q])) fun l a m b c d x y ih le => ?_
  obtain ⟨room, step, ⟨-, above⟩, s0, sq⟩ := H l a
  have jm := a.trans b
  refine InMean.add (Q := Q l m) ?_ ih le fun ω x y h k A A' f f' => by grw [abs_sub_le _ (δ A A' ω m), h A A' f f', k A A' f f', add_comm]
  refine (flat m jm N p l ((room N (hN.trans a)).2 m c) b h (Icc_subset_Icc (by gcongr) (by gcongr) hh) t z P (high_of_le high d) (high_of_le hP d)).affine
    (2 * κ / s l) (s l + |ε l|) (by positivity) (by grw [above m b, sq, window_mass]; apply le_of_eq; field_simp) (.of_forall fun ω η k A A' f f' => ?_)
  exact (step N p (hN.trans a) m ⟨b, c⟩ A A' (f.mono le_rfl a) (f'.mono le_rfl a) t z _ (high_of_le high d)
    ((high_of_le high d).trans (by simp [Z.pos_mul, T.pos_θ, log_natCast_nonneg])) _ _ η _ s0).1 (k A A' (f.mono le_rfl jm) (f'.mono le_rfl jm))

theorem ladder_prime (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ →
    2 * log p ≤ ξ → WithError D p (ε j) fun v η => ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
        δ j ≤ δ n + η ∧ (z = z' → δ n ≤ δ j + η) := by
  obtain ⟨κ, κ0, ε, hε, step⟩ := ramp_level_bound T c I B
  obtain ⟨α, hα, flat⟩ := midRampPairing_narrow_low_le T c I B C
  obtain ⟨β, hβ, above⟩ := exists_tiny_above hα
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hβ
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * κ * s j + (s j + |ε j|)) (by tiny)
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 flat, eventually_forall_ge_atTop.2 ((eventually_room M).and (step.and (above.and sq))), eventually_gt_atTop 0]
    with j sum flat H j0 N N0 hN n hn t ξ p g high hp
  let Q (l m v η) := ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
    ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
      let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z'); δ l ≤ δ m + η ∧ (z = z' → δ m ≤ δ l + η)
  refine sum n hn (fun l x => InMean (placesOver D p) x (Q l n)) (fun x h => .zero h (by simp [Q])) fun l a m b c d x y ih le => ?_
  obtain ⟨room, step, ⟨-, above⟩, s0, sq⟩ := H l a
  have jm := a.trans b
  refine InMean.add (Q := Q l m) ?_ ih le fun v x y h k r hr A A' f f' z z' e e' => ?_
  swap
  · obtain ⟨h, h'⟩ := h r hr A A' f f' z z' e e'; obtain ⟨k, k'⟩ := k r hr A A' f f' z z' e e'
    dsimp only at h h' k k' ⊢; exact ⟨by linarith, fun e => by linarith [h' e, k' e]⟩
  refine (flat m jm N N0 l ((room N (hN.trans a)).2 m c) b t ξ p g (high_of_le high d) hp).affine
    (2 * κ / s l) (s l + |ε l|) (by positivity) (by grw [above m b, sq, probReal_univ]; apply le_of_eq; field_simp) ?_
  filter_upwards [ae_ord_pos D p] with v o η k r hr A A' f f' z z' e e'
  replace k {A A'} (f : Style.Fits A B j) (f' : Style.Fits A' B j) := k r (le_trans (by gcongr) hr) A A' (f.mono le_rfl jm) (f'.mono le_rfl jm)
  have far {z} (e : Z.pos z = ξ ∨ Z.pos z = ξ + log p) : High m (Z.pos z) :=
    (high_of_le high d).trans (by obtain e | e := e <;> simp [e, log_natCast_nonneg])
  obtain ⟨h, h'⟩ := step N N0 (hN.trans a) m ⟨b, c⟩ A A' (f.mono le_rfl a) (f'.mono le_rfl a) t z z' (far e) (far e') v r η _ s0
  refine ⟨h' (by simpa using k f f z e) (by simpa using k f' f' z' e'), ?_⟩
  rintro rfl
  exact sub_le_iff_le_add'.1 (le_of_abs_le (h (k f f' z e)))

theorem ladder_norm (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A : Style M Z, A.Fits B j → ∀ t z, High n (Z.pos z) →
    |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, step⟩ := norm_step T c I B
  obtain ⟨η, hη, sum⟩ := hε.levels
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 step] with j sum step N p hN n hn A f t z high
  refine sum n hn (fun l x => |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N l A t z‖ ^ 2| ≤ x) (by simp) fun l a m b b' d x y ih le => ?_
  grw [abs_sub_le _ (‖T.narrow c N m A t z‖ ^ 2), ih, step l a N p (hN.trans a) m ⟨b, b'⟩ A (f.mono le_rfl a) t z (high_of_le high d), add_comm, le]

theorem le_norm (B : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - C / √N ≤ ‖T.narrow c N n A t z‖ := by
  obtain ⟨C, bound⟩ := load_le_norm T c M B 10
  obtain ⟨α, hα, flat⟩ := pair_narrowAverage_low_le T c I B
  obtain ⟨β, hβ, down⟩ := ladder_norm T c I B
  refine ⟨C + 1 + 1, ?_⟩
  filter_upwards [bound, eventually_forall_ge_atTop.2 (flat.and (down.and ((hα.eventually_le one_pos).and (hβ 1)))), eventually_gt_atTop 0]
    with N bound H p n l A f e t z high
  have ten : N ≤ 10 * N := by omega
  obtain ⟨flat, down, a, b⟩ := H _ ten
  obtain ⟨j, gap, le, bound⟩ := bound _ le_rfl (by simp)
  specialize bound A f e t z
  grw [flat N p j gap le A (f.mono le_rfl ten) t z (high_of_le high l), a] at bound
  have := neg_le_of_abs_le ((down N p le_rfl n l A (f.mono le_rfl ten) t z high).trans ((le_of_abs_le b).trans
    (show _ ≤ (1 / √N) ^ 2 by rw [one_div, inv_pow, sq_sqrt (by positivity), pow_one]; gcongr)))
  have n0 := (T.narrow c N n A t z).norm_nonneg
  have : ‖T.narrow c N (10 * N) A t z‖ ≤ ‖T.narrow c N n A t z‖ + 1 / √N :=
    le_of_sq_le_sq (by linarith [show 0 ≤ ‖T.narrow c N n A t z‖ * (1 / √N) by positivity]) (by positivity)
  rw [add_div]; linarith

end BlindLevelPairingComparison

open BlindLevelPairingComparison
variable [Values T]

theorem ladder (I : M.Integral) : Ladder T c M where
  lower B := ⟨4 * B ^ 2 + 1, by positivity, lower T c I (by simp)⟩
  norm := ladder_norm T c I
  window B C := (ladder_window T c I B C).imp fun _ h => ⟨h.1, h.2.mono fun _ h N p l n k A A' f f' b hb t z P high hP =>
    (h N p l n k b hb t z P high hP).integral_le (fun _ => abs_nonneg _) fun _ _ h => h A A' f f'⟩
  prime := ladder_prime T c I
  le_norm := le_norm T c I

theorem weakBound (I : T.MostlyIntegral M) : WeakBound T c M := by
  refine ⟨fun B K ε p => ?_⟩
  obtain ⟨C, bound⟩ := load_le_norm T c M B K
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos p) K
  filter_upwards [bound, eventually_forall_ge_atTop.2 (eventually_pair_narrow_low_le T c I B δ0), eventually_gt_atTop 0,
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (C + 1)).eventually_le_const (half_pos p)]
    with N bound flat N0 (big : _ / √N ≤ _) n l top A f e t z high
  obtain ⟨j, gap, le, bound⟩ := bound n l top
  grw [← bound A f e t z, flat n (by omega) N N0 j gap le A (f.mono le_rfl (by omega)) t z high, top, ← add_assoc, add_div, big, div_div,
    mul_self_sqrt N.cast_nonneg, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  linarith

end GaussianFoundations.SlidingFunctions
