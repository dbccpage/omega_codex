import Gln.GaussianModel.Foundations.Motives.Boxes.Flatness
import Gln.GaussianModel.Foundations.Motives.Reductions.Order
import Gln.GaussianModel.Foundations.Motives.Reductions.FlagDistance

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window mem_primesIn)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Digit} (M : Lead R) (S : System ℓ r)

theorem sqTail_le {y : L.SubspaceFlag} {c b : ℝ} (h : y.MomentLE (b * c)) (p : 0 < b) (q : 0 ≤ c) : y.sqTail b ≤ c := by
  refine le_of_mul_le_mul_left ?_ p
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), sqTail, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((y.integrable_sqTail b).const_mul b) (.of_forall fun _ => by positivity)]
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h
  rw [mul_max_of_nonneg _ _ p.le]; exact max_le (by nlinarith [sq_nonneg (x ^ 2 - b), sq_nonneg x]) (by rw [mul_zero]; positivity)

theorem tiny_mix : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), mixError M S N n ≤ ε j := by
  have l1 : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have T := Tiny.rpow_neg l1 (c := 8⁻¹) (by simp)
  have := M.C_pos
  refine ⟨fun j => 2 * (M.C * (2 * (ℓ : ℝ) ^ (-(8⁻¹ * j : ℝ))) ^ (3⁻¹ : ℝ)) * √(j * (2 * j)), by tiny, ?_⟩
  filter_upwards [eventually_bounded L S, eventually_ge_atTop 8] with j h hj N hN n ⟨a, b⟩
  have := (h N hN).1
  rw [mixError, slack, rpow_neg (by positivity), ← rpow_natCast]
  gcongr
  · exact l1.le
  · rw [inv_mul_le_iff₀ (by simp)]; norm_cast; omega
  · omega
  · norm_cast

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) {ι : ℝ}

variable {M S} in
theorem abs_rampDist_low (B : Box M S) (v a) {j n t ξ ξ' A A' g g' y y' ε} (h : d2 y (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε)
    (h' : d2 y' (B.gal j g' • B.thin F ι t j ξ' A' + B.low j n) ≤ ε) :
    |rampDist v a y y' - rampDist v a (B.gal j g • B.thin F ι t j ξ A) (B.gal j g' • B.thin F ι t j ξ' A')| ≤ 2 * ε := by
  rw [← R.rampDist_add (B.disjoint_low j n) v a (B.from_gal_thin F ι t j ξ A g) (B.from_gal_thin F ι t j ξ' A' g') (B.from_low j n)]
  generalize B.gal j g • _ + B.low j n = z, B.gal j g' • _ + B.low j n = z' at *
  replace h := (rampDist_le_l2Dist v a ..).trans h
  replace h' := (rampDist_le_l2Dist v a ..).trans h'
  have T := rampDist_triangle (L := L) v a
  rw [abs_le]; constructor <;> linarith [T y z y', T z z' y', T z y z', T y y' z', rampDist_comm v a y z, rampDist_comm v a y' z']

variable [PrimeWeights] [GaloisMarks F S.Good] (hι : ι ∈ Ioc 0 (1 / 2))
include hι

theorem thin_flat : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := wideBox_flat R S F hι
  obtain ⟨δ, hδ, k⟩ := tiny_mix M S
  refine ⟨_, hε.add hδ, ?_⟩
  filter_upwards [h, k, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  exact (pair_le_wide B F ι t ξ A g (hj.trans_le hn.1).ne' hn.1).trans (add_le_add (h _ f n hn t ξ g far) (k _ f n hn))

theorem lower : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := thin_flat M S F hι
  have T : Tiny fun j => (ℓ ^ j : ℝ)⁻¹ := by simpa using Tiny.rpow_neg (ℓ := ℓ) (mod_cast hℓ.out.one_lt) one_pos
  refine ⟨fun j => √(2 * ε j) + M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ), by tiny, ?_⟩
  filter_upwards [h, (eventually_degree_windowLoads hι.1).far, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  grw [d2_thin_low B F ι t ξ A g hj.ne' hn.1 (k ξ far), h B f n hn t ξ A g far]

theorem project : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n + B.negLow j n) (B.gal j g • B.thin F ι t j ξ A) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := lower M S F hι
  refine ⟨ε, hε, h.mono fun j h B f n hn t ξ A g far => ?_⟩
  rw [← (R.factors (B.disjoint_low j n)).add_cancel (B.from_gal_thin F ι t j ξ A g) (B.from_low j n) (R.from_neg_ones _) (R.q_add_neg _)]
  exact (d2_add_add_le ..).trans (by simpa [Box.negLow] using h B f n hn t ξ A g far)

theorem energy_step : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A, Far j ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := lower M S F hι
  obtain ⟨δ, hδ, k⟩ := thin_flat M S F hι
  refine ⟨fun j => 2 * (1 + √(j * j)) * ε j + 2 * δ j, by tiny, ?_⟩
  filter_upwards [h, k, eventually_bounded L S, eventually_gt_atTop 0] with j h k size hj B f n ⟨b, c⟩ t ξ A far
  replace h := h B f n ⟨b, c⟩ t ξ A 1 far
  replace k := k B f n ⟨b, c⟩ t ξ A 1 far
  have pos := B.pair_thin_low F ι t ξ A 1 hj.ne' b
  simp only [map_one, one_smul] at h k pos
  have norm (i) : ‖B.thin F ι t i ξ A + B.low j n‖ ≤ 1 + √(j * j) := by
    have := (size _ f).1
    grw [Flag.norm_add_le, B.norm_thin_le, Box.low, R.norm_ones, card_block, Nat.cast_mul]; gcongr <;> omega
  have := mul_le_mul (add_le_add (norm n) (norm j)) ((abs_norm_sub_le ..).trans h) (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _)), ← abs_mul, ← sq_sub_sq, Flag.norm_add_sq, Flag.norm_add_sq,
    (R.factors (B.disjoint_low j n)).pair_eq (B.from_thin F ι t j ξ A) (B.from_low j n), B.mean_low] at this
  rw [abs_le] at this ⊢; constructor <;> linarith

theorem energy : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≥ j, ∀ t ξ A, Far n ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := energy_step M S F hι
  obtain ⟨η, hη, sum⟩ := hε.levels
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 h] with j sum h B f n hn t ξ A far
  refine sum n hn (fun l x => |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t l ξ A‖ ^ 2| ≤ x) (by simp) fun l a m b c d x y ih le => ?_
  exact (abs_sub_le ..).trans ((add_le_add ih (h l a B (f.mono a) m ⟨b, c⟩ t ξ A (far.of_le (by omega)))).trans (by linarith))

theorem le_energy : ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ n ≥ J, ∀ t ξ, Far n ξ → 2 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t n ξ‖ ^ 2 := by
  obtain ⟨ε, hε, h⟩ := energy M S F hι
  filter_upwards [h, hε 2, eventually_bounded L S, (eventually_degree_windowLoads hι.1).far, eventually_ge_atTop 48]
    with J h small size one hJ B f hκ n hn t ξ far
  have J0 : J ≠ 0 := by omega
  have half := (B.avg_thin F ι t J ξ .plain).le_pair (C := 2⁻¹) (R.neutral_q (ones (B.digits J))) <| .of_forall fun ω => by
    simpa [B.mark_eq _ _ J0] using M.half_le_mark (B.variesOn (F ω) 0 J0) (.digits (B.digits J))
      (fun _ _ e => B.dependsOn_arg J _ _ (restrict_eq_iff_eqOn.1 e)) fun _ _ e => B.dependsOn_u J (restrict_eq_iff_eqOn.1 e)
  grw [one ξ (far.of_le hn), one_mul, pair_le, R.norm_ones] at half
  have card : ((B.digits J).card : ℝ) ≤ J ^ 2 / 12 := by
    have : (B.digits J).card ≤ B.κ + S.rank B.N * J := (Finset.card_union_le ..).trans (by simp)
    rw [le_div_iff₀ (by simp)]; norm_cast; nlinarith [(size _ f).1]
  have : 3 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t J ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (by simp) half 2
    grw [mul_pow, sq_sqrt (by positivity), card] at this
    rw [mul_inv_le_iff₀ (by positivity), Box.box, Box.thin]; linarith
  linarith [neg_le_of_abs_le (h B f n hn t ξ .plain far), le_of_abs_le small]

theorem far_ramps (B : Box M S) {c : ℝ} (hc : 0 < c) : ∃ h > 0, ∀ᶠ n in atTop, ∀ t ξ P, Far n ξ → Far n P →
    ∫ ω, rampDist ω.2 (D.thick h (ξ - t) ω) (B.box F ι t n ξ) (B.upper F ι t n ξ ω 1) ∂window D 1 P ≤ c := by
  obtain ⟨C, first⟩ := GaloisMarks.ramps (F := F) (ok := S.Good) hι (Moderate.index.pow 10) 1
  obtain ⟨ε, hε, low⟩ := lower M S F hι
  obtain ⟨δ, hδ, flat⟩ := midMean_flat R S F hι (Moderate.index.pow C)
  obtain ⟨μ, hμ, mix⟩ := tiny_mix M S
  obtain ⟨s, hs, sq⟩ := exists_tiny_sq (hδ.max hμ)
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * s j + 2 * (3 * s j + 2 * |ε j|)) (by tiny)
  obtain ⟨j, first, sum, H, bounded, good, f, small, j1, hj⟩ := (first.and <| sum.and <|
    (eventually_forall_ge_atTop.2 (low.and <| flat.and <| mix.and <| sq.and (eventually_window D))).and <| (Box.eventually_bounded M S).and <|
    (eventually_good S).and <| B.eventually_fits.and <| (hη.eventually_le (half_pos hc)).and <| (eventually_ge_atTop 1).and (eventually_cast_ge (c / 4)⁻¹)).exists
  refine ⟨((j : ℝ) ^ C)⁻¹, by positivity, (eventually_ge_atTop j).mono fun n hn t ξ P hξ hP => ?_⟩
  set a := D.thick ((j : ℝ) ^ C)⁻¹ (ξ - t)
  let W (l) := ∫ ω, rampDist ω.2 (a ω) (B.box F ι t l ξ) (B.upper F ι t l ξ ω 1) ∂window D 1 P
  have I (l) : Integrable (fun ω => rampDist ω.2 (a ω) (B.box F ι t l ξ) (B.upper F ι t l ξ ω 1)) (window D 1 P) := by
    simpa using integrable_rampDist₂ F (B.marking l) ι t _ ξ P
  have start : W j ≤ 2 * (c / 4) := by
    refine (integral_window_le (I j) fun p m => ?_).trans (mul_le_mul_of_nonneg_right ((H j le_rfl).2.2.2.2 P (hP.of_le hn)).2 (by positivity))
    refine withError_mono (first _ (bounded B f j (by omega)) t p (let g := good p ((hP.of_le hn).mono (mem_primesIn.1 m).1); ⟨g.inertia_le _ _, g⟩) ξ (hξ.of_le hn))
      (by rw [pow_one]; exact inv_le_of_inv_le₀ (by positivity) hj) ?_
    filter_upwards [ae_thick_pos D p] with v o η h
    simpa using h 1 _ (o _ _ (by positivity)) le_rfl
  suffices W n ≤ W j + η j by linarith
  refine sum n hn (fun l x => W n ≤ W l + x) (by simp) fun l jl m lm ml mn x y ih le => ?_
  obtain ⟨low, flat, mix, ⟨s0, sq⟩, mass⟩ := H l jl
  replace hξ := hξ.of_le (lm.trans mn); replace hP := hP.of_le (lm.trans mn)
  replace low (ξ g k) := (low B (f.mono jl) m ⟨lm, ml⟩ t ξ .plain g k).trans (le_abs_self _)
  replace mix := (mix _ (f.mono jl) m ⟨lm, ml⟩).trans (le_of_max_le_right sq)
  have big : (j : ℝ) ^ C ≤ l ^ C := by gcongr
  have one : 1 ≤ (j : ℝ) ^ C := one_le_pow₀ (mod_cast j1)
  replace flat := (flat _ (f.mono jl) m ⟨lm, ml⟩ t ξ P ((j : ℝ) ^ C)⁻¹ ⟨by positivity, (inv_le_one_of_one_le₀ one).trans (one.trans big)⟩
    (by simpa) hξ hP).trans (le_of_max_le_left sq)
  have J := (integrable_mid F (wide R S B.N m) ι t ((j : ℝ) ^ C)⁻¹ ξ P (lowWide R S B.N l m)).const_mul (2 * (s l)⁻¹)
  have e : (s l)⁻¹ * s l ^ 2 = s l := by field_simp
  have := integral_mono_ae (I m) (((I l).fun_add J).fun_add (integrable_const (3 * s l + 2 * |ε l|))) ?_
  · rw [integral_add ((I l).fun_add J) (integrable_const _), integral_add (I l) J, integral_const_mul, integral_const, smul_eq_mul] at this
    rw [Marking.midMean] at flat
    grw [flat, (mass P hP).2] at this
    linarith
  rw [Marks.window_eq_loads]
  refine ae_loads.2 fun p _ => ?_
  filter_upwards [midRampPairing_le_wide B F ι t (by omega) lm p] with v wide
  have sq := sq_rampDist_sub_le v (a (p, v)) (B.pair_thin_low F ι t ξ .plain 1 (by omega) lm)
    (B.pair_thin_low F ι t (ξ + log p) .plain (F (p, v)) (by omega) lm)
  grw [wide, mix, show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc] at sq
  replace sq := (le_sqrt_of_sq_le sq).trans (sqrt_le_affine (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans sq) (by simp)) s0)
  have down := le_of_abs_le (abs_rampDist_low F B v (a (p, v)) (low ξ 1 hξ) (low (ξ + log p) (F (p, v)) (hξ.mono (by simp [log_natCast_nonneg]))))
  simp only [wideBox, map_one, one_smul, Box.upper, Marking.upper, Box.box, pow_one, Nat.cast_one, one_mul] at sq down ⊢
  linarith

theorem crossing (B : Box M S) (ε) (hε : ε > 0) : ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η := by
  obtain ⟨h, h0, H⟩ := far_ramps M S F hι B (c := ε / 10) (by positivity)
  refine ⟨ε / 80 * h, by positivity, ?_⟩
  have big (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ 10 := ((tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [H, GaloisMarks.crossing (F := F) (ok := S.Good) hι (Moderate.index.pow 10), Box.eventually_bounded M S, B.eventually_fits, eventually_window D,
    big (ε / 80 * h), big (ε / 80 * h)⁻¹, big (ε / 5)⁻¹] with n H cross bounded f mass a b c t ξ p g far
  refine withError_mono (cross _ (bounded B f n (by omega)) t _ _ (by positivity) a b (by positivity) c (fun ξ far => ?_) p ⟨g.inertia_le _ _, g⟩ ξ far)
    (by linarith) (by simp)
  refine ((eventually_ge_atTop (log n ^ 4)).mono fun P hP => ?_).frequently
  have I := integrable_rampDist₂ F (B.marking n) ι t h ξ P
  refine (em _).elim (fun i => ?_) fun i => (integral_undef i).trans_le (by positivity)
  refine (integral_mono_ae i ((integrable_const (ε / 20)).fun_add I) ?_).trans ?_
  · rw [Marks.window_eq_loads]
    refine ae_loads.2 fun p _ => ?_
    filter_upwards [ae_liesOver D p, ae_thick_pos D p] with v o pos
    refine (reduced_le_rampDist₁ o.regular _ _ (pos h (ξ - t) h0) (pos _ _ (by positivity))).trans (add_le_add ?_ (rampDist₁_le ..))
    rw [div_le_iff₀ (pos _ _ h0)]; unfold PrimeDivisors.thick; linarith
  · rw [integral_add (integrable_const _) I, integral_const, smul_eq_mul]
    simp only [Box.avg_marking, Box.upper_marking]
    grw [H t ξ P far hP, (mass P hP).2]; linarith

theorem exists_rampDist_box_upper_le (B : Box M S) (ε) (hε : ε > 0) : ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η := by
  obtain ⟨b, b0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_pow_atTop two_ne_zero).atTop_mul_const (r := (ε / 4) ^ 2) (by positivity)).eventually_ge_atTop gauss4)).exists
  have tail {y : L.SubspaceFlag} (h : y.MomentLE gauss4) : √(y.sqTail (b ^ 2)) ≤ ε / 4 :=
    (sqrt_le_left (by positivity)).2 (sqTail_le (momentLE_mono h hb) (by positivity) (by positivity))
  obtain ⟨h, h0, H⟩ := crossing M S F hι B ((ε / 4) ^ 2 / b) (by positivity)
  refine ⟨h / (4 * b), by positivity, H.mono fun n H t ξ p g far => ?_⟩
  refine withError_affine (H t ξ p g far) ((ε / 4)⁻¹ * b) (3 * (ε / 4)) (by positivity) (le_of_eq (by field_simp; norm_num)) ?_
  filter_upwards [ae_liesOver D p, ae_thick_pos D p] with v o pos η near k a a0 le
  have η0 := (flagDist_nonneg ..).trans (near 0)
  refine (rampDist_le_reduced o.regular (b := D.thick h (ξ - t) (p, v)) _ _ a0 b0 (by grw [le]; unfold PrimeDivisors.thick; field_simp; rfl)).trans ?_
  grw [tail (B.momentLE_thin ..), tail (by simpa [MomentLE] using B.momentLE_thin F ι t n _ .plain), ← flagDist, near, mul_assoc,
    sqrt_le_affine (s := ε / 4) (by positivity) (by positivity)]
  linarith

end GaussianFoundations.Motives.Boxes
