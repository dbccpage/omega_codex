import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Existence

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain IsGain rampExcess_mem)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {w w' : Nat.Primes →₀ ℝ} {s s' : ℝ} {p : Nat.Primes}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {z R : L.SubspaceFlag} (h : Loaded w s m)
include h

theorem le_pair (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂loads D w ≤ pair (average D w s m) z :=
  (integral_mono (h.marks.pair (.const z)).integrable (integrable_gain D h z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n, gain] using gain_le (z := z) D h

theorem gain_le_mul (z) : gain D w s m z ≤ (∫ ω, ‖m ω‖ ∂loads D w) * ‖z‖ := by
  rw [← integral_mul_const]
  exact integral_mono (integrable_gain D h _) (h.marks.norm.integrable.mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem norm_le : ‖average D w s m‖ ≤ ∫ ω, ‖m ω‖ ∂loads D w := by
  have : 0 ≤ ∫ ω, ‖m ω‖ ∂loads D w := integral_nonneg fun _ => Flag.norm_nonneg _
  nlinarith [(gain_average D h).2.ge.trans (gain_le_mul D h _), div_nonneg (average D w s m).height.toReal_nonneg h.pos.le]

theorem height_le : (average D w s m).height ≤ .ofReal (s * (∫ ω, ‖m ω‖ ∂loads D w) ^ 2 / 4) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (gain_average D h).1 (by have := h.pos; positivity), mul_div_assoc, ← div_le_iff₀' h.pos]
  linarith [(gain_average D h).2.ge.trans (gain_le_mul D h _), sq_nonneg (2 * ‖average D w s m‖ - ∫ ω, ‖m ω‖ ∂loads D w)]

theorem gain_four (k : BddFlags m') (Y Y') :
    gain D w s m Y - gain D w s m' Y - gain D w s m Y' + gain D w s m' Y' ≤ (∫ ω, d2 (m ω) (m' ω) ∂loads D w) * d2 Y Y' := by
  have i := integrable_gain D h
  have j := integrable_gain D (h.of_marks k)
  have c := integral_mono ((((i Y).sub (j Y)).sub (i Y')).add (j Y')) ((h.marks.d2 k).integrable.mul_const (d2 Y Y'))
    fun _ => (le_of_abs_le (response_four_point ..)).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))
  rwa [integral_add' (((i Y).sub (j Y)).sub (i Y')) (j Y'), integral_sub' ((i Y).sub (j Y)) (i Y'), integral_sub' (i Y) (j Y), integral_mul_const] at c

theorem le_rise (k : BddFlags m') : d2 (average D w s m) (average D w s m') ^ 2 ≤
    ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 - 2 * (gain D w s m' (average D w s m) - gain D w s m (average D w s m)) := by
  linarith [(gain_average D h).2, gain_le D (h.of_marks k) (gain_average D h).1, d2_sq (average D w s m) (average D w s m'),
    Flag.pair_comm (average D w s m) (average D w s m')]

theorem rise_le (k : BddFlags m') : ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 - 2 * (gain D w s m' (average D w s m) - gain D w s m (average D w s m)) ≤
    (∫ ω, d2 (m ω) (m' ω) ∂loads D w) ^ 2 - ((∫ ω, d2 (m ω) (m' ω) ∂loads D w) - d2 (average D w s m) (average D w s m')) ^ 2 := by
  have := le_rise D (h.of_marks k) h.marks
  rw [d2_comm] at this; linarith [gain_four D h k (average D w s m) (average D w s m')]

theorem d2_le (k : BddFlags m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w := by
  have n : 0 ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w := integral_nonneg fun _ => by simp
  nlinarith [(le_rise D h k).trans (rise_le D h k)]

theorem excess_le (k : BddFlags m') (j : BddReal c) :
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w := by
  have h' := h.of_marks k
  have I := integrable_sumRampPairing D h k j
  have i := j.integrable (μ := loads D w)
  have a := (isGain D h).shift_le (c := 0) (isGain_sum D h k j) fun X Z l => by
    have g := integrable_gain D h
    rw [zero_mul, add_zero, gain, gain, ← integral_sub (g _) (g _), ← integral_sub (I _) (I _)]
    exact integral_mono ((g _).sub (g _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).1
  have b := (isGain D h').shift_le (c := ∫ ω, c ω ∂loads D w) (isGain_sum D h k j) fun X Z l => by
    have g := integrable_gain D h'
    rw [gain, gain, ← integral_sub' (g _) (g _), ← integral_sub (I _) (I _), ← integral_mul_const, ← integral_add ((g _).sub (g _)) (i.mul_const _)]
    exact integral_mono (((g _).sub (g _)).add (i.mul_const _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).2
  have l := mean_mono (sup_le a b)
  rw [shift_zero, ← average_eq D h, ← average_eq D h', mean_sup_shift, IsGain.mean_flag, mean_eq D h'] at l
  have e := bddReal_excess h.marks k j
  replace l := l.trans (integral_mono (I _) ((k.mean.add j).add e).integrable fun _ => (sumRampPairing_top ..).trans_le (add_le_add le_rfl (rampExcess_mem ..).2))
  rw [integral_add (k.mean.add j).integrable e.integrable, integral_add k.mean.integrable i] at l
  simpa using l

theorem map_eq {f : Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : f.IsSpec) (onto : Function.Surjective f) (b : ∀ X, Bdl (f X) ↔ Bdl X)
    (k : ∀ X, Bdl X → ht (f X) = ht X) (r : ∀ v a (y z : L.SubspaceFlag), response v a (y.map f) (z.map f) = response v a y z) :
    average D w s (fun ω => (m ω).map f) = (average D w s m).map f := by
  refine average_eq_of D (h.of_marks ⟨((continuous_flagMap f e).comp_stronglyMeasurable h.marks.1 :), by simpa only [e.norm] using h.marks.2⟩) fun t => ?_
  obtain ⟨y, l⟩ := isSteps D h t
  refine ⟨(b _).2 y, onto.forall.2 fun X x => ?_⟩
  rw [b] at x
  simpa only [gain, map_apply, ← map_ind, r, k _ x, k _ y, e.rk_eq] using l X x

theorem perm_eq (g) : average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g)) :=
  map_eq D h (Map.isEmb_ofEmb _).toIsSpec (fun X => ⟨perm g⁻¹ X, by simp⟩) (by simp) (fun _ => ht_perm g) fun v a => rampPairing_perm v a g

theorem on_of {S} (o : ∀ ω, (m ω).In (On S ·)) : (average D w s m).In (On S ·) := fun t => by
  obtain ⟨A, a, n, d⟩ := (StronglyMeasurable.isSeparable_range h.marks.1).exists_countable_dense_subset
  choose! T l c i using fun y (k : y ∈ A) => In.exists_countable (y := y.1) (S := S) (by obtain ⟨ω, rfl⟩ := a k; exact o ω)
  refine ⟨_, iUnion₂_subset l, n.biUnion c, fun g e => ?_⟩
  have k (ω) : (m ω).map (.ofEmb (perm g)) = m ω := congrArg Sq.val <|
    EqOn.closure (fun y k => Sq.ext ((i y k).perm_eq fun x m => e x (mem_biUnion k m))) (continuous_flagMap _ (Map.isEmb_ofEmb (perm g)).toIsSpec) continuous_id (d ⟨ω, rfl⟩)
  simpa [k] using DFunLike.congr_fun (perm_eq D h g).symm t

theorem smul_eq_smul (k : Loaded w' s' m') (e : ∀ ω, (s * w ω.1) • m ω = (s' * w' ω.1) • m' ω) : average D w' s' m' = (s / s') • average D w s m := by
  classical
  have p := h.pos; have q := k.pos
  have f {w s m S} (h : Loaded w s m) (l : w.support ⊆ S) (z) :
      s * gain D w s m z = ∑ p ∈ S, ∫ v, response v (D.ord p v) ((s * w p) • m (p, v)) z ∂placesOver D p := by
    rw [gain, integral_loads h.nonneg l (integrable_gain D h _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae ((ae_liesOver D p).mono fun v o => (rampPairing_smul_left v _ _ o.pos (mul_nonneg h.pos.le (h.nonneg p))).symm)
  have g (z) : gain D w' s' m' z = s * gain D w s m z / s' := by
    rw [eq_div_iff q.ne', mul_comm, f h (Finset.subset_union_left (s₂ := w'.support)), f k (Finset.subset_union_right (s₁ := w.support))]
    simp only [Prod.forall.1 e]
  refine average_eq_of D k fun t => ?_
  rw [Flag.smul_apply _ (div_pos p q)]
  refine (isSteps D h _).imp_right fun l X x => ?_
  simp only [g]; generalize average D w s m _ = Z at l ⊢
  convert mul_le_mul_of_nonneg_left (l X x) (div_pos p q).le using 1 <;> field_simp

theorem congr_loads (k : ∀ p, 0 ≤ w' p) (e : ∀ ω, m ω ≠ 0 → w ω.1 = w' ω.1) : average D w' s m = average D w s m := by
  simpa [h.pos.ne'] using smul_eq_smul D h ⟨k, h.pos, h.marks⟩ fun ω => by by_cases x : m ω = 0 <;> simp [x, e]

theorem d2_add_smul_le (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (i : BddReal c) (p : ∀ ω, 0 ≤ c ω) {ε : ℝ} (e : ∫ ω, c ω ∂loads D w = ε) :
    d2 (average D w s fun ω => m ω + c ω • R) (average D w s m + ε • R) ≤ √(2 * ε * pair (average D w s m) R) := by
  have k := h.marks.add ((BddFlags.const R).smul i)
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) (d2_le D (h.of_marks k) h.marks) 2
  have b := (integral_mono (i.integrable.mul_const (‖R‖ ^ 2)) (k.pair (.const R)).integrable fun ω => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]; linarith [l ω]) (le_pair_add_left (m ω) (c ω • R) R)).trans (le_pair D (h.of_marks k) n)
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans ?_)
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem unmarked_le_load (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (u : ∀ v, m (p, v) = 0) {Δ ε : ℝ} (d : 0 < Δ) (e : 0 < ε) :
    ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      pair (average D w s m) R + √(2 * ε * pair (average D w s m) R) / ε * ‖average D w s m‖ + ε * s / Δ / 2 * ‖R‖ ^ 2 := by
  classical
  wlog o : w p = ε generalizing w
  · have k (q) : 0 ≤ w.update p ε q := by rw [Finsupp.update_apply]; split_ifs; exacts [e.le, h.nonneg q]
    rw [← congr_loads D h k fun ω n => by rw [Finsupp.update_apply]; grind]; exact this ⟨k, h.pos, h.marks⟩ (by simp)
  have one {f : PrimePlace L → ℝ} (i : Integrable f (loads D w)) (x : ∀ q ≠ p, ∀ v, f (q, v) = 0) : ∫ ω, f ω ∂loads D w = ε * ∫ v, f (p, v) ∂placesOver D p := by
    rw [integral_loads h.nonneg le_rfl i, Finset.sum_eq_single p (by simp +contextual [x]) (by simp +contextual), o]
  have i : BddReal fun ω : PrimePlace L => if ω.1 = p then (1 : ℝ) else 0 :=
    BddReal.comp (f := fun q => if q = p then 1 else 0) ⟨.of_discrete, 1, by grind⟩ measurable_fst
  have a := d2_add_smul_le D h n l i (fun _ => by positivity) (ε := ε) (by simpa using one i.integrable (by simp +contextual))
  have k := h.of_marks (h.marks.add ((BddFlags.const R).smul i))
  have b := sub_le_sub (gain_le D k (gain_average D h).1) (gain_average D h).2.ge
  rw [gain, gain, ← integral_sub' (integrable_gain D k _) (integrable_gain D h _), one ((integrable_gain D k _).sub (integrable_gain D h _)) (by simp +contextual)] at b
  generalize average D w s (fun ω => _ + _) = Y' at a b
  generalize average D w s m = Y at a b ⊢
  have c := (le_of_abs_le (abs_pair_sub_le Y' (Y + ε • R) Y)).trans (mul_le_mul_of_nonneg_right a Y.norm_nonneg)
  rw [pair_add_self, pair_smul_right _ _ e.le] at c
  have j (c : ℝ) (y z : L.SubspaceFlag) : Integrable (fun v => response v (c * D.ord p v) y z) (placesOver D p) :=
    .of_bound (measurable_id.response ((measurable_order _).const_mul c)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)
  have x := integral_mono_ae (j Δ Y R) ((j (s * ε) R Y).add (integrable_const (ε * s / Δ / 2 * ‖R‖ ^ 2))) <| (ae_ord_pos D p).mono fun v q =>
    (rampPairing_exchange v Y R (mul_pos d q) (div_pos (mul_pos e h.pos) d)).trans_eq (by simp only [Pi.add_apply]; congr 2; field_simp)
  rw [integral_add' (j ..) (integrable_const _), integral_const] at x
  simp only [markOrder, Pi.sub_apply, u, o, zero_add, ite_true, Flag.one_smul, rampPairing_zero_left, sub_zero] at b
  refine x.trans (add_le_add (le_of_mul_le_mul_left ?_ e) (by simp))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ e.ne']; linarith

theorem unmarked_le (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (u : ∀ v, m (p, v) = 0) {Δ η : ℝ} (d : 0 < Δ)
    (e : pair (average D w s m) R ≤ η) : ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by
  have c : Continuous fun η => η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by fun_prop
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi η)) (eventually_nhdsWithin_of_forall fun t (k : η < t) => ?_)
  have q : 0 < t := by linarith [(integral_nonneg l).trans (le_pair D h n)]
  have e := e.trans k.le
  refine (unmarked_le_load D h n l u d (Real.sqrt_pos.2 q)).trans (add_le_add (add_le_add e (mul_le_mul_of_nonneg_right ?_ (by simp))) ?_)
  · rw [div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt q.le, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_pos.2 q]
  · have : 0 ≤ √t * ‖R‖ ^ 2 * (s / Δ) := by have := h.pos; positivity
    exact le_of_eq_of_le (by ring) (half_le_self this)

end GaussianFoundations.SlidingFunctions.Averages
