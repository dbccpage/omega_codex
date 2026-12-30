import Gln.GaussianModel.Foundations.Motives.Averages.Degree
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w w' : Nat.Primes →₀ ℝ} {s s' : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {z : L.SubspaceFlag} {φ : ℝ → ℝ}

def rampCostMeanDeviation (φ : ℝ → ℝ) (v : L.Place) (a : ℝ) (y z : L.SubspaceFlag) : ℝ≥0∞ := liminf (fun N => cost φ (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop

theorem rampCostMeanDeviation_le (k : IsYoung φ) (v : L.Place) (a) (y z : L.SubspaceFlag) : rampCostMeanDeviation φ v a y z ≤ cost φ y z :=
  liminf_le_of_frequently_le' (.of_forall fun _ => k.cost_differenceMean_mono (fun _ _ => excess_ramp_ramp_le ..) fun _ _ => excess_ramp_ramp_le ..)

theorem rampExcess_mem (v : L.Place) (a) (y z : L.SubspaceFlag) (c) : rampExcess v a y z c ∈ Icc 0 (excess y z c) :=
  ⟨by at_order N p; simp, by at_order N p; exact excess_ramp_ramp_le ..⟩

theorem measurable_rampExcess {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {a c : Ω → ℝ} (h : Measurable v) (k : Measurable a) (l : Measurable c)
    (y z : L.SubspaceFlag) : Measurable fun ω => rampExcess (v ω) (a ω) y z (c ω) := by
  simpa [sumRampPairing_top] using (measurable_sumRampPairing y z ⊤ h k l).fun_sub (l.const_add z.mean)

theorem le_rampCostMeanDeviation (k : IsYoung φ) (v : L.Place) (a) (y z : L.SubspaceFlag) :
    ∫⁻ c, .ofReal (rampExcess v a y z c) ∂k.upper + ∫⁻ c, .ofReal (rampExcess v a z y c) ∂k.neg.upper ≤ rampCostMeanDeviation φ v a y z := by
  have l (y z ν) := (lintegral_congr (μ := ν) fun c => (ENNReal.tendsto_ofReal (tendsto_rampExcess v a y z c)).liminf_eq).ge.trans
    (lintegral_liminf_le fun _ => (antitone_excess ..).measurable.ennreal_ofReal)
  refine (add_le_add (l ..) (l ..)).trans ?_
  simp only [rampCostMeanDeviation, k.cost_meanDeviation_eq_lintegral_excess, atTop_basis.liminf_eq_iSup_iInf, iSup_true]
  exact ENNReal.iSup_add_iSup_le fun i j => le_iSup_of_le (max i j) (le_iInf₂ fun N n =>
    add_le_add (iInf₂_le N (le_of_max_le_left n)) (iInf₂_le N (le_of_max_le_right n)))

variable (h : Avg D w s m)
include h

theorem mean_eq : (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w := by rw [average_eq h, IsGain.mean_flag]; simp [gain]

theorem gain_step (t) : gain D w s m (ind (average D w s m t)) = (average D w s m).meanOn (average D w s m t) + ht (average D w s m t) / s :=
  average_eq h ▸ (isGain h).meanOn_step t

theorem gain_le (f : z.height ≠ ∞) : gain D w s m z ≤ pair (average D w s m) z + z.height.toReal / s := by
  have i := (integrates_pair (average D w s m) z).add ((integrates_ht f).mul s⁻¹)
  rw [div_eq_inv_mul, ← i.eq, ← (integrates_gain h z).eq]
  refine integral_mono_ae (integrates_gain h z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => ?_)
  have := (isGain h).le_meanOn b
  rw [← average_eq h, div_eq_inv_mul] at this; dsimp only; linarith

theorem gain_average : (average D w s m).height ≠ ∞ ∧
    gain D w s m (average D w s m) = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s := by
  have b (t) := (isSteps_average h t).1
  have i := (((integrates_gain h _).sub (integrates_pair (average D w s m) (average D w s m))).mul s).congr (g := fun t => ht (average D w s m t))
    (fun t => by rw [gain_step h]; simp [mul_div_cancel₀ _ h.pos.ne']) rfl
  have f : (average D w s m).height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (b _)] using i.integrable.lintegral_lt_top.ne
  exact ⟨f, by simp [(integrates_ht f).unique i fun _ => rfl, h.pos.ne']⟩

theorem d2_le (k : IsMarks D m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := by
  have h' := h.of_marks k
  obtain ⟨f, e⟩ := gain_average h
  obtain ⟨f', e'⟩ := gain_average h'
  have a := gain_le h f'
  have b := gain_le h' f
  generalize average D w s m = Y, average D w s m' = Y' at *
  have i := integrable_gain h
  have j := integrable_gain h'
  have c := integral_mono ((((i Y).sub (j Y)).sub (i Y')).add (j Y')) ((h.marks.integrable_rampDist k (measurable_markOrder (w := w) s)).mul_const (d2 Y Y'))
    fun _ => le_of_abs_le (response_four_point ..)
  rw [integral_add' (((i Y).sub (j Y)).sub (i Y')) (j Y'), integral_sub' ((i Y).sub (j Y)) (i Y'), integral_sub' (i Y) (j Y), integral_mul_const] at c
  have n : 0 ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := integral_nonneg fun _ => by simp
  unfold gain at a b e e'
  nlinarith [d2_sq Y Y', Flag.pair_comm Y Y']

theorem integrable_rampExcess (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) :
    Integrable (fun ω => rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) (c ω)) (loads D w) :=
  ((integrable_sumRampPairing h k i j ⊤).sub ((k.integrable Flag.mean).add i)).congr (.of_forall (by simp [sumRampPairing_top]))

theorem excess_le (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) : excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤
    ∫ ω, rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) (c ω) ∂loads D w := by
  have h' := h.of_marks k
  have I := integrable_sumRampPairing h k i j
  have a := (isGain h).shift_le (c := 0) (isGain_sum h k i j) fun X Z l => by
    have g := integrable_gain h
    rw [zero_mul, add_zero, gain, gain, ← integral_sub (g _) (g _), ← integral_sub (I _) (I _)]
    exact integral_mono ((g _).sub (g _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).1
  have b := (isGain h').shift_le (c := ∫ ω, c ω ∂loads D w) (isGain_sum h k i j) fun X Z l => by
    have g := integrable_gain h'
    rw [gain, gain, ← integral_sub' (g _) (g _), ← integral_sub (I _) (I _), ← integral_mul_const, ← integral_add ((g _).sub (g _)) (i.mul_const _)]
    exact integral_mono (((g _).sub (g _)).add (i.mul_const _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).2
  have l := mean_mono (sup_le a b)
  rw [shift_zero, ← average_eq h, ← average_eq h', mean_sup_shift, IsGain.mean_flag, mean_eq h'] at l
  simp only [sumRampPairing_top] at l
  rw [integral_add ((k.integrable Flag.mean).fun_add i) (integrable_rampExcess h k i j), integral_add (k.integrable Flag.mean) i] at l
  simpa using l

theorem excess_le_marks (k : IsMarks D m') (i : Integrable c (loads D w)) :
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w := by
  obtain ⟨d, j, e⟩ := i.aemeasurable
  replace i := i.congr e
  rw [integral_congr_ae e, integral_congr_ae (e.mono fun ω => congrArg (excess (m ω) (m' ω)))]
  refine (excess_le h k i j).trans (integral_mono (integrable_rampExcess h k i j) ?_ fun _ => (rampExcess_mem ..).2)
  refine (((h.marks.prod k).integrable fun b => dist b.1 b.2).add i.abs).mono' ((h.marks.prod k).measurable (fun b ω => excess b.1 b.2 (d ω))
    fun _ => (antitone_excess ..).measurable.comp j).aestronglyMeasurable (.of_forall fun ω => ?_)
  have i := ((memLp_sub (m ω) (m' ω)).integrable one_le_two).abs
  exact (norm_integral_le_of_norm_le (i.fun_add (integrable_const |d ω|)) (.of_forall fun x => by rw [Real.norm_eq_abs]; clear * -; grind)).trans_eq
    (by rw [integral_add i (integrable_const _)]; simp [dist_def])

theorem cost_average_meanDeviation_le (k : IsMarks D m') (y : IsYoung φ) {U : Set (PrimePlace L)} (u : MeasurableSet U) (e : ∀ ω ∉ U, m ω = m' ω) {ε : ℝ} (p : 0 < ε)
    (l : (loads D w).real U ≤ ε) : .ofReal ε * cost φ (ε⁻¹ • average D w s m) (ε⁻¹ • average D w s m') ≤
      ∫⁻ ω in U, rampCostMeanDeviation φ ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := by
  have key {m m'} (h : Avg D w s m) (k : IsMarks D m') (e : ∀ ω ∉ U, m ω = m' ω) {φ} (y : IsYoung φ) :
      .ofReal ε * ∫⁻ c, .ofReal (excess (ε⁻¹ • average D w s m) (ε⁻¹ • average D w s m') c) ∂y.upper ≤
        ∫⁻ ω in U, ∫⁻ c, .ofReal (rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) c) ∂y.upper ∂loads D w := by
    have j : Measurable fun x : PrimePlace L × ℝ => rampExcess x.1.2 (markOrder D w s x.1) (m x.1) (m' x.1) x.2 :=
      (h.marks.prod k).measurable_comp measurable_fst (fun b x => rampExcess x.1.2 (markOrder D w s x.1) b.1 b.2 x.2) fun _ =>
        measurable_rampExcess (by fun_prop) (by fun_prop) measurable_snd ..
    rw [lintegral_lintegral_swap j.ennreal_ofReal.aemeasurable, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae (y.ae_nonneg.mono fun c n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rampExcess h k (integrable_const c) measurable_const).restrict
      (.of_forall fun _ => (rampExcess_mem ..).1), ← ENNReal.ofReal_mul p.le, ← excess_smul _ _ _ p.le, ← integral_indicator u]
    simp only [Flag.smul_smul _ p.le (inv_nonneg.2 p.le), mul_inv_cancel₀ p.ne', Flag.one_smul]
    refine ENNReal.ofReal_le_ofReal (le_trans (antitone_excess _ _ ?_)
      ((excess_le h k ((integrable_const c).indicator u) (measurable_const.indicator u)).trans_eq (integral_congr_ae (.of_forall fun ω => ?_))))
    · rw [integral_indicator_const _ u, smul_eq_mul]; gcongr
    · by_cases x : ω ∈ U
      · simp [x]
      · simpa [x, e ω x, excess_self _ le_rfl] using rampExcess_mem ω.2 (markOrder D w s ω) (m ω) (m' ω) 0
  rw [y.cost_meanDeviation_eq_lintegral_excess, mul_add]
  exact (add_le_add (key h k e y) (key (h.of_marks k) h.marks (fun ω x => (e ω x).symm) y.neg)).trans
    ((le_lintegral_add ..).trans (lintegral_mono fun _ => le_rampCostMeanDeviation y ..))

theorem map_eq {f : Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : f.IsSpec) (onto : Function.Surjective f) (b : ∀ X, Bdl (f X) ↔ Bdl X)
    (k : ∀ X, Bdl X → ht (f X) = ht X) (r : ∀ v a (y z : L.SubspaceFlag), response v a (y.map f) (z.map f) = response v a y z) :
    average D w s (fun ω => (m ω).map f) = (average D w s m).map f := average_eq_of (h.map (·.map f)) fun t => by
  obtain ⟨y, l⟩ := isSteps_average h t
  refine ⟨(b _).2 y, onto.forall.2 fun X x => ?_⟩
  rw [b] at x
  simpa only [gain, map_apply, ← map_ind, r, k _ x, k _ y, e.rk_eq] using l X x

theorem perm_eq (g) : average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g)) :=
  map_eq h (Map.isEmb_ofEmb _).toIsSpec (fun X => ⟨perm g⁻¹ X, by simp⟩) (by simp) (fun _ => ht_perm g) fun v a => rampPairing_perm v a g

theorem on_of {S} (o : ∀ ω, (m ω).In (On S ·)) : (average D w s m).In (On S ·) := fun t => by
  choose! T l c i using forall_mem_range (p := fun y : L.SubspaceFlag => ∃ T ⊆ S, T.Countable ∧ y.In (On T ·)).2 fun ω => (o ω).exists_countable
  refine ⟨_, iUnion₂_subset l, h.marks.countable.biUnion c, fun g e => ?_⟩
  have k (ω) := (i (m ω) ⟨ω, rfl⟩).perm_eq fun x m => e x (mem_biUnion (mem_range_self ω) m)
  simpa [k] using DFunLike.congr_fun (perm_eq h g).symm t

theorem smul_eq_smul (k : Avg D w' s' m') (e : ∀ p, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) = (s' * w' p) • m' (p, v)) :
    s • average D w s m = s' • average D w' s' m' := by
  classical
  have p := h.pos; have q := k.pos
  have f {w s m S} (h : Avg D w s m) (l : w.support ⊆ S) (z) :
      s * gain D w s m z = ∑ p ∈ S, ∫ v, response v (D.ord p v) ((s * w p) • m (p, v)) z ∂placesOver D p := by
    rw [gain, integral_loads h.nonneg l (integrable_gain h _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae ((ae_liesOver D p).mono fun v o => (rampPairing_smul_left v _ _ o.pos (mul_nonneg h.pos.le (h.nonneg p))).symm)
  have g (z) : gain D w' s' m' z = s * gain D w s m z / s' := by
    rw [eq_div_iff q.ne', mul_comm, f h (Finset.subset_union_left (s₂ := w'.support)), f k (Finset.subset_union_right (s₁ := w.support))]
    exact Finset.sum_congr rfl fun p _ => integral_congr_ae ((e p).mono fun v e => by simp only [e])
  rw [average_eq_of k (Y := (s / s') • average D w s m) fun t => ?_, Flag.smul_smul _ q.le (by positivity), mul_div_cancel₀ _ q.ne']
  rw [Flag.smul_apply _ (div_pos p q)]
  refine (isSteps_average h _).imp_right fun l X x => ?_
  simp only [g]; generalize average D w s m _ = Z at l ⊢
  convert mul_le_mul_of_nonneg_left (l X x) (div_pos p q).le using 1 <;> field_simp

end GaussianFoundations.Motives.Averages
