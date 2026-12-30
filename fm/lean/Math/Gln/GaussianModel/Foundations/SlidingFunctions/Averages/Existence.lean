import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Notation

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain IsGain IsSteps rampLength_eq)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] {α : Type} [MeasurableSpace α] {y z : α → L.SubspaceFlag} {a c : α → ℝ}

theorem sqMeasurable_step (z : L.SubspaceFlag) : SqMeasurable fun t => ind (z t) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun (N : ℝ) t => Sq.mk (ind (z (⌊N * t⌋ / N))))
    (fun N => (SqMeasurable.of_countable fun n : ℤ => ind (z (n / N))).comp (measurable_const_mul N).floor) (tendsto_pi_nhds.2 fun x => ?_)
  have l : ∀ᶠ N : ℝ in atTop, ⌊N * x⌋ / N ∈ Icc (x - 1 / N) x := (eventually_gt_atTop 0).mono fun N p =>
    ⟨by field_simp; linarith [Int.lt_floor_add_one (x * N)], (div_le_iff₀' p).2 (Int.floor_le _)⟩
  have t := (z.tendsto_left x).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_id.const_div_atTop 1).const_sub x) tendsto_const_nhds (l.mono fun _ => And.left) (l.mono fun _ => And.right), l.mono fun _ => And.right⟩)
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).sqrt)

@[fun_prop] theorem bddReal_excess (h : BddFlags y) (k : BddFlags z) (j : BddReal c) : BddReal fun x => excess (y x) (z x) (c x) :=
  ((h.dist k).add j.abs).of_le (by fun_prop) fun x => by
    have i := ((memLp_sub (y x) (z x)).integrable one_le_two).abs
    exact (norm_integral_le_of_norm_le (G := ℝ) (i.fun_add (integrable_const |c x|)) (.of_forall fun x => by rw [Real.norm_eq_abs]; clear * -; grind)).trans_eq
      (by rw [integral_add i (integrable_const _)]; simp [dist_def])

@[fun_prop] theorem bddReal_spread (h : BddFlags y) (k : ℝ) : BddReal fun x => spread (y x) k := by unfold spread; fun_prop

theorem integrates_spread (y : L.SubspaceFlag) : Integrates (fun t => spread y |t|) (‖y‖ ^ 2) := by
  have i := (d2_sq_eq_excess y 0).1.integrable_indicator measurableSet_Ioi
  refine ⟨(i.add i.comp_neg).congr ((volume.ae_ne 0).mono fun t n => ?_), by rw [integral_comp_abs, ← d2_zero, (d2_sq_eq_excess y 0).2]; rfl⟩
  obtain h | h := n.lt_or_gt <;> simp [h, h.le, spread, abs_of_pos, abs_of_neg]

theorem summable_integral_spread (μ : Measure α) [IsFiniteMeasure μ] (h : BddFlags y) {ε : ℝ} (p : 0 < ε) :
    Summable fun n : ℕ => ∫ x, spread (y x) (ε * n) ∂μ := by
  refine (summable_nat_add_iff 1).1 (summable_of_sum_range_le (c := ∫ x, ε⁻¹ * (d2 (y x) 0 ^ 2 / 2) ∂μ)
    (fun _ => integral_nonneg fun _ => spread_nonneg ..) fun n => ?_)
  rw [← integral_finsetSum _ fun _ _ => (bddReal_spread h _).integrable]
  refine integral_mono (integrable_finsetSum _ fun _ _ => (bddReal_spread h _).integrable) (BddReal.integrable (by fun_prop)) fun x => ?_
  have := ((((antitone_excess (y x) 0).add (antitone_excess 0 (y x))).comp_monotone (monotone_mul_left_of_nonneg p.le)).antitoneOn _).sum_le_integral (x₀ := 0) (a := n)
  simp only [zero_add, Function.comp] at this
  refine this.trans ((intervalIntegral.integral_comp_mul_left (spread (y x)) p.ne').trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [mul_zero, intervalIntegral.integral_of_le (by positivity), (d2_sq_eq_excess _ _).2, mul_div_cancel_left₀ _ two_ne_zero]
  exact setIntegral_mono_set (d2_sq_eq_excess _ _).1 (.of_forall (spread_nonneg _)) Ioc_subset_Ioi_self.eventuallyLE

variable [Sheaves L] [Places L]

@[fun_prop] theorem bddReal_sumRampPairing {v : α → L.Place} (h : BddFlags y) (k : BddFlags z) (j : BddReal c) (hv : Measurable v) (ha : Measurable a) (X) :
    BddReal fun x => sumRampPairing (v x) (a x) (c x) (y x) (z x) X := by
  refine .of_le (g := fun x => |c x| * rk X + (spread (y x) 0 + spread (z x) 0)) (by fun_prop) (h.1.measurable_apply₂ k.1
    (fun x y z => sumRampPairing (v x) (a x) (c x) y z X) (fun _ _ => measurable_sumRampPairing _ _ _ hv ha j.1) (fun _ => 1) fun x y z y' z' => ?_)
    fun x => by simpa [sumRampPairing_bot] using abs_sumRampPairing_sub (v x) _ (c x) (y x) (z x) (bot_le (a := X)) 0
  refine le_of_limits ((tendsto_sumRampPairing ..).sub (tendsto_sumRampPairing ..)) tendsto_const_nhds fun N _ => (le_of_abs_le (abs_meanOn_sub_le_dist ..)).trans ?_
  have s (a b c d : (Loc (v x) N).SubspaceFlag) := (integrates_dist (a ⊔ b) (c ⊔ d)).le ((integrates_dist a c).add (integrates_dist b d)) fun _ => dist_sup_sup ..
  grw [sumFlag, sumFlag, s, dist_ramp_ramp_le, dist_ramp_ramp_le]; simpa using add_le_add (dist_le_d2 y y') (dist_le_d2 z z')

variable (D : PrimeDivisors L Nat.Primes) {w : Nat.Primes →₀ ℝ} {s : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {X : L.Sub Unit} {z : L.SubspaceFlag}
  (h : Loaded w s m)
include h

theorem _root_.GaussianFoundations.SlidingFunctions.Loaded.of_marks (k : BddFlags m') : Loaded w s m' := ⟨h.nonneg, h.pos, k⟩

theorem integrable_gain (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  (h.marks.response (.const z) measurable_snd (by fun_prop)).integrable

theorem markedDeg_eq (x : Bdl X) : markedDeg D w s m X = s * gain D w s m (ind X) - ht X := by
  rw [markedDeg, gain, integral_loads h.nonneg le_rfl (integrable_gain D h _), Finset.mul_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun p n => ?_)
  rw [← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae ((ae_liesOver D p).mono fun v o => rampLength_eq o (mul_pos h.pos ((h.nonneg p).lt_of_ne' (by simpa using n))) x _)

theorem integrable_sumRampPairing (k : BddFlags m') (j : BddReal c) (X) :
    Integrable (fun ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X) (loads D w) :=
  (bddReal_sumRampPairing h.marks k j measurable_snd (by fun_prop) X).integrable

theorem isGain_sum (k : BddFlags m') (j : BddReal c) : IsGain s fun X => ∫ ω, sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X ∂loads D w := by
  have I := integrable_sumRampPairing D h k j
  have q := h.pos
  refine ⟨q, by simp [sumRampPairing_bot], fun {X Z} x z => ?_, ?_⟩
  · obtain ⟨δ, a, -, b, e⟩ := (cost_lengthBound_sup x z).exists_loss D
    have d : Integrable (fun ω : PrimePlace L => δ ω.1 ω.2 / (s * w ω.1)) (loads D w) := integrable_loads.2 fun p _ => (a p).div_const (s * w p)
    have l := integral_mono_ae ((I X).add (I Z)) (((I (X ⊔ Z)).add (I (X ⊓ Z))).add d) <| ae_loads.2 fun p n => by
      filter_upwards [e p, ae_liesOver D p] with v e ⟨o, _⟩
      refine sumRampPairing_supermodular _ _ _ _ (mul_pos (mul_pos q n) o) fun N r => ?_
      specialize e _ (div_pos r o)
      rw [div_mul_cancel₀ _ o.ne'] at e
      dsimp only [markOrder]; grw [← e]; field_simp; rfl
    have r : ∫ ω, δ ω.1 ω.2 / (s * w ω.1) ∂loads D w = (∑ p ∈ w.support, ∫ v, δ p v ∂placesOver D p) / s := by
      rw [integral_loads h.nonneg le_rfl d, Finset.sum_div]
      exact Finset.sum_congr rfl fun p n => by have := Finsupp.mem_support_iff.1 n; simp only [integral_div]; field_simp
    rw [integral_add' ((I _).add (I _)) d, integral_add' (I _) (I _), integral_add' (I _) (I _), r] at l
    grw [b] at l; simp only [sub_div, add_div] at l; linarith
  · obtain ⟨ε, p, l⟩ := exists_pos_mul_lt one_pos ((loads D w).real univ)
    refine ⟨⌈∫ ω, |c ω| ∂loads D w⌉₊, _, (summable_integral_spread (loads D w) h.marks p).add (summable_integral_spread (loads D w) k p), fun n X Z le => ?_⟩
    have u : Integrable (fun ω => (ε * n + |c ω|) * (rk Z - rk X)) (loads D w) := BddReal.integrable (by fun_prop)
    have J {m : PrimePlace L → L.SubspaceFlag} (k : BddFlags m) := (bddReal_spread k (ε * n)).integrable (μ := loads D w)
    rw [← integral_sub (I Z) (I X), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (u.add ((J h.marks).add (J k))) (.of_forall fun _ => by exact abs_sumRampPairing_sub _ _ _ _ _ le _)).trans ?_
    rw [integral_add' u ((J h.marks).add (J k)), integral_add' (J h.marks) (J k), integral_mul_const, integral_add (integrable_const _) j.abs.integrable,
      integral_const, smul_eq_mul, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (by simp) l.le) (Nat.le_ceil _)) (sub_nonneg.2 (rk_mono le))) le_rfl

theorem isGain : IsGain s fun X => gain D w s m (ind X) := by simpa only [sumRampPairing_self, gain] using isGain_sum D h h.marks (.const 0)

theorem steps_iff {Y : L.SubspaceFlag} : (∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)) ↔
    Y = (isGain D h).flag := by
  refine Iff.trans ?_ ⟨(isGain D h).eq_flag, fun e => e ▸ (isGain D h).isSteps⟩
  refine forall_congr' fun t => and_congr_right fun b => forall₂_congr fun X x => Iff.trans ?_ (mul_le_mul_iff_right₀ h.pos)
  simp only [markedDeg_eq D h x, markedDeg_eq D h b, mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_assoc]

theorem average_eq : average D w s m = (isGain D h).flag := by
  unfold Motives.average; simp only [steps_iff D h]; exact Classical.epsilon_singleton _

theorem isSteps : IsSteps s (fun X => gain D w s m (ind X)) (average D w s m) := average_eq D h ▸ (isGain D h).isSteps

theorem average_eq_of {Y : L.SubspaceFlag} (k : IsSteps s (fun X => gain D w s m (ind X)) Y) : average D w s m = Y :=
  (average_eq D h).trans ((isGain D h).eq_flag k).symm

theorem mean_eq : (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w := by rw [average_eq D h, IsGain.mean_flag]; simp [gain]

theorem integrates_gain (z : L.SubspaceFlag) :
    Integrates (fun t => gain D w s m (ind (z t)) - if t ≤ 0 then (average D w s m).mean else 0) (gain D w s m z) := by
  have k := h.marks
  have b : Measurable fun x : PrimePlace L × ℝ => response x.1.2 (markOrder D w s x.1) (m x.1) (ind (z x.2)) - if x.2 ≤ 0 then (m x.1).mean else 0 :=
    ((k.1.comp measurable_fst).response ((sqMeasurable_step z).comp measurable_snd) (by fun_prop) (by fun_prop)).sub
      (.ite (measurable_snd measurableSet_Iic) (by fun_prop) measurable_const)
  have j (ω : PrimePlace L) := integrates_rampPairing ω.2 (markOrder D w s ω) (m ω) z
  have i := (integrable_prod_iff (μ := loads D w) (ν := volume) b.aestronglyMeasurable).2 ⟨.of_forall fun ω => (j ω).integrable,
    (BddReal.integrable (f := fun ω => pair z z + (‖m ω‖ ^ 2 + ‖m ω‖ ^ 2)) (by fun_prop)).mono' b.aestronglyMeasurable.norm.integral_prod_right' <|
      .of_forall fun ω => Integrates.abs_le_of_le ⟨(j ω).integrable.norm, rfl⟩
        ((integrates_pair z z).add ((integrates_spread (m ω)).add (integrates_spread (m ω)))) fun t => by
          have k {X Z} (l : X ≤ Z) := abs_sumRampPairing_sub ω.2 (markOrder D w s ω) 0 (m ω) (m ω) l |t|
          simp only [sumRampPairing_self] at k
          rw [meanOn_apply_eq_mul_rk_add_excess]; split_ifs with h
          · refine le_trans (by simp [abs_sub_comm]) ((k (le_top (a := z t))).trans (add_le_add ?_ le_rfl))
            have := excess_swap z 0 t
            simp [abs_of_nonpos h] at this ⊢; linarith [excess_nonneg 0 z (-t)]
          · exact le_trans (by simp [← sumRampPairing_self _ _ _ ⊥, sumRampPairing_bot]) ((k (bot_le (a := z t))).trans (by simp [abs_of_pos (not_le.1 h)]))⟩
  refine Integrates.congr ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (integral_prod _ i)⟩ (fun t => ?_) (integral_congr_ae (.of_forall fun ω => (j ω).eq))
  dsimp only; split_ifs
  · rw [integral_sub (integrable_gain D h _) k.mean.integrable, mean_eq D h, gain]
  · simp [gain]

theorem gain_le (f : z.height ≠ ∞) : gain D w s m z ≤ pair (average D w s m) z + z.height.toReal / s := by
  have i := (integrates_pair (average D w s m) z).add ((integrates_ht f).mul s⁻¹)
  rw [div_eq_inv_mul, ← i.eq, ← (integrates_gain D h z).eq]
  refine integral_mono_ae (integrates_gain D h z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => ?_)
  have := (isGain D h).le_meanOn b
  rw [← average_eq D h, div_eq_inv_mul] at this; dsimp only; linarith

theorem gain_average : (average D w s m).height ≠ ∞ ∧
    gain D w s m (average D w s m) = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s := by
  have b (t) := (isSteps D h t).1
  have i := (((integrates_gain D h (average D w s m)).sub (integrates_pair (average D w s m) (average D w s m))).mul s).congr (g := fun t => ht (average D w s m t))
    (fun t => by rw [average_eq D h, (isGain D h).meanOn_step t]; simp [mul_div_cancel₀ _ h.pos.ne']) rfl
  have f : (average D w s m).height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (b _)] using i.integrable.lintegral_lt_top.ne
  exact ⟨f, by simp [(integrates_ht f).unique i fun _ => rfl, h.pos.ne']⟩

end GaussianFoundations.SlidingFunctions.Averages
