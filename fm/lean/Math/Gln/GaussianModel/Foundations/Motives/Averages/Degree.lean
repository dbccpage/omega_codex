import Gln.GaussianModel.Foundations.Motives.Averages.Marks
import Gln.GaussianModel.Foundations.Motives.Averages.Steps
import Gln.GaussianModel.Foundations.Motives.Ramps.Sum
import Gln.GaussianModel.Foundations.Motives.Ramps.Sheaf
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville

noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {w : Nat.Primes →₀ ℝ} {s Δ : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {X : L.Sub Unit} {v : L.Place}

theorem rampLength_eq (o : LiesOver D p v) (d : 0 < Δ) (x : Bdl X) (y : L.SubspaceFlag) : rampLength D p v Δ X y = Δ * response v (Δ * D.ord p v) y (ind X) := by
  have c : LipschitzWith 1 fun y => response v (Δ * D.ord p v) y (ind X) := .mk_one fun y z =>
    le_of_limits ((tendsto_meanOn_ramp_response_ind ..).dist (tendsto_meanOn_ramp_response_ind ..)) tendsto_const_nhds fun _ _ => (abs_meanOn_sub_le_dist ..).trans (dist_ramp_ramp_le ..)
  obtain ⟨z, k, t⟩ := exists_simple_off countable_empty (in_univ y)
  refine extendFrom_eq (mem_closure_of_tendsto t.tendsto (.of_forall fun n => (k n).1))
    ((c.continuous.const_mul Δ).continuousWithinAt.congr' (eventually_nhdsWithin_of_forall fun y (h : y.Simple) => ?_))
  obtain ⟨S, i⟩ := h.scores
  refine (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ((eventually_ge_atTop (insert 1 S)).mono fun T l => ?_))).symm
  have b (τ) (m : τ ∈ T) := Finset.single_le_sum (fun τ _ => abs_nonneg τ) m
  have f : Fits T (∑ τ ∈ T, |τ|) y := ⟨lt_of_lt_of_le (by simp) (b 1 (l (by simp))), fun τ m => abs_le.1 (b τ m), i.mono fun _ m => l (Finset.mem_insert_of_mem m), h.bdl⟩
  have n := o.smul d.le
  have := o.pos
  dsimp only
  rw [locLen_deep (n.smul (add_pos f.pos f.pos).le) (f.ideal_le n.effective le_rfl) x, f.lenTo_eq n x]; field_simp; ring

variable (D w s m) in
def gain (z : L.SubspaceFlag) : ℝ := ∫ ω, response ω.2 (markOrder D w s ω) (m ω) z ∂loads D w

variable (h : Avg D w s m)
include h

theorem integrable_gain (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  h.marks.integrable_rampPairing (.const z) (by fun_prop)

theorem markedDeg_eq (x : Bdl X) : markedDeg D w s m X = s * gain D w s m (ind X) - ht X := by
  rw [markedDeg, gain, integral_loads h.nonneg le_rfl (integrable_gain h _), Finset.mul_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun p n => ?_)
  rw [← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae ((ae_liesOver D p).mono fun v o => rampLength_eq o (mul_pos h.pos ((h.nonneg p).lt_of_ne' (by simpa using n))) x _)

theorem integrable_sumRampPairing (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) (X) :
    Integrable (fun ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X) (loads D w) :=
  ((i.abs.mul_const (rk X)).add ((h.marks.integrable (spread · 0)).add (k.integrable (spread · 0)))).mono'
    ((h.marks.prod k).measurable (fun b ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) b.1 b.2 X) fun _ =>
      measurable_sumRampPairing _ _ _ measurable_snd (by fun_prop) j).aestronglyMeasurable
    (.of_forall fun ω => by simpa [sumRampPairing_bot] using abs_sumRampPairing_sub ω.2 _ (c ω) (m ω) (m' ω) (bot_le (a := X)) 0)

theorem isGain_sum (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) :
    IsGain s fun X => ∫ ω, sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X ∂loads D w := by
  have I := integrable_sumRampPairing h k i j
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
    have J (f : L.SubspaceFlag → ℝ) : Integrable (fun ω => f (m ω) + f (m' ω)) (loads D w) := (h.marks.integrable f).add (k.integrable f)
    refine ⟨⌈∫ ω, |c ω| ∂loads D w⌉₊, fun n => ∫ ω, spread (m ω) (ε * n) + spread (m' ω) (ε * n) ∂loads D w, ?_, fun n X Z le => ?_⟩
    · have t (S) (y : L.SubspaceFlag) := (summable_spread y p).sum_le_tsum S fun _ _ => spread_nonneg ..
      exact summable_of_sum_le (fun _ => integral_nonneg fun _ => add_nonneg (spread_nonneg ..) (spread_nonneg ..)) fun S =>
        (integral_finsetSum S fun (n : ℕ) _ => J (spread · (ε * n))).ge.trans (integral_mono (integrable_finsetSum S fun (n : ℕ) _ => J (spread · (ε * n)))
          (J fun y => ∑' n : ℕ, spread y (ε * n)) fun _ => Finset.sum_add_distrib.trans_le (add_le_add (t ..) (t ..)))
    · have u : Integrable (fun ω => (ε * n + |c ω|) * (rk Z - rk X)) (loads D w) := ((integrable_const _).add i.abs).mul_const _
      rw [← integral_sub (I Z) (I X), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (u.add (J (spread · (ε * n)))) (.of_forall fun _ => by exact abs_sumRampPairing_sub _ _ _ _ _ le _)).trans ?_
      rw [integral_add' u (J (spread · (ε * n))), integral_mul_const, integral_add (integrable_const _) i.abs, integral_const, smul_eq_mul, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (by simp) l.le) (Nat.le_ceil _)) (sub_nonneg.2 (rk_mono le))) le_rfl

theorem isGain : IsGain s fun X => gain D w s m (ind X) := by
  simpa only [sumRampPairing_self, gain] using isGain_sum h h.marks (integrable_const 0) measurable_const

theorem steps_iff {Y : L.SubspaceFlag} : (∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)) ↔
    Y = (isGain h).flag := by
  refine Iff.trans ?_ ⟨(isGain h).eq_flag, fun e => e ▸ (isGain h).isSteps⟩
  refine forall_congr' fun t => and_congr_right fun b => forall₂_congr fun X x => Iff.trans ?_ (mul_le_mul_iff_right₀ h.pos)
  simp only [markedDeg_eq h x, markedDeg_eq h b, mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_assoc]

theorem average_eq : average D w s m = (isGain h).flag := by
  unfold average; simp only [steps_iff h]; exact Classical.epsilon_singleton _

theorem isSteps_average : IsSteps s (fun X => gain D w s m (ind X)) (average D w s m) := average_eq h ▸ (isGain h).isSteps
theorem average_eq_of {Y : L.SubspaceFlag} (k : IsSteps s (fun X => gain D w s m (ind X)) Y) : average D w s m = Y := (average_eq h).trans ((isGain h).eq_flag k).symm

theorem integrates_gain (z : L.SubspaceFlag) :
    Integrates (fun t => gain D w s m (ind (z t)) - if t ≤ 0 then (average D w s m).mean else 0) (gain D w s m z) := by
  let f (ω : PrimePlace L) t := response ω.2 (markOrder D w s ω) (m ω) (ind (z t))
  have a : Measurable fun x : PrimePlace L × ℝ => f x.1 x.2 := by
    refine measurable_limit (f := fun N x => f x.1 (⌊N * x.2⌋ / N)) (fun x => ?_) fun N _ =>
      (measurable_from_prod_countable_left (f := fun x : PrimePlace L × ℤ => f x.1 (x.2 / N)) fun n =>
        h.marks.measurable (fun y ω => response ω.2 (markOrder D w s ω) y (ind (z (n / N)))) (by fun_prop)).comp
          (measurable_fst.prodMk (measurable_snd.const_mul N).floor)
    have l : ∀ᶠ N : ℝ in atTop, ⌊N * x.2⌋ / N ∈ Icc (x.2 - 1 / N) x.2 := (eventually_gt_atTop 0).mono fun N p =>
      ⟨by field_simp; linarith [Int.lt_floor_add_one (x.2 * N)], (div_le_iff₀' p).2 (Int.floor_le _)⟩
    have t := (z.tendsto_left x.2).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_id.const_div_atTop 1).const_sub x.2) tendsto_const_nhds (l.mono fun _ => And.left) (l.mono fun _ => And.right), l.mono fun _ => And.right⟩)
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun _ => abs_rampPairing_sub_right ..)
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).sqrt.const_mul ‖m x.1‖))
  have b : Measurable fun x : PrimePlace L × ℝ => f x.1 x.2 - if x.2 ≤ 0 then (m x.1).mean else 0 :=
    a.sub (.ite (measurable_snd measurableSet_Iic) ((h.marks.measurable (fun y _ => y.mean) (by fun_prop)).comp measurable_fst) measurable_const)
  have j (ω : PrimePlace L) := integrates_rampPairing ω.2 (markOrder D w s ω) (m ω) z
  have i := (integrable_prod_iff (μ := loads D w) (ν := volume) b.aestronglyMeasurable).2 ⟨.of_forall fun ω => (j ω).integrable,
    (((integrable_gain h z).sub (h.marks.integrable (pair · z))).add (h.marks.integrable fun y => ∫ t, |y.meanOn (z t) - if t ≤ 0 then y.mean else 0|)).mono'
      b.aestronglyMeasurable.norm.integral_prod_right' <| .of_forall fun ω => Integrates.abs_le_of_le ⟨(j ω).integrable.norm, rfl⟩
        (((j ω).sub (integrates_pair (m ω) z)).add ⟨(integrates_pair (m ω) z).integrable.abs, rfl⟩) fun t => by
          have := pair_le_rampPairing ω.2 (markOrder D w s ω) (m ω) (ind (z t))
          simp only [pair_ind, Real.norm_eq_abs, abs_abs] at this ⊢
          exact (abs_sub_le _ ((m ω).meanOn (z t)) _).trans (by rw [abs_of_nonneg (sub_nonneg.2 this)]; simp)⟩
  refine Integrates.congr ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (integral_prod _ i)⟩ (fun t => ?_) (integral_congr_ae (.of_forall fun ω => (j ω).eq))
  dsimp only; split_ifs
  · rw [integral_sub (integrable_gain h _) (h.marks.integrable _), average_eq h, IsGain.mean_flag]; simp [gain]
  · simp [gain, f]

end GaussianFoundations.Motives.Averages
