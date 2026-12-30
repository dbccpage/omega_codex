import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

variable {L M N : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N]

theorem tendsto_truncate_flag (y : GaussianFoundations.Flag L) : Tendsto (fun t : ℝ => clip y (-t) t) atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨z, hz, d⟩ := Metric.mem_closure_iff.1 (FlagTightness.tight y) (ε / 2) (by positivity)
  filter_upwards [Capped.eventually hz] with t h
  have := dist_truncation_le y z (-t) t
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h] at this
  linarith [dist_triangle_right (clip y (-t) t) y z]

theorem add_mem_Icc_const₂ {y z : GaussianFoundations.Flag L} {a b a' b' : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a') (GaussianFoundations.Flag.const b')) :
    (y + z) ∈ Set.Icc (GaussianFoundations.Flag.const (a + a')) (GaussianFoundations.Flag.const (b + b')) := by
  exact ⟨by simpa [GaussianFoundations.Flag.add_const, GaussianFoundations.Flag.shift_const] using add_le_add h.1 k.1, by simpa [GaussianFoundations.Flag.add_const, GaussianFoundations.Flag.shift_const] using add_le_add h.2 k.2⟩

theorem inCap_push {f : GaussianFoundations.Flag.Map L M} (hf : GaussianFoundations.Flag.Map.IsSpec f) {y : GaussianFoundations.Flag L} {a b : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : GaussianFoundations.Flag.map y f ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) :=
  inCap_map f h

theorem dist_sq_le_d1 {y z : GaussianFoundations.Flag L} {s : ℝ} (h : y ≤ GaussianFoundations.Flag.shift z s) (k : z ≤ GaussianFoundations.Flag.shift y s) : dist y z ^ 2 ≤ s * dist₁ y z := by
  rw [← displ_second (FlagTightness.tight y) (FlagTightness.tight z), ← differenceLaw_abs, ← integral_const_mul]
  refine integral_mono_ae (differenceLaw_sq y z) ((differenceLaw_int y z).abs.const_mul s) ?_
  have := differenceLaw_le h
  rw [← differenceLaw_rev y z] at this
  filter_upwards [differenceLaw_le k, ae_of_ae_map measurable_neg.aemeasurable this] with t a b
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le'.2 ⟨a, b⟩) (abs_nonneg t)

theorem dist_le_of_shift {y z : GaussianFoundations.Flag L} {s : ℝ} (hs : 0 ≤ s) (h : y ≤ GaussianFoundations.Flag.shift z s) (k : z ≤ GaussianFoundations.Flag.shift y s) :
    dist y z ≤ √(GaussianFoundations.rk (⊤ : L)) * s := by
  have := (dist_sq_le_d1 h k).trans (mul_le_mul_of_nonneg_left (d1_le y z) hs)
  have p : 0 ≤ √(GaussianFoundations.rk (⊤ : L)) * s := by positivity
  nlinarith

theorem integrable_calls (y z : GaussianFoundations.Flag L) : IntegrableOn (fun s => GaussianFoundations.Flag.excess z y s + GaussianFoundations.Flag.excess y z s) (Ioi 0) :=
  (integrableOn_call y z 0).add (integrableOn_call z y 0)

theorem dist_sq_eq_calls (y z : GaussianFoundations.Flag L) : dist y z ^ 2 = 2 * ∫ s in Ioi 0, GaussianFoundations.Flag.excess z y s + GaussianFoundations.Flag.excess y z s := FiniteCoverTheory.Flags.dist_sq_eq_calls y z

section
variable {f : GaussianFoundations.Flag.Map L M} {g : GaussianFoundations.Flag.Map L N} (hf : GaussianFoundations.Flag.Map.IsSpec f)
include hf

theorem flag_map_apply₂ (y : GaussianFoundations.Flag L) (t : ℝ) : (GaussianFoundations.Flag.map y f) t = f (y t) := GaussianFoundations.Flag.map_apply y _ t

theorem gap_sub (X Y : L) : GaussianFoundations.exc (f X) (f Y) = GaussianFoundations.rk X - GaussianFoundations.rk (f X ⊓ f Y) := by rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, hf.rk_eq]

theorem excess_map_map₂ (y z : GaussianFoundations.Flag L) (s : ℝ) :
    GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z f) (GaussianFoundations.Flag.map y f) s = ∫ t, GaussianFoundations.exc (f (z t)) (f (y (t - s))) := by
  rw [FiniteCoverTheory.Flags.excess_eq_shift, ← integral_gap_cut]
  simp only [GaussianFoundations.Flag.shift_apply, flag_map_apply₂ hf]

theorem integrable_gap (y z : GaussianFoundations.Flag L) (s : ℝ) : Integrable fun t => GaussianFoundations.exc (f (z t)) (f (y (t - s))) := by
  have i (a b : GaussianFoundations.Flag M) : Integrable fun t => GaussianFoundations.exc (a t) (b t) := integrable_gap_cut a b
  have := i (GaussianFoundations.Flag.map z f) (GaussianFoundations.Flag.shift (GaussianFoundations.Flag.map y f) s)
  simp only [GaussianFoundations.Flag.shift_apply, flag_map_apply₂ hf] at this
  exact this

theorem pair_map_map₂ (y z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) = (‖y‖ ^ 2 + ‖z‖ ^ 2 - dist (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) ^ 2) / 2 := by
  rw [pair_eq, hf.scales.norm_sq, hf.scales.norm_sq, one_mul, one_mul]

variable (hg : GaussianFoundations.Flag.Map.IsSpec g) {y z : GaussianFoundations.Flag L}
  (le : ∀ s t, GaussianFoundations.rk (f (y s) ⊓ f (z t)) ≤ GaussianFoundations.rk (g (y s) ⊓ g (z t)))
include hg le

theorem call_le_call (s : ℝ) : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z g) (GaussianFoundations.Flag.map y g) s ≤ GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z f) (GaussianFoundations.Flag.map y f) s := by
  rw [excess_map_map₂ hf, excess_map_map₂ hg]
  refine integral_mono (integrable_gap hg y z s) (integrable_gap hf y z s) fun t => ?_
  simp only [gap_sub hf, gap_sub hg]
  exact sub_le_sub_left (by simpa only [inf_comm] using le (t - s) t) _

theorem call_le_call' (s : ℝ) : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g) s ≤ GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) s :=
  call_le_call hf hg (fun s t => by simpa only [inf_comm] using le t s) s

theorem d1_le_d1 : dist₁ (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g) ≤ dist₁ (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) := by
  simpa [FiniteCoverTheory.Flags.d1_eq] using add_le_add (call_le_call' hf hg le 0) (call_le_call hf hg le 0)

theorem dist_le_dist : dist (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g) ≤ dist (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_calls, dist_sq_eq_calls]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_calls _ _) (integrable_calls _ _) fun s =>
    add_le_add (call_le_call hf hg le s) (call_le_call' hf hg le s)) two_pos.le

theorem pair_le_pair : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g) := by
  rw [pair_map_map₂ hf, pair_map_map₂ hg]
  linarith [pow_le_pow_left₀ dist_nonneg (dist_le_dist hf hg le) 2]

end

theorem measurable_comp {α β T : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace T] {u : α → T → ℝ}
    (m : ∀ t, Measurable (u · t)) (c : ∀ a, Continuous (u a)) {g : β → T} (hg : StronglyMeasurable g) :
    Measurable fun x : α × β => u x.1 (g x.2) :=
  measurable_of_tendsto_metrizable (f := fun n (x : α × β) => u x.1 (hg.approx n x.2))
    (fun n => ((hg.approx n).comp Prod.snd measurable_snd).measurable_bind (fun t (x : α × β) => u x.1 t)
      fun t => (m t).comp measurable_fst)
    (tendsto_pi_nhds.2 fun x => ((c x.1).tendsto _).comp (hg.tendsto_approx x.2))

section
variable {α : Type*} {K : α → Type} [∀ a, CompleteLattice (K a)] [∀ a, GaussianFoundations.RankLattice (K a)] [∀ a, CompleteSpace (K a)] {f : ∀ a, GaussianFoundations.Flag.Map L (K a)} (hf : ∀ a, GaussianFoundations.Flag.Map.IsSpec (f a))
include hf

theorem tendsto_dist {l : Filter α} [l.IsCountablyGenerated] {g : GaussianFoundations.Flag.Map L N} (hg : GaussianFoundations.Flag.Map.IsSpec g)
    (h : ∀ X Y, Tendsto (fun a => GaussianFoundations.rk (f a X ⊓ f a Y)) l (𝓝 (GaussianFoundations.rk (g X ⊓ g Y)))) (y z : GaussianFoundations.Flag L) :
    Tendsto (fun a => dist (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a))) l (𝓝 (dist (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g))) := by
  have c (y z : GaussianFoundations.Flag L) (s) : Tendsto (fun a => GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z (f a)) (GaussianFoundations.Flag.map y (f a)) s) l (𝓝 (GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z g) (GaussianFoundations.Flag.map y g) s)) := by
    simp only [excess_map_map₂ (hf _), excess_map_map₂ hg]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun a => (integrable_gap (hf a) y z s).1)
      (.of_forall fun a => .of_forall fun t => ?_) (integrable_gap GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec y z s) (.of_forall fun t => ?_)
    · rw [Real.norm_of_nonneg (GaussianFoundations.exc_nonneg _ _)]
      exact (hf a).exc_map_map_le (z t) (y (t - s))
    · simp only [gap_sub (hf _), gap_sub hg]
      exact (h _ _).const_sub _
  suffices Tendsto (fun a => dist (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) ^ 2) l (𝓝 (dist (GaussianFoundations.Flag.map y g) (GaussianFoundations.Flag.map z g) ^ 2)) by
    simpa using this.sqrt
  simp only [dist_sq_eq_calls]
  refine (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun a => (integrable_calls _ _).1)
    (.of_forall fun a => .of_forall fun s => ?_) (integrable_calls y z) (.of_forall fun s => (c y z s).add (c z y s))).const_mul 2
  rw [Real.norm_of_nonneg (add_nonneg (GaussianFoundations.Flag.excess_nonneg _ _ _) (GaussianFoundations.Flag.excess_nonneg _ _ _))]
  exact add_le_add ((hf a).excess_le z y s) ((hf a).excess_le y z s)

variable [MeasurableSpace α] (m : ∀ X Y, Measurable fun a => GaussianFoundations.rk (f a X ⊓ f a Y))
include m

theorem measurable_cuts (y z : GaussianFoundations.Flag L) : Measurable fun x : α × ℝ × ℝ => GaussianFoundations.rk (f x.1 (y x.2.1) ⊓ f x.1 (z x.2.2)) :=
  measurable_comp (u := fun a (X : L × L) => GaussianFoundations.rk (f a X.1 ⊓ f a X.2)) (fun _ => m _ _)
    (fun a => (((f a).continuous.comp continuous_fst).inf ((f a).continuous.comp continuous_snd)).len)
    (g := fun x : ℝ × ℝ => (y x.1, z x.2))
    (((measurable_cut y).comp_measurable measurable_fst).prodMk ((measurable_cut z).comp_measurable measurable_snd))

theorem measurable_call (y z : GaussianFoundations.Flag L) (s : ℝ) : Measurable fun a => GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z (f a)) (GaussianFoundations.Flag.map y (f a)) s := by
  simp only [excess_map_map₂ (hf _), gap_sub (hf _)]
  refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable
  exact ((GaussianFoundations.continuous_rk.comp_stronglyMeasurable (measurable_cut z)).measurable.comp measurable_snd).sub
    ((measurable_cuts hf m z y).comp (f := fun x : α × ℝ => (x.1, x.2, x.2 - s)) (by fun_prop))

theorem measurable_d1 (y z : GaussianFoundations.Flag L) : Measurable fun a => dist₁ (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) := by
  simpa [FiniteCoverTheory.Flags.d1_eq] using (measurable_call hf m z y 0).fun_add (measurable_call hf m y z 0)

theorem measurable_dist (y z : GaussianFoundations.Flag L) : Measurable fun a => dist (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) := by
  suffices Measurable fun a => dist (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) ^ 2 by simpa using this.sqrt
  simp only [dist_sq_eq_calls]
  refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable.const_mul 2
  have := measurable_comp (u := fun a s => GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map z (f a)) (GaussianFoundations.Flag.map y (f a)) s + GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) s)
    (fun s => (measurable_call hf m y z s).add (measurable_call hf m z y s)) (fun a => by fun_prop)
    (g := fun s : ℝ => s) stronglyMeasurable_id
  exact this

theorem measurable_pair (y z : GaussianFoundations.Flag L) : Measurable fun a => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y (f a)) (GaussianFoundations.Flag.map z (f a)) := by
  simp only [pair_map_map₂ (hf _)]
  exact (((measurable_dist hf m y z).pow_const 2).const_sub _).div_const 2

end

theorem pair_eq_integral {y : GaussianFoundations.Flag L} {b : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const b)) (z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.pair y z = ∫ t in Ioc 0 b, GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y t)) z := by
  rw [← spread_pair, spread, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  rw [layer_eq (by simp), GaussianFoundations.Flag.zero_apply]
  rcases le_or_gt t 0 with l | l
  · simp [l, FiniteCoverTheory.Flags.InCap.cut_top h l]
  rcases le_or_gt t b with r | r
  · simp [l.not_ge, l, r]
  · simp [l.not_ge, r.not_ge, FiniteCoverTheory.Flags.InCap.cut_bot h r]

theorem integrable_cuts (y z : GaussianFoundations.Flag L) (b b' : ℝ) :
    Integrable (fun x : ℝ × ℝ => GaussianFoundations.rk (y x.1 ⊓ z x.2)) ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b'))) :=
  .of_bound (GaussianFoundations.continuous_rk.comp_stronglyMeasurable (((measurable_cut y).comp_measurable measurable_fst).inf
    ((measurable_cut z).comp_measurable measurable_snd))).aestronglyMeasurable (GaussianFoundations.rk (⊤ : L))
    (.of_forall fun _ => by rw [Real.norm_of_nonneg (GaussianFoundations.rk_nonneg _)]; exact GaussianFoundations.Flag.rk_le_top _)

theorem hoeffding {y z : GaussianFoundations.Flag L} {b b' : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const b')) :
    GaussianFoundations.Flag.pair y z = ∫ x, GaussianFoundations.rk (y x.1 ⊓ z x.2) ∂(volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b')) := by
  rw [integral_prod _ (integrable_cuts y z b b'), pair_eq_integral h]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [GaussianFoundations.Flag.pair_comm _ z, pair_eq_integral k, pair_ind, inf_comm]

end Average
end ShtukaTheory
