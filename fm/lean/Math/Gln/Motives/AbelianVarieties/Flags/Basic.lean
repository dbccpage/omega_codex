import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

section A
variable (x y z w : GaussianFoundations.Flag L)

theorem size_sq_coneAdd : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 + 2 * GaussianFoundations.Flag.pair y z := by
  rw [GaussianFoundations.Flag.norm_add_sq]
  ring
theorem dist_sq_eq : dist y z ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 - 2 * GaussianFoundations.Flag.pair y z := by
  rw [FiniteCoverTheory.Flags.dist_sq_eq]
  ring
theorem gap_dil (h : 0 ≤ t) (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.excess ((t : ℝ) • y) ((t : ℝ) • z) 0 = t * GaussianFoundations.Flag.excess y z 0 := FiniteCoverTheory.Flags.gap_dil y z h
theorem cut_left (t : ℝ) : ContinuousWithinAt (⇑y) (Iic t) t :=
  y.tendsto_left t
theorem FlagTightness.tight : y ∈ closure {z : GaussianFoundations.Flag L | Capped z} :=
  mem_closure_of_tendsto (tendsto_truncation y) (.of_forall fun t => capped_clip_flag y (-t) t)
theorem mem_closure_capped : y ∈ closure {z : GaussianFoundations.Flag L | Capped z} := FlagTightness.tight y
theorem displ_second {y z : GaussianFoundations.Flag L} (_ : y ∈ closure {z : GaussianFoundations.Flag L | Capped z}) (_ : z ∈ closure {z : GaussianFoundations.Flag L | Capped z}) :
    ∫ t, t ^ 2 ∂differenceLaw y z = dist y z ^ 2 := FiniteCoverTheory.Flags.displ_second y z

attribute [simp] GaussianFoundations.Flag.mean_const ind_bot
theorem len_top : GaussianFoundations.rk (⊤ : L) = GaussianFoundations.rk (⊤ : L) := rfl
instance instInfConvergenceClass_motives : InfConvergenceClass L := ⟨fun a s h => Metric.tendsto_nhds.2 fun ε hε => by
  have e : GaussianFoundations.Flag.glb ((↑) : s → L) = a :=
    le_antisymm (h.2 fun x m => GaussianFoundations.Flag.glb_le ((↑) : s → L) ⟨x, m⟩) (GaussianFoundations.Flag.le_glb fun x => h.1 x.2)
  obtain ⟨T, hT⟩ := (Metric.tendsto_nhds.1 (e ▸ GaussianFoundations.Flag.tendsto_finset_inf_glb ((↑) : s → L)) ε hε).exists
  filter_upwards [(eventually_all_finset T).2 fun x _ => eventually_le_atBot x] with x hx
  have l : (x : L) ≤ T.inf (↑) := Finset.le_inf hx
  have r : a ≤ x := h.1 x.2
  rw [dist_comm, GaussianFoundations.dist_of_le (r.trans l)] at hT
  rw [dist_comm, GaussianFoundations.dist_of_le r]
  linarith [GaussianFoundations.rk_mono l]⟩
instance instSupConvergenceClass_motives : SupConvergenceClass L := ⟨fun a s h => Metric.tendsto_nhds.2 fun ε hε => by
  have e : GaussianFoundations.Flag.lub ((↑) : s → L) = a :=
    le_antisymm (GaussianFoundations.Flag.lub_le fun x => h.1 x.2) (h.2 fun x m => GaussianFoundations.Flag.le_lub ((↑) : s → L) ⟨x, m⟩)
  obtain ⟨T, hT⟩ := (Metric.tendsto_nhds.1 (e ▸ GaussianFoundations.Flag.tendsto_lub ((↑) : s → L)) ε hε).exists
  filter_upwards [(eventually_all_finset T).2 fun x _ => eventually_ge_atTop x] with x hx
  have l : T.sup (↑) ≤ (x : L) := Finset.sup_le hx
  have r : x ≤ a := h.1 x.2
  rw [GaussianFoundations.dist_of_le (l.trans r)] at hT
  rw [GaussianFoundations.dist_of_le r]
  linarith [GaussianFoundations.rk_mono l]⟩
theorem gap_le_len (X Y : L) : GaussianFoundations.exc X Y ≤ GaussianFoundations.rk X :=
  GaussianFoundations.excess_le_rk₂ X Y
theorem d1_of_ge {x y : GaussianFoundations.Flag L} (h : y ≤ x) : dist₁ x y = x.mean - y.mean :=
  (d1_comm x y).trans (GaussianFoundations.Flag.dist_of_le h)
theorem d1_eq_zero {x y : GaussianFoundations.Flag L} : dist₁ x y = 0 ↔ x = y := @dist_eq_zero _ GaussianFoundations.Flag.instMetricSpace x y
theorem dist_inf_le' (X Y Z W : L) : dist (X ⊓ Y) (Z ⊓ W) ≤ dist X Z + dist Y W :=
  GaussianFoundations.dist_inf_inf X Y Z W
theorem gap_sup_sum {ι : Type*} (S : Finset ι) (f : ι → L) (Z : L) : GaussianFoundations.exc (S.sup f) Z ≤ ∑ i ∈ S, GaussianFoundations.exc (f i) Z := by
  induction S using Finset.cons_induction with
  | empty => exact (exc_eq_zero_of_le bot_le).le
  | cons i S n ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    exact (GaussianFoundations.excess_sup_le₂ ..).trans (add_le_add le_rfl ih)
theorem gap_iSup_le {ι : Type*} [Countable ι] (X : ι → L) (Z : L) {g : ι → ℝ} (h : HasSum g a) (le : ∀ i, GaussianFoundations.exc (X i) Z ≤ g i) :
    GaussianFoundations.exc (⨆ i, X i) Z ≤ a := by
  have e : GaussianFoundations.Flag.lub X = ⨆ i, X i := le_antisymm (GaussianFoundations.Flag.lub_le (le_iSup X)) (iSup_le (GaussianFoundations.Flag.le_lub X))
  have l := ((GaussianFoundations.continuous_excess₃ continuous_id (continuous_const (y := Z))).tendsto _).comp (e ▸ GaussianFoundations.Flag.tendsto_lub X)
  exact le_of_tendsto_of_tendsto' l h fun S => (gap_sup_sum S X Z).trans (Finset.sum_le_sum fun i _ => le i)

theorem shift_zero : GaussianFoundations.Flag.shift y 0 = y :=
  GaussianFoundations.Flag.ext fun t => (y.shift_apply 0 t).trans (congrArg y (sub_zero t))
theorem shift_shift (a b : ℝ) : GaussianFoundations.Flag.shift (GaussianFoundations.Flag.shift y a) b = GaussianFoundations.Flag.shift y (a + b) :=
  GaussianFoundations.Flag.ext fun t => by rw [GaussianFoundations.Flag.shift_apply, y.shift_apply, y.shift_apply, sub_sub, add_comm]
theorem flag_add_self_eq_two_smul : (y + y) = ((2 : ℝ) • y) :=
  y.add_self
theorem add_eq_two_smul_mid : (y + z) = ((2 : ℝ) • GaussianFoundations.Flag.mid y z) :=
  (y.two_smul_mid z).symm
theorem continuous_flag_add : Continuous (Function.uncurry ((@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) : GaussianFoundations.Flag L → GaussianFoundations.Flag L → GaussianFoundations.Flag L)) := continuous_fst.cadd continuous_snd
theorem pair_dil (h : 0 ≤ t) (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.pair ((t : ℝ) • y) ((t : ℝ) • z) = t ^ 2 * GaussianFoundations.Flag.pair y z := by
  rw [GaussianFoundations.Flag.pair_smul_left _ _ h, GaussianFoundations.Flag.pair_smul_right _ _ h]
  ring
theorem abs_pair_sub_right : |GaussianFoundations.Flag.pair x y - GaussianFoundations.Flag.pair x z| ≤ ‖x‖ * dist y z := by
  rw [x.pair_comm y, x.pair_comm z, mul_comm]
  exact abs_pair_sub_left y z x
theorem four_point (y y' z z' : GaussianFoundations.Flag L) : GaussianFoundations.Flag.pair y z + GaussianFoundations.Flag.pair y' z' - GaussianFoundations.Flag.pair y z' - GaussianFoundations.Flag.pair y' z ≤ dist y y' * dist z z' :=
  quadrilateral y y' z z'
theorem pair_supermodular₂ (y z x : GaussianFoundations.Flag L) : GaussianFoundations.Flag.pair y x + GaussianFoundations.Flag.pair z x ≤ GaussianFoundations.Flag.pair (y ⊓ z) x + GaussianFoundations.Flag.pair (y ⊔ z) x := by
  simpa only [x.pair_comm] using pair_supermodular x y z
theorem dist_le_size_add : dist y z ≤ ‖y‖ + ‖z‖ :=
  y.d2_le_norm_add z
theorem dist_to_dil (h : 0 ≤ t) (y : GaussianFoundations.Flag L) : dist ((t : ℝ) • y) y = |t - 1| * ‖y‖ := by
  rw [← dist_dil_self h zero_le_one, GaussianFoundations.Flag.one_smul]
theorem dist_anchor (a b : ℝ) : dist (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) (GaussianFoundations.Flag.const b) = √(GaussianFoundations.rk (⊤ : L)) * |a - b| := by
  rw [const_eq_shift, const_eq_shift, dist_shift_self]
theorem size_anchor (a : ℝ) : ‖(GaussianFoundations.Flag.const a : GaussianFoundations.Flag L)‖ = √(GaussianFoundations.rk (⊤ : L)) * |a| := by
  rw [← dist_origin, const_eq_shift, dist_to_shift]
theorem dist_sq_shift (t : ℝ) : dist (GaussianFoundations.Flag.shift y t) z ^ 2 = dist y z ^ 2 + 2 * t * (GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z) + GaussianFoundations.rk (⊤ : L) * t ^ 2 := by
  rw [FiniteCoverTheory.Flags.dist_sq_eq, FiniteCoverTheory.Flags.dist_sq_eq, GaussianFoundations.Flag.norm_shift_sq, GaussianFoundations.Flag.pair_shift_left]
  ring
theorem abs_len_sub : |GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z| ≤ √(GaussianFoundations.rk (⊤ : L)) * dist y z :=
  (y.abs_mean_sub_le z).trans (d1_le y z)
theorem lipschitzWith_mean : LipschitzWith (√(GaussianFoundations.rk (⊤ : L))).toNNReal (GaussianFoundations.Flag.mean : GaussianFoundations.Flag L → ℝ) :=
  .of_dist_le' abs_len_sub
theorem d1_dil (h : 0 ≤ t) (y z : GaussianFoundations.Flag L) : dist₁ ((t : ℝ) • y) ((t : ℝ) • z) = t * dist₁ y z :=
  GaussianFoundations.Flag.dist_smul y z h
theorem d1_shift (t : ℝ) : dist₁ (GaussianFoundations.Flag.shift y t) (GaussianFoundations.Flag.shift z t) = dist₁ y z :=
  GaussianFoundations.Flag.dist_shift y z t
theorem distOne_clip_le (a b : ℝ) : dist₁ (clip y a b) (clip z a b) ≤ dist₁ y z := by
  rw [d1_eq, d1_eq]
  exact add_le_add (excess_clip_clip_le ..) (excess_clip_clip_le ..)
theorem gap_shift_left (t : ℝ) : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift y t) z 0 = GaussianFoundations.Flag.excess y (GaussianFoundations.Flag.shift z (-t)) 0 := by
  rw [call_shift_right, call_shift_left, sub_eq_add_neg]
theorem dist_inf_le : dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w := by
  refine (dist_triangle _ (z ⊓ y) _).trans (add_le_add (dist_inf_right_le ..) ?_)
  rw [inf_comm z, inf_comm z]
  exact dist_inf_right_le ..
theorem dist_inf_left_le : dist (x ⊓ y) (x ⊓ z) ≤ dist y z := by
  rw [inf_comm x, inf_comm x]
  exact dist_inf_right_le ..
theorem dist_sup_left_le : dist (x ⊔ y) (x ⊔ z) ≤ dist y z := by
  rw [sup_comm x, sup_comm x]
  exact dist_sup_right_le ..
theorem dist_mono_left {x y z : GaussianFoundations.Flag L} (h : x ≤ y) (k : y ≤ z) : dist x y ≤ dist x z := by
  have l := dist_inf_right_le x z y
  rwa [inf_of_le_left h, inf_of_le_right k] at l
theorem dist_mono_right {x y z : GaussianFoundations.Flag L} (h : x ≤ y) (k : y ≤ z) : dist y z ≤ dist x z := by
  have l := dist_sup_right_le x z y
  rwa [sup_of_le_right h, sup_of_le_left k] at l
theorem integrable_dist_cut : Integrable fun t => dist (y t) (z t) :=
  (y.integrates_dist z).integrable
theorem dist_sq_cap {y z : GaussianFoundations.Flag L} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : dist y z ^ 2 ≤ (b - a) * dist₁ y z :=
  GaussianFoundations.Flag.d2_sq_le_dist (inCap_iff_val.1 h) (inCap_iff_val.1 k)
theorem dist_sq_le_of_le {y z : GaussianFoundations.Flag L} (h : y ≤ z) (k : z ≤ GaussianFoundations.Flag.shift y s) : dist y z ^ 2 ≤ s * (GaussianFoundations.Flag.mean z - GaussianFoundations.Flag.mean y) := by
  rcases le_total 0 s with p | p
  · rw [← GaussianFoundations.Flag.dist_of_le h]
    exact dist_sq_le_d1 (h.trans (z.le_shift p)) k
  · obtain rfl := h.antisymm (k.trans (shift_le y p))
    simp
theorem dist_clip_sq_eq_integral₂ {a b : ℝ} : dist y (clip y a b) ^ 2 = ∫ t, (max (min t b) a - t) ^ 2 ∂y.law := by
  rw [dist_comm, clip_eq_comp_min_comp_max, GaussianFoundations.Flag.comp_comp, dist_eq_d2, GaussianFoundations.Flag.d2_comp_sq]
theorem dist_clip_sq_le_of_gaussian₂ {y : GaussianFoundations.Flag L} {v : ℝ≥0} {B : ℝ} (h : y.law = gaussianReal 0 v) (hB : 0 < B) :
    dist y (clip y (-B) B) ^ 2 ≤ 1e6 * (v : ℝ) ^ 4 / B ^ 6 := by
  rw [dist_clip_sq_eq_integral₂, h]
  rcases eq_or_ne v 0 with rfl | n
  · simp [hB.le]
  have p : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have q : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.2
  set σ := √(v : ℝ)
  have m (c : ℝ) (e : c ^ 2 = σ⁻¹ ^ 2) : ∫ t, Real.exp (c * t) ∂gaussianReal 0 v ≤ 3 := by
    have k : ∫ t, Real.exp (c * t) ∂gaussianReal 0 v = Real.exp (0 * c + v * c ^ 2 / 2) := congrFun mgf_id_gaussianReal c
    rw [k, e, ← q]
    refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    field_simp
    norm_num
  have l (t : ℝ) : (max (min t B) (-B) - t) ^ 2 ≤ 40320 * σ ^ 8 / B ^ 6 * (Real.exp (σ⁻¹ * t) + Real.exp (-σ⁻¹ * t)) := by
    have a : (max (min t B) (-B) - t) ^ 2 * B ^ 6 ≤ |t| ^ 2 * |t| ^ 6 := by
      rcases le_total |t| B with o | o
      · rw [min_eq_left (abs_le.1 o).2, max_eq_left (abs_le.1 o).1, sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
      · refine mul_le_mul (sq_le_sq' ?_ ?_) (by gcongr) (by positivity) (by positivity)
        · have := le_abs_self t
          have := abs_nonneg t
          have : min t B ≤ max (min t B) (-B) := le_max_left ..
          rcases min_choice t B with r | r <;> linarith
        · have := neg_abs_le t
          have := abs_nonneg t
          have : min t B ≤ t := min_le_left ..
          rcases max_choice (min t B) (-B) with r | r <;> linarith
    have b := (Real.pow_div_factorial_le_exp _ (abs_nonneg (σ⁻¹ * t)) 8).trans (Real.exp_abs_le _)
    rw [abs_mul, abs_of_pos (inv_pos.2 p), show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by norm_num [Nat.factorial]] at b
    rw [neg_mul]
    calc _ ≤ |t| ^ 2 * |t| ^ 6 / B ^ 6 := (le_div_iff₀ (by positivity)).2 a
      _ = 40320 * σ ^ 8 / B ^ 6 * ((σ⁻¹ * |t|) ^ 8 / 40320) := by field_simp
      _ ≤ _ := by gcongr
  have i (c : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := v) c
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (((i _).add (i _)).const_mul _) (.of_forall l)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (i _) (i _)]
  calc _ ≤ 40320 * σ ^ 8 / B ^ 6 * (3 + 3) := by gcongr; exacts [m _ rfl, m _ (neg_sq _)]
    _ = 241920 * (σ ^ 2) ^ 4 / B ^ 6 := by ring
    _ ≤ _ := by rw [q]; gcongr; norm_num
theorem strike_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (i : Integrable (fun t => t) μ) (h : s ≤ t) :
    μ.real (Ici t) * (t - s) ≤ strike μ s - strike μ t ∧ strike μ s - strike μ t ≤ μ.real (Ici s) * (t - s) := by
  have j (c : ℝ) : Integrable (fun x => max (x - c) 0) μ := (i.sub (integrable_const c)).pos_part
  have e (c : ℝ) : μ.real (Ici c) * (t - s) = ∫ x, (Ici c).indicator (fun _ => t - s) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul]
  have k (c : ℝ) : Integrable ((Ici c).indicator fun _ => t - s) μ := (integrable_const _).indicator measurableSet_Ici
  rw [e, e, strike, strike, ← integral_sub (j s) (j t)]
  refine ⟨integral_mono (k t) ((j s).sub (j t)) fun x => ?_, integral_mono ((j s).sub (j t)) (k s) fun x => ?_⟩ <;>
    simp only [indicator_apply, mem_Ici, max_def] <;> split_ifs <;> linarith
theorem eq_of_strike {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : Integrable (fun t => t) μ)
    (j : Integrable (fun t => t) ν) (h : ∀ s, strike μ s = strike ν s) : μ = ν := by
  have half {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : Integrable (fun t => t) μ) (j : Integrable (fun t => t) ν)
      (h : ∀ s, strike μ s = strike ν s) (t : ℝ) : μ.real (Ici t) ≤ ν.real (Ici t) := by
    refine ge_of_tendsto ((GaussianFoundations.Flag.tail_left ν t).mono_left (nhdsWithin_mono t Iio_subset_Iic_self))
      (eventually_nhdsWithin_of_forall fun s (p : s < t) => le_of_mul_le_mul_right ?_ (sub_pos.2 p))
    have l := (strike_sub i p.le).1
    rw [h, h] at l
    exact l.trans (strike_sub j p.le).2
  exact GaussianFoundations.Flag.ext_tail μ ν fun t => (half i j h t).antisymm (half j i (fun s => (h s).symm) t)
theorem displ_unique {y z : GaussianFoundations.Flag L} {μ : Measure ℝ} [IsFiniteMeasure μ] (i : Integrable (fun t => t) μ) (h : ∀ s, GaussianFoundations.Flag.excess z y s = strike μ s) :
    differenceLaw y z = μ :=
  eq_of_strike (differenceLaw_int y z) i fun s => (differenceLaw_call y z s).trans (h s)
theorem call_chord_le (y y' z z' : GaussianFoundations.Flag L) (u : unitInterval) (s t : ℝ) :
    GaussianFoundations.Flag.excess (chord z z' u) (chord y y' u) ((1 - u) * s + u * t) ≤ (1 - u) * GaussianFoundations.Flag.excess z y s + u * GaussianFoundations.Flag.excess z' y' t := by
  rw [← GaussianFoundations.Flag.excess_smul (h := unitInterval.one_minus_nonneg u), ← GaussianFoundations.Flag.excess_smul (h := u.2.1)]
  exact GaussianFoundations.Flag.excess_add_le ..

theorem cut_dil_ind (X : L) (s t : ℝ) : ((s : ℝ) • GaussianFoundations.Flag.ind X) t = if t ≤ 0 then ⊤ else if t ≤ s then X else ⊥ := by
  rcases le_or_gt s 0 with p | p
  · rw [dil_nonpos p, GaussianFoundations.Flag.zero_apply]
    split_ifs with u v
    exacts [rfl, absurd (v.trans p) u, rfl]
  · simp only [GaussianFoundations.Flag.smul_apply _ p, GaussianFoundations.Flag.ind_apply, div_le_iff₀ p, zero_mul, one_mul]
theorem ind_len (X : L) : GaussianFoundations.Flag.mean (GaussianFoundations.Flag.ind X) = GaussianFoundations.rk X := GaussianFoundations.Flag.mean_ind X
theorem ind_meet (X Y : L) : GaussianFoundations.Flag.ind (X ⊓ Y) = GaussianFoundations.Flag.ind X ⊓ GaussianFoundations.Flag.ind Y := ind_inf X Y
theorem ind_join (X Y : L) : GaussianFoundations.Flag.ind (X ⊔ Y) = GaussianFoundations.Flag.ind X ⊔ GaussianFoundations.Flag.ind Y := ind_sup X Y
theorem gap_ind (X Y : L) : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.ind X) (GaussianFoundations.Flag.ind Y) 0 = GaussianFoundations.exc X Y := by
  rw [gap_eq_sup, ← ind_sup, ind_len, ind_len, excess_eq_rank_sup_sub]
theorem inCap_ind (X : L) : GaussianFoundations.Flag.ind X ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1) :=
  ⟨ind_bot.ge.trans (ind_mono bot_le), (ind_mono le_top).trans ind_top.le⟩
theorem capped_anchor (a : ℝ) : Capped (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) := ⟨a, a, le_rfl, le_rfl⟩
theorem simple_anchor (a : ℝ) : GaussianFoundations.Flag.IsFinite (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) := by
  refine (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun t => ?_)
  rw [GaussianFoundations.Flag.const_apply]
  split_ifs <;> simp
theorem simple_ind (X : L) : GaussianFoundations.Flag.IsFinite (GaussianFoundations.Flag.ind X) := by
  refine (toFinite {⊤, X, ⊥}).subset (range_subset_iff.2 fun t => ?_)
  rw [GaussianFoundations.Flag.ind_apply]
  split_ifs <;> simp

variable {x y z w}
theorem _root_.FiniteCoverTheory.Flags.InCap.le_shift (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : y ≤ GaussianFoundations.Flag.shift z (b - a) := by
  have l := (InCap.shift k (b - a)).1
  rw [add_sub_cancel] at l
  exact h.2.trans l
protected theorem _root_.FiniteCoverTheory.Flags.InCap.sup (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : (y ⊔ z) ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) := by
  rw [mem_Icc, sup_le_iff]
  exact ⟨k.1.trans le_sup_right, h.2, k.2⟩
protected theorem _root_.FiniteCoverTheory.Flags.InCap.inf (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : (y ⊓ z) ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) := by
  rw [mem_Icc, le_inf_iff]
  exact ⟨⟨h.1, k.1⟩, inf_le_right.trans k.2⟩
protected theorem _root_.FiniteCoverTheory.Flags.InCap.chord (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (u : unitInterval) : chord y z u ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) :=
  ⟨(chord_self _ u).ge.trans (chord_mono h.1 k.1 u), (chord_mono h.2 k.2 u).trans (chord_self _ u).le⟩
protected theorem _root_.FiniteCoverTheory.Flags.Capped.dil (h : Capped y) (t : ℝ) : Capped ((t : ℝ) • y) := by
  obtain ⟨a, b, m⟩ := h
  exact y.smul_max t ▸ InCap.capped (InCap.dil m (le_max_right t 0))
protected theorem _root_.FiniteCoverTheory.Flags.Capped.capped_add₂ (h : Capped y) (k : Capped z) : Capped (y + z) := by
  obtain ⟨a, b, l, r⟩ := k
  refine (h.shift a).of_between (h.shift b) ?_ ?_ <;> rw [← GaussianFoundations.Flag.add_const] <;> gcongr

variable {κ κ' : Type*} [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ']
theorem bar_dist (x y : κ → GaussianFoundations.Flag L) : dist (bar x) (bar y) ≤ 𝔼 j, dist (x j) (y j) := by
  rw [Fintype.expect_eq_sum_div_card]
  exact dist_bar_le x y
theorem bar_eq_of_test {x : κ → GaussianFoundations.Flag L} {y : κ' → GaussianFoundations.Flag L} (h : ∀ g : GaussianFoundations.Flag L → ℝ, 𝔼 j, g (x j) = 𝔼 j, g (y j)) : bar x = bar y := by
  simp only [Fintype.expect_eq_sum_div_card] at h
  refine eq_of_pair ?_ ?_
  · rw [size_bar_sq, h (GaussianFoundations.Flag.pair · (bar x)), GaussianFoundations.Flag.pair_comm (bar x)]
    exact le_pair_bar y _
  · rw [size_bar_sq, ← h (GaussianFoundations.Flag.pair · (bar y))]
    exact le_pair_bar x _
end A

end AbelianMotives.Flags
