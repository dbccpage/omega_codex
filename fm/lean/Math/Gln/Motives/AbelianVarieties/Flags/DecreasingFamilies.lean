import Gln.Motives.AbelianVarieties.Flags.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

section C
variable {y z : GaussianFoundations.Flag L} {g : ℝ → L} {f : L → ℝ}

private theorem tailLen_neg (h : t ≤ 0) : tailLen g t = GaussianFoundations.rk (g t) - GaussianFoundations.rk (⊤ : L) := by
  simp [tailLen, h]
private theorem tailLen_pos (h : 0 < t) : tailLen g t = GaussianFoundations.rk (g t) := by
  simp [tailLen, h.not_ge]

private theorem mul_le_setIntegral {μ : Measure ℝ} {H : ℝ → ℝ} {S : Set ℝ} (i : Integrable H μ) (m : MeasurableSet S) (fin : μ S ≠ ⊤)
    (h : ∀ u ∈ S, c ≤ H u) : μ.real S * c ≤ ∫ u in S, H u ∂μ := by
  have l := setIntegral_mono_on (integrableOn_const (C := c) fin) i.integrableOn m h
  rwa [setIntegral_const, smul_eq_mul] at l

theorem integrable_tail_cut (y : GaussianFoundations.Flag L) : Integrable fun t => (1 + |t|) * tailLen (⇑y) t := by
  have sq {X : ℝ → ℝ} (m : Measurable X) (l : ∀ x, |X x| ≤ |x|) : Integrable (fun x => |x| * X x) y.law :=
    y.integrable_sq.mono' (measurable_id.abs.mul m).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (l x) (abs_nonneg x))
  have up := (GaussianFoundations.Flag.integrates_between (P := y.law) (X := fun x => x) (Z := fun _ => 0) (f := fun x => |x|) measurable_id measurable_const
    measurable_id.abs (sq (by fun_prop) fun x => by rcases le_total x 0 with p | p <;> simp [p])).integrable
  have down := (GaussianFoundations.Flag.integrates_between (P := y.law) (X := fun _ => 0) (Z := fun x => x) (f := fun x => |x|) measurable_const measurable_id
    measurable_id.abs (sq (by fun_prop) fun x => by rcases le_total x 0 with p | p <;> simp [p])).integrable
  simp only [add_mul, one_mul]
  refine (integrable_tail y).add ((up.add down).mono' (continuous_abs.aestronglyMeasurable.mul (integrable_tail y).1) (.of_forall fun t => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_abs, mul_comm, Pi.add_apply]
  rcases le_or_gt t 0 with p | p
  · have l := mul_le_setIntegral (c := |t|) y.integrable.abs (measurableSet_Iio (a := t)) (measure_ne_top _ _) fun u (q : u < t) => by
      rw [abs_of_nonpos p, abs_of_nonpos (q.le.trans p)]
      exact neg_le_neg q.le
    rw [tailLen_neg p, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (GaussianFoundations.Flag.rk_le_top _)), ← y.law_Iio]
    simpa [p, p.not_gt, Iio] using l
  · have l := mul_le_setIntegral (c := |t|) y.integrable.abs (measurableSet_Ici (a := t)) (measure_ne_top _ _) fun u (q : t ≤ u) =>
      abs_le_abs_of_nonneg p.le q
    rw [tailLen_pos p, abs_of_nonneg (GaussianFoundations.rk_nonneg _), ← y.law_Ici]
    simpa [p, p.not_ge, Ici] using l

theorem rk_left (left : ∀ t, ContinuousWithinAt g (Iic t) t) (t : ℝ) :
    Tendsto (fun s => GaussianFoundations.rk (g s)) (𝓝[<] t) (𝓝 (GaussianFoundations.rk (g t))) :=
  GaussianFoundations.Flag.tendsto_rk ((left t).mono Iio_subset_Iic_self)

theorem tame_of_tail (anti : Antitone g) (tail : Integrable fun t => (1 + |t|) * tailLen g t) : GaussianFoundations.Flag.Tame g := by
  have i := tail.sub tail.comp_neg
  have s := (i.hasSum_intervalIntegral 0).summable.comp_injective Nat.cast_injective
  refine ⟨anti, (summable_nat_add_iff 1).1 (s.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg _) (GaussianFoundations.Flag.tails_nonneg _ _)) fun k => ?_)⟩
  have l := mul_le_setIntegral (c := (k + 1) * GaussianFoundations.Flag.tails g (k + 1)) i (measurableSet_Ioc (a := (k : ℝ)) (b := k + 1)) measure_Ioc_lt_top.ne
    fun u m => by
      have p : 0 < u := k.cast_nonneg.trans_lt m.1
      have v := GaussianFoundations.rk_mono (anti m.2)
      have w := GaussianFoundations.rk_mono (anti (neg_le_neg m.2))
      rw [Pi.sub_apply, abs_neg, abs_of_pos p, ← mul_sub, tailLen_pos p, tailLen_neg (neg_nonpos.2 p.le)]
      refine mul_le_mul (by linarith [m.1]) ?_ (GaussianFoundations.Flag.tails_nonneg _ _) (by positivity)
      unfold GaussianFoundations.Flag.tails
      linarith
  rw [← intervalIntegral.integral_of_le (by linarith)] at l
  simpa using l

theorem tame_cut (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.Tame (⇑y) := tame_of_tail y.antitone (integrable_tail_cut y)

theorem exists_cut (g : ℝ → L) (h : GaussianFoundations.Flag.Tame g) (left : ∀ t, ContinuousWithinAt g (Iic t) t) : ∃ y : GaussianFoundations.Flag L, (⇑y) = g :=
  ⟨.ofSteps g h (rk_left left), rfl⟩

theorem countable_cut (y : GaussianFoundations.Flag L) : {t | ¬ ContinuousAt (⇑y) t}.Countable := by
  refine (rk_monotone.comp_antitone y.antitone).countable_not_continuousAt.mono ?_
  intro t n c
  refine n (tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 c).congr fun s => ?_))
  change |GaussianFoundations.rk (y s) - GaussianFoundations.rk (y t)| = _
  rcases le_total s t with p | p
  · rw [dist_comm, ← GaussianFoundations.dist_of_le (y.step_le p), abs_dist]
  · rw [abs_sub_comm, ← GaussianFoundations.dist_of_le (y.step_le p), abs_dist]

private theorem mul_le_gap {δ : ℝ} (p : 0 ≤ δ) (a : ℝ) (h : ∀ u ∈ Ioc a (a + δ), c ≤ GaussianFoundations.exc (y u) (z u)) : δ * c ≤ GaussianFoundations.Flag.excess y z 0 := by
  have l := mul_le_setIntegral (integrable_gap_cut y z) measurableSet_Ioc measure_Ioc_lt_top.ne h
  rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right p), add_sub_cancel_left] at l
  exact l.trans ((setIntegral_le_integral (integrable_gap_cut y z) (.of_forall fun _ => GaussianFoundations.exc_nonneg _ _)).trans_eq (integral_gap_cut y z))

theorem continuousAt_cut (h : ContinuousAt (⇑y) t) : ContinuousAt (fun p : GaussianFoundations.Flag L × ℝ => p.1 p.2) (y, t) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, p, near⟩ := Metric.continuousAt_iff.1 h (ε / 4) (by positivity)
  have c : Continuous fun q : GaussianFoundations.Flag L × ℝ => dist₁ q.1 y / (δ / 2) := by
    simp only [d1_eq]
    fun_prop
  have e := (c.tendsto (y, t)).eventually_lt_const (u := ε / 4) (by simpa using pos)
  filter_upwards [e, (continuous_snd.tendsto (y, t)).eventually (Ioo_mem_nhds (sub_lt_self t (half_pos p)) (lt_add_of_pos_right t (half_pos p)))] with q l m
  obtain ⟨u, mu, du⟩ := GaussianFoundations.Flag.exists_dist_step_le q.1 y (s := t - δ) (t := t - δ / 2) (by linarith)
  obtain ⟨v, mv, dv⟩ := GaussianFoundations.Flag.exists_dist_step_le q.1 y (s := t + δ / 2) (t := t + δ) (by linarith)
  rw [show t - δ / 2 - (t - δ) = δ / 2 by ring] at du
  rw [show t + δ - (t + δ / 2) = δ / 2 by ring] at dv
  have nu := near (x := u) (abs_sub_lt_iff.2 ⟨by linarith [mu.2], by linarith [mu.1]⟩)
  have nv := near (x := v) (abs_sub_lt_iff.2 ⟨by linarith [mv.2], by linarith [mv.1]⟩)
  have a := ((excess_mono_left (q.1.step_le (mu.2.trans m.1).le) (y t)).trans (GaussianFoundations.excess_le_dist₂ _ _)).trans (dist_triangle _ (y u) _)
  have b := ((excess_anti_right (y t) (q.1.step_le (m.2.trans mv.1).le)).trans (GaussianFoundations.excess_le_dist₂ _ _)).trans (dist_triangle_left _ _ (y v))
  rw [dist_comm (y v) (q.1 v)] at b
  rw [GaussianFoundations.dist_eq_excess_add_excess]
  linarith

def layer (f : L → ℝ) (y : GaussianFoundations.Flag L) (t : ℝ) : ℝ := f (y t) - if t ≤ 0 then f ⊤ else 0
def spread (f : L → ℝ) (y : GaussianFoundations.Flag L) : ℝ := ∫ t, layer f y t
theorem layer_eq (h : f ⊥ = 0) (y : GaussianFoundations.Flag L) (t : ℝ) : layer f y t = f (y t) - f (DFunLike.coe (F := GaussianFoundations.Flag _) 0 t) := by
  rw [layer, GaussianFoundations.Flag.zero_apply, apply_ite f, h]
theorem spread_eq_integral (h : f ⊤ = 0) (y : GaussianFoundations.Flag L) : spread f y = ∫ t, f (y t) :=
  integral_congr_ae (.of_forall fun t => by rw [layer, h, ite_self, sub_zero])
theorem spread_anchor (h : f ⊥ = 0) (a : ℝ) : spread f (GaussianFoundations.Flag.const a) = a * f ⊤ := by
  have k := GaussianFoundations.Flag.integrates_layers (P := Measure.dirac ()) (X := fun _ => a) (f := fun _ => f ⊤) measurable_const measurable_const
    (integrable_const _) (integrable_const _)
  refine (k.congr (fun t => ?_) (by rw [integral_dirac, mul_comm])).eq
  by_cases p : t ≤ a <;> simp [layer, GaussianFoundations.Flag.const_apply, p, h]
theorem spread_len (y : GaussianFoundations.Flag L) : spread GaussianFoundations.rk y = GaussianFoundations.Flag.mean y :=
  y.integrates_mean.eq
private theorem integrates_layer_pair (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.Integrates (layer (fun X => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) z) y) (GaussianFoundations.Flag.pair y z) :=
  (FiniteCoverTheory.Flags.integrates_layers y z).congr (fun t => by rw [layer, ind_top, GaussianFoundations.Flag.pair_const_left, one_mul]) rfl
theorem integrable_layer_pair (y z : GaussianFoundations.Flag L) : Integrable (layer (fun X => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) z) y) := (integrates_layer_pair y z).integrable
theorem integral_layer_pair (y z : GaussianFoundations.Flag L) : ∫ t, layer (fun X => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) z) y t = GaussianFoundations.Flag.pair y z := (integrates_layer_pair y z).eq
theorem spread_pair (y z : GaussianFoundations.Flag L) : spread (fun X => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) z) y = GaussianFoundations.Flag.pair y z := integral_layer_pair y z
theorem _root_.FiniteCoverTheory.Flags.Simple.integrableOn (h : GaussianFoundations.Flag.IsFinite y) (f : L → ℝ) {a b : ℝ} : IntegrableOn (fun t => f (y t)) (Ioc a b) :=
  ((SimpleFunc.mk y (fun _ => (measurable_cut y).measurableSet_eq_fun stronglyMeasurable_const) h).map f).integrable_of_isFiniteMeasure
theorem _root_.FiniteCoverTheory.Flags.Simple.integrable_layer (h : GaussianFoundations.Flag.IsFinite y) (bot : f ⊥ = 0) : Integrable (layer f y) := by
  obtain ⟨R, k, p⟩ := ((Simple.capped h).eventually.and (eventually_ge_atTop 0)).exists
  rw [funext (layer_eq bot y)]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioc (-R) R)
    ((Simple.integrableOn h f).sub (Simple.integrableOn (simple_anchor 0) f)) fun t m => ?_
  rw [GaussianFoundations.Flag.zero_apply, sub_eq_zero]
  rcases le_or_gt t (-R) with l | l
  · simp [InCap.cut_top k l, l.trans (neg_nonpos.2 p)]
  · have r : R < t := not_le.1 fun q => m ⟨l, q⟩
    simp [InCap.cut_bot k r, (p.trans_lt r).not_ge]
theorem _root_.FiniteCoverTheory.Flags.Simple.integrable (h : GaussianFoundations.Flag.IsFinite y) (bot : f ⊥ = 0) (top : f ⊤ = 0) : Integrable fun t => f (y t) :=
  (Simple.integrable_layer h bot).congr (.of_forall fun t => by rw [layer, top, ite_self, sub_zero])

end C

end AbelianMotives.Flags

namespace LTSeries
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open AbelianMotives.Flags Filter Topology Set
variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {t : ℝ} {z : GaussianFoundations.Flag L} (g : LTSeries ℝ)
def mesh : ℝ := ⨆ i : Fin g.length, (g i.succ - g i.castSucc)
theorem lo_le (i : Fin (g.length + 1)) : g.head ≤ g i := g.strictMono.monotone (Fin.zero_le i)
theorem le_hi (i : Fin (g.length + 1)) : g i ≤ g.last := g.strictMono.monotone (Fin.le_last i)
theorem lo_le_hi : g.head ≤ g.last :=
  g.strictMono.monotone (Fin.zero_le (Fin.last _))
theorem lt_succ (i : Fin g.length) : g i.castSucc < g i.succ := g.strictMono Fin.castSucc_lt_succ
theorem jump_le (i : Fin g.length) : g i.succ - g i.castSucc ≤ g.mesh :=
  le_ciSup (f := fun i : Fin g.length => g i.succ - g i.castSucc) (finite_range _).bddAbove i
theorem mesh_nonneg : 0 ≤ g.mesh := Real.iSup_nonneg fun i => sub_nonneg.2 (g.lt_succ i).le
theorem exists_fine {a b ε : ℝ} (h : a ≤ b) (hε : 0 < ε) : ∃ g : LTSeries ℝ, g.head = a ∧ g.last = b ∧ g.mesh ≤ ε := by
  rcases h.eq_or_lt with rfl | l
  · exact ⟨.singleton _ a, rfl, rfl, Real.iSup_le (fun i => i.elim0) hε.le⟩
  obtain ⟨n, p⟩ := exists_nat_gt ((b - a) / ε)
  have pos : (0 : ℝ) < n := (div_pos (sub_pos.2 l) hε).trans p
  have q : 0 < (b - a) / n := div_pos (sub_pos.2 l) pos
  refine ⟨.mk n (fun i => a + i * ((b - a) / n)) fun i j r => ?_, ?_, ?_, Real.iSup_le (fun i => ?_) hε.le⟩
  · have : (i : ℝ) < j := by exact_mod_cast r
    dsimp only
    gcongr
  · change a + ((0 : ℕ) : ℝ) * _ = a
    simp
  · change a + (n : ℝ) * _ = b
    field_simp
    ring
  · change a + ((i + 1 : ℕ) : ℝ) * _ - (a + ((i : ℕ) : ℝ) * _) ≤ ε
    have : (b - a) / n ≤ ε := (div_le_iff₀ pos).2 (by rw [mul_comm]; exact ((div_lt_iff₀ hε).1 p).le)
    push_cast
    linarith
theorem exists_Ioc (l : g.head < t) (r : t ≤ g.last) : ∃ i : Fin g.length, t ∈ Ioc (g i.castSucc) (g i.succ) := by
  have k (j : Fin (g.length + 1)) : t ≤ g j → ∃ i : Fin g.length, t ∈ Ioc (g i.castSucc) (g i.succ) := by
    induction j using Fin.induction with
    | zero => exact fun p => absurd l p.not_gt
    | succ j ih => exact fun p => (le_or_gt t (g j.castSucc)).elim ih fun q => ⟨j, q, p⟩
  exact k _ r
@[elab_as_elim] theorem cases {p : ℝ → Prop} (t : ℝ) (lo : t ≤ g.head → p t) (hi : g.last < t → p t)
    (gap : ∀ i : Fin g.length, g i.castSucc < t → t ≤ g i.succ → p t) : p t :=
  (le_or_gt t g.head).elim lo fun l => (lt_or_ge g.last t).elim hi fun r => (g.exists_Ioc l r).elim fun i m => gap i m.1 m.2
structure Supports (z : GaussianFoundations.Flag L) : Prop where
  lo {t : ℝ} : t ≤ g.head → z t = ⊤
  hi {t : ℝ} : g.last < t → z t = ⊥
  gap (i : Fin g.length) {t : ℝ} : g i.castSucc < t → t ≤ g i.succ → z t = z (g i.succ)
private theorem above (A : Fin g.length → L) (h : g.last < t) :
    (if t ≤ g.head then ⊤ else ⨆ (i : Fin g.length) (_ : t ≤ g i.succ), A i) = ⊥ := by
  simp [(g.lo_le_hi.trans_lt h).not_ge, fun i => ((g.le_hi i).trans_lt h).not_ge]
theorem tame_steps (A : Fin g.length → L) : GaussianFoundations.Flag.Tame fun t => if t ≤ g.head then ⊤ else ⨆ (i : Fin g.length) (_ : t ≤ g i.succ), A i := by
  refine .of_bounded (a := g.head) (fun s t l => ?_) (by simp) (g.above A (lt_add_one _))
  dsimp only
  split_ifs with p q
  exacts [le_rfl, absurd (l.trans p) q, le_top, biSup_mono fun _ => l.trans]
theorem left_steps (A : Fin g.length → L) (t : ℝ) :
    ContinuousWithinAt (fun t => if t ≤ g.head then ⊤ else ⨆ (i : Fin g.length) (_ : t ≤ g i.succ), A i) (Iic t) t := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [GaussianFoundations.Flag.eventually_le_iff t g.head, eventually_all.2 fun i : Fin g.length => GaussianFoundations.Flag.eventually_le_iff t (g i.succ)] with s p q
  simp only [p, q]
def flag (A : Fin g.length → L) : GaussianFoundations.Flag L :=
  .ofSteps (fun t => if t ≤ g.head then ⊤ else ⨆ (i : Fin g.length) (_ : t ≤ g i.succ), A i) (g.tame_steps A) (rk_left (g.left_steps A))
def round (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag L := g.flag fun i => y (g i.succ)
theorem cut_flag_eq (A : Fin g.length → L) (t : ℝ) :
    (g.flag A) t = if t ≤ g.head then ⊤ else ⨆ (i : Fin g.length) (_ : t ≤ g i.succ), A i := rfl
private theorem cut_flag_gap (A : Fin g.length → L) (i : Fin g.length) (u : g i.castSucc < t) (v : t ≤ g i.succ) :
    (g.flag A) t = ⨆ (j : Fin g.length) (_ : i ≤ j), A j := by
  have e (j : Fin g.length) : t ≤ g j.succ ↔ i ≤ j :=
    ⟨fun p => Fin.castSucc_lt_succ_iff.1 (g.strictMono.lt_iff_lt.1 (u.trans_le p)), fun p => v.trans (g.strictMono.monotone (Fin.succ_le_succ_iff.2 p))⟩
  simp only [cut_flag_eq, e, ((g.lo_le _).trans_lt u).not_ge, ite_false]
theorem supports_flag (A : Fin g.length → L) : g.Supports (g.flag A) :=
  ⟨fun p => by simp only [cut_flag_eq, p, ite_true], g.above A,
    fun i _ u v => (g.cut_flag_gap A i u v).trans (g.cut_flag_gap A i (g.lt_succ i) le_rfl).symm⟩
theorem cut_flag {A : Fin g.length → L} (h : Antitone A) (i : Fin g.length) : (g.flag A) (g i.succ) = A i :=
  (g.cut_flag_gap A i (g.lt_succ i) le_rfl).trans (le_antisymm (iSup₂_le fun _ p => h p) (le_iSup₂ (f := fun j (_ : i ≤ j) => A j) i le_rfl))
theorem supports_round (y : GaussianFoundations.Flag L) : g.Supports (g.round y) := g.supports_flag _
theorem cut_round (y : GaussianFoundations.Flag L) (i : Fin g.length) : (g.round y) (g i.succ) = y (g i.succ) :=
  g.cut_flag (fun _ _ p => y.step_le (g.strictMono.monotone (Fin.succ_le_succ_iff.2 p))) i
theorem dist_round_clip_le_mesh (y : GaussianFoundations.Flag L) : dist (g.round y) (clip y g.head g.last) ≤ √(GaussianFoundations.rk (⊤ : L)) * g.mesh := by
  have s := g.supports_round y
  have cap := clip_mem_Icc_const y g.lo_le_hi
  have mid (i : Fin g.length) {t : ℝ} (u : g i.castSucc < t) (v : t ≤ g i.succ) : clip y g.head g.last t = y t := by
    simp only [clip_apply_eq_ite, ((g.lo_le _).trans_lt u).not_ge, v.trans (g.le_hi _), ite_true, ite_false]
  rw [dist_eq_d2, mul_comm]
  refine GaussianFoundations.Flag.d2_le_of_shift g.mesh_nonneg (fun t => (GaussianFoundations.Flag.step_le _ (le_add_of_nonneg_right g.mesh_nonneg)).trans ?_) fun t => ?_
  · refine g.cases t (fun p => (InCap.cut_top cap p).symm ▸ le_top) (fun p => (s.hi p).trans_le bot_le) fun i u v => ?_
    rw [s.gap i u v, cut_round, mid i u v]
    exact y.step_le v
  · refine g.cases t (fun p => (s.lo p).symm ▸ le_top) (fun p => (InCap.cut_bot cap (p.trans_le (le_add_of_nonneg_right g.mesh_nonneg))).trans_le bot_le)
      fun i u v => ?_
    rw [s.gap i u v, cut_round, ← mid i (g.lt_succ i) le_rfl]
    exact GaussianFoundations.Flag.step_le _ (by linarith [g.jump_le i])
variable {g}
theorem Supports.cap (h : g.Supports z) : z ∈ Set.Icc (GaussianFoundations.Flag.const g.head) (GaussianFoundations.Flag.const g.last) := ⟨anchor_le_iff.2 (h.lo le_rfl), le_anchor_iff.2 fun _ => h.hi⟩
theorem Supports.cases_cut (h : g.Supports z) {D : Set L} (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (m : ∀ i : Fin g.length, z (g i.succ) ∈ D) (t : ℝ) :
    z t ∈ D :=
  g.cases t (fun p => h.lo p ▸ top) (fun p => h.hi p ▸ bot) fun i u v => h.gap i u v ▸ m i
theorem Supports.simple (h : g.Supports z) : GaussianFoundations.Flag.IsFinite z :=
  (((finite_range fun i : Fin g.length => z (g i.succ)).insert ⊥).insert ⊤).subset
    (range_subset_iff.2 (h.cases_cut (.inl rfl) (.inr (.inl rfl)) fun i => .inr (.inr ⟨i, rfl⟩)))
end LTSeries
