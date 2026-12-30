import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Scales

theorem tendsto_integral_of_antitone {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ i in l, Antitone (f i)) (hg : Antitone g) (lim : ∀ᵐ a, Tendsto (f · a) l (𝓝 (g a)))
    (p q : ℝ) : Tendsto (fun i => ∫ a in p..q, f i a) l (𝓝 (∫ a in p..q, g a)) := by
  obtain ⟨Q, sub, count, dense⟩ := (Measure.dense_of_ae lim).exists_countable_dense_subset
  have := count.to_subtype
  let l' := (⨅ a : Q, comap (f · a) (𝓝 (g a))) ⊓ 𝓟 {i | Antitone (f i)}
  have le : l ≤ l' := le_inf (le_iInf fun a => Tendsto.le_comap (sub a.2)) (le_principal_iff.2 hf)
  have anti : ∀ᶠ i in l', Antitone (f i) := mem_inf_of_right (mem_principal_self _)
  have key (a) (ha : a ∈ Q) : Tendsto (f · a) l' (𝓝 (g a)) :=
    tendsto_inf_left (tendsto_iInf' (⟨a, ha⟩ : Q) tendsto_comap)
  obtain ⟨u, hu, up⟩ := dense.exists_le (min p q)
  obtain ⟨v, hv, vq⟩ := dense.exists_ge (max p q)
  refine .mono_left (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l := l')
    (fun _ => max |g v - 1| |g u + 1|) (anti.mono fun i h => h.measurable.aestronglyMeasurable) ?_
    intervalIntegrable_const ?_) le
  · filter_upwards [anti, (key u hu).eventually_le_const (lt_add_one _),
      (key v hv).eventually_const_le (sub_one_lt _)] with i h h₁ h₂
    exact .of_forall fun a ha =>
      abs_le_max_abs_abs (h₂.trans (h (ha.2.trans vq))) ((h (up.trans ha.1.le)).trans h₁)
  · filter_upwards [hg.countable_not_continuousAt.ae_notMem volume] with a ha _
    have ha : ContinuousAt g a := not_not.1 ha
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨s, t, mem, sub⟩ := (ha.eventually_const_lt hb).exists_Ioo_subset
      obtain ⟨w, hw, h₁, h₂⟩ := dense.exists_between mem.2
      filter_upwards [anti, (key w hw).eventually_const_lt (sub ⟨mem.1.trans h₁, h₂⟩)] with i h lt
      exact lt.trans_le (h h₁.le)
    · obtain ⟨s, t, mem, sub⟩ := (ha.eventually_lt_const hb).exists_Ioo_subset
      obtain ⟨w, hw, h₁, h₂⟩ := dense.exists_between mem.1
      filter_upwards [anti, (key w hw).eventually_lt_const (sub ⟨h₁, h₂.trans mem.2⟩)] with i h lt
      exact (h h₂.le).trans_lt lt

section Lovasz

variable {L : Type*} [CompleteMetricLattice L] {χ : L → ℝ} {C R : ℝ}

private theorem intervalIntegrable_step (mono : Monotone fun S => χ S + C * val S)
    (x : RealFiltration L) (p q : ℝ) : IntervalIntegrable (fun a => χ (x.step a)) volume p q := by
  simpa using ((mono.comp_antitone x.antitone_step).intervalIntegrable (μ := volume) (a := p) (b := q)).sub
    ((val_mono.comp_antitone x.antitone_step).intervalIntegrable.const_mul C)

private theorem integral_step_eq (mono : Monotone fun S => χ S + C * val S) (x : RealFiltration L)
    (p q : ℝ) : ∫ a in p..q, χ (x.step a) =
      (∫ a in p..q, (χ (x.step a) + C * val (x.step a))) - C * ∫ a in p..q, val (x.step a) := by
  rw [intervalIntegral.integral_add (intervalIntegrable_step mono x p q)]
  · simp
  · exact (val_mono.comp_antitone x.antitone_step).intervalIntegrable.const_mul C

private theorem lovasz_eq_sub (mono : Monotone fun S => χ S + C * val S) {x : RealFiltration L}
    (bd : x.IsBounded R) : x.lovasz χ =
      (∫ a in -|R|..|R|, χ (x.step a)) - ∫ a in -|R|..|R|, χ ((0 : RealFiltration L).step a) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_step mono ..) (intervalIntegrable_step mono ..),
    intervalIntegral.integral_eq_integral_of_support_subset]
  · simp only [lovasz, layerCakeIntegrand, step_zero]
  · refine Function.support_subset_iff'.2 fun a ha => ?_
    rw [IsBounded.step_eq_ite_of_notMem_Ioc (bd.mono (le_abs_self R)) ha,
      IsBounded.step_eq_ite_of_notMem_Ioc (isInterleaved_self 0 (abs_nonneg R)) ha, sub_self]

end Lovasz

namespace BundleLimit

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} {A : c.BundleLimit D E E'}
  {x y : ∀ i, RealFiltration (E i).Sub} {x' y' : RealFiltration E'.Sub} {a b R R' : ℝ}

variable (A) in
def StepLim (x : ∀ i, RealFiltration (E i).Sub) (x' : RealFiltration E'.Sub) : Prop :=
  ∀ a, ContinuousAt x'.step a → A.SubLim (fun i => (x i).step a) (x'.step a)

namespace StepLim

theorem ae (h : A.StepLim x x') : ∀ᵐ a, A.SubLim (fun i => (x i).step a) (x'.step a) :=
  (x'.antitone_step.countable_not_continuousAt_of_val.ae_notMem volume).mono fun a ha =>
    h a (not_not.1 ha)

theorem exists_step (h : A.StepLim x x') (lt : a < b) :
    ∃ t ∈ Ioo a b, A.SubLim (fun i => (x i).step t) (x'.step t) :=
  ((Measure.dense_of_ae h.ae).exists_between lt).imp fun _ => And.symm

theorem of_squeeze (h : ∀ a b, a < b → ∀ ε > (0 : ℝ), ∃ T T', A.SubLim T T' ∧
    relVal (x'.step b) T' ≤ ε ∧ relVal T' (x'.step a) ≤ ε ∧
    ∀ᶠ i in c.filter, relVal ((x i).step b) (T i) ≤ ε ∧ relVal (T i) ((x i).step a) ≤ ε) :
    A.StepLim x x' := fun a cont => .of_approx fun ε pos => by
  have pos' : 0 < ε / 8 := by positivity
  have near := Metric.tendsto_nhds.1 cont _ pos'
  obtain ⟨p, hp, nearp⟩ := near.exists_lt
  obtain ⟨q, hq, nearq⟩ := near.exists_gt
  obtain ⟨T, T', hT, t₁, t₂, t₃⟩ := h p a hp _ pos'
  obtain ⟨U, U', hU, u₁, -, u₃⟩ := h a q hq _ pos'
  simp only [dist_eq_relVal_add_relVal] at nearp nearq ⊢
  have h₁ := relVal_triangle T' (x'.step p) (x'.step a)
  have h₂ := relVal_nonneg (x'.step a) (x'.step p)
  have : relVal T' U' < ε / 2 := by
    linarith [relVal_triangle T' (x'.step a) U', relVal_triangle (x'.step a) (x'.step q) U',
      relVal_nonneg (x'.step q) (x'.step a)]
  refine ⟨T, T', hT, by linarith, ?_⟩
  filter_upwards [t₃, u₃, (hT.tendsto_relVal hU).eventually_le_const this] with i t₃ u₃ le
  linarith [t₃.1, u₃.2, relVal_triangle (T i) (U i) ((x i).step a)]

theorem of_between (h : ∀ a b, a < b → ∃ T T', A.SubLim T T' ∧ x'.step b ≤ T' ∧ T' ≤ x'.step a ∧
    ∀ᶠ i in c.filter, (x i).step b ≤ T i ∧ T i ≤ (x i).step a) : A.StepLim x x' :=
  of_squeeze fun a b lt _ pos =>
    have ⟨T, T', lim, h₁, h₂, h₃⟩ := h a b lt
    ⟨T, T', lim, (relVal_nonpos_iff.2 h₁).trans pos.le, (relVal_nonpos_iff.2 h₂).trans pos.le,
      h₃.mono fun _ h => ⟨(relVal_nonpos_iff.2 h.1).trans pos.le, (relVal_nonpos_iff.2 h.2).trans pos.le⟩⟩

theorem of_dense (h : ∀ a b, a < b → ∃ t ∈ Ioo a b, A.SubLim (fun i => (x i).step t) (x'.step t)) :
    A.StepLim x x' := of_between fun a b lt =>
  have ⟨_, ⟨h₁, h₂⟩, lim⟩ := h a b lt
  ⟨_, _, lim, x'.antitone_step h₂.le, x'.antitone_step h₁.le,
    .of_forall fun i => ⟨(x i).antitone_step h₂.le, (x i).antitone_step h₁.le⟩⟩

theorem of_ae (h : ∀ᵐ a, A.SubLim (fun i => (x i).step a) (x'.step a)) : A.StepLim x x' :=
  of_dense fun _ _ lt => ((Measure.dense_of_ae h).exists_between lt).imp fun _ => And.symm

theorem of_approx (h : ∀ ε > (0 : ℝ), ∃ y y', A.StepLim y y' ∧ dist x' y' ≤ ε ∧
    ∀ᶠ i in c.filter, dist (x i) (y i) ≤ ε) : A.StepLim x x' := of_squeeze fun a b lt ε pos => by
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a + 3 * r := ⟨(b - a) / 3, by linarith, by ring⟩
  have key {L : Type} [CompleteMetricLattice L] {u v : RealFiltration L} (near : dist u v ≤ √(ε * r ^ 2))
      {s t : ℝ} (le : s + r ≤ t) : relVal (u.step t) (v.step s) ≤ ε :=
    (relVal_mono (u.antitone_step le) le_rfl).trans <| le_of_mul_le_mul_right
      ((relVal_mul_sq_le u v s hr.le).trans ((Real.le_sqrt dist_nonneg (by positivity)).1 near))
      (by positivity)
  obtain ⟨y, y', lim, near', near⟩ := h √(ε * r ^ 2) (by positivity)
  obtain ⟨t, ⟨h₁, h₂⟩, lim⟩ := lim.exists_step (a := a + r) (b := a + 2 * r) (by linarith)
  exact ⟨_, _, lim, key near' (by linarith), key (by rwa [dist_comm]) h₁.le,
    near.mono fun i near => ⟨key near (by linarith), key (by rwa [dist_comm]) h₁.le⟩⟩

protected theorem const (t : ℝ) : A.StepLim (fun _ => const t) (const t) := fun a _ => by
  simp only [step_const]; split_ifs; exacts [.top, .bot]

protected theorem zero : A.StepLim (fun _ => 0) 0 := by
  simpa only [const_zero] using StepLim.const (A := A) 0

protected theorem indicator {S S'} (h : A.SubLim S S') :
    A.StepLim (fun i => RealFiltration.indicator (S i)) (RealFiltration.indicator S') := fun a _ => by
  simp only [step_indicator]; split_ifs; exacts [.top, h, .bot]

protected theorem sup (h : A.StepLim x x') (k : A.StepLim y y') :
    A.StepLim (fun i => x i ⊔ y i) (x' ⊔ y') := of_ae <| (h.ae.and k.ae).mono fun _ h => h.1.sup h.2

protected theorem inf (h : A.StepLim x x') (k : A.StepLim y y') :
    A.StepLim (fun i => x i ⊓ y i) (x' ⊓ y') := of_ae <| (h.ae.and k.ae).mono fun _ h => h.1.inf h.2

protected theorem truncate (h : A.StepLim x x') (R : ℝ≥0) :
    A.StepLim (fun i => (x i).truncate R) (x'.truncate R) := (h.inf (.const _)).sup (.const _)

protected theorem translate (h : A.StepLim x x') (t : ℝ) :
    A.StepLim (fun i => (x i).translate t) (x'.translate t) := of_dense fun a b lt => by
  obtain ⟨s, ⟨h₁, h₂⟩, lim⟩ := h.exists_step (sub_lt_sub_right lt t)
  exact ⟨s + t, ⟨by linarith, by linarith⟩, by simpa [step_translate] using lim⟩

protected theorem smul (h : A.StepLim x x') (t : ℝ≥0) : A.StepLim (fun i => t • x i) (t • x') := by
  obtain rfl | ne := eq_or_ne t 0
  · simpa only [RealFiltration.zero_smul] using StepLim.zero
  have pos : (0 : ℝ) < t := by positivity
  refine of_dense fun a b lt => ?_
  obtain ⟨s, ⟨h₁, h₂⟩, lim⟩ := h.exists_step (div_lt_div_of_pos_right lt pos)
  exact ⟨s * t, ⟨(div_lt_iff₀ pos).1 h₁, (lt_div_iff₀ pos).1 h₂⟩, by simpa [step_smul, ne] using lim⟩

protected theorem le (h : A.StepLim x x') (k : A.StepLim y y') (le : ∀ᶠ i in c.filter, x i ≤ y i) :
    x' ≤ y' := le_of_step_add_le fun a r pos => by
  obtain ⟨t, ⟨h, k⟩, h₁, h₂⟩ :=
    (Measure.dense_of_ae (h.ae.and k.ae)).exists_between (lt_add_of_pos_right a pos)
  exact (x'.antitone_step h₂.le).trans
    ((h.le k (le.mono fun _ le => le t)).trans (y'.antitone_step h₁.le))

theorem isBounded (h : A.StepLim x x') (bd : ∀ᶠ i in c.filter, (x i).IsBounded R) : x'.IsBounded R :=
  ⟨(StepLim.const _).le h (bd.mono fun _ h => h.1), h.le (.const _) (bd.mono fun _ h => h.2)⟩

theorem subLim_of_tendsto_val (h : A.StepLim x x')
    (lim : Tendsto (fun i => val ((x i).step a)) c.filter (𝓝 (val (x'.step a)))) :
    A.SubLim (fun i => (x i).step a) (x'.step a) := .of_approx fun ε pos => by
  obtain ⟨p, hp, near⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 (x'.tendsto_step_nhdsLT a) ε pos)
  obtain ⟨t, mem, k⟩ := h.exists_step (show p < a from hp)
  have near : dist (x'.step a) (x'.step t) < ε := by rw [dist_comm]; exact near mem
  refine ⟨_, _, k, near.le, ?_⟩
  rw [dist_of_le (x'.antitone_step mem.2.le)] at near
  filter_upwards [(k.tendsto_val.sub lim).eventually_le_const near] with i le
  rwa [dist_of_le ((x i).antitone_step mem.2.le)]

theorem val_step_eq (h : A.StepLim x x') {F : ℝ → ℝ}
    (lim : ∀ᵐ t, Tendsto (fun i => val ((x i).step t)) c.filter (𝓝 (F t)))
    (cont : ContinuousWithinAt F (Iio a) a) : val (x'.step a) = F a := by
  refine tendsto_nhds_unique_of_frequently_eq
    ((continuous_val.tendsto _).comp (x'.tendsto_step_nhdsLT a)) cont
    ((nhdsLT_basis a).frequently_iff.2 fun p hp => ?_)
  obtain ⟨t, ⟨h, k⟩, mem⟩ := (Measure.dense_of_ae (h.ae.and lim)).exists_between hp
  exact ⟨t, mem, h.val_eq_of_tendsto k⟩

theorem tendsto_lovasz (h : A.StepLim x x') (bd : ∀ᶠ i in c.filter, (x i).IsBounded R)
    {χ : ∀ i, (E i).Sub → ℝ} {χ' : E'.Sub → ℝ} {C : ℝ}
    (mono : ∀ᶠ i in c.filter, Monotone fun S => χ i S + C * val S)
    (lim : ∀ S S', A.SubLim S S' → Tendsto (fun i => χ i (S i)) c.filter (𝓝 (χ' S'))) :
    Tendsto (fun i => (x i).lovasz (χ i)) c.filter (𝓝 (x'.lovasz χ')) := by
  have lim' {S S'} (h : A.SubLim S S') := (lim _ _ h).add (h.tendsto_val.const_mul C)
  have mono' : Monotone fun S => χ' S + C * val S := fun S' T' le => by
    obtain ⟨S, hS⟩ := A.exists_family S'
    obtain ⟨T, hT⟩ := A.exists_family T'
    rw [← sup_eq_right.2 le]
    exact le_of_tendsto_of_tendsto (lim' hS) (lim' (hS.sup hT)) (mono.mono fun _ h => h le_sup_left)
  have key {y y'} (k : A.StepLim y y') : Tendsto (fun i => ∫ a in -|R|..|R|, χ i ((y i).step a))
      c.filter (𝓝 (∫ a in -|R|..|R|, χ' (y'.step a))) := by
    rw [integral_step_eq mono']
    refine .congr' (mono.mono fun i h => (integral_step_eq h ..).symm) (.sub ?_ (.const_mul _ ?_))
    · exact tendsto_integral_of_antitone (mono.mono fun i h => h.comp_antitone (y i).antitone_step)
        (mono'.comp_antitone y'.antitone_step) (k.ae.mono fun _ h => lim' h) ..
    · exact tendsto_integral_of_antitone (.of_forall fun i => val_mono.comp_antitone (y i).antitone_step)
        (val_mono.comp_antitone y'.antitone_step) (k.ae.mono fun _ h => h.tendsto_val) ..
  rw [lovasz_eq_sub mono' (h.isBounded bd)]
  exact ((key h).sub (key .zero)).congr' ((mono.and bd).mono fun i h => (lovasz_eq_sub h.1 h.2).symm)

theorem tendsto_inner (h : A.StepLim x x') (k : A.StepLim y y')
    (hx : ∀ᶠ i in c.filter, (x i).IsBounded R) (hy : ∀ᶠ i in c.filter, (y i).IsBounded R') :
    Tendsto (fun i => ⟪x i, y i⟫) c.filter (𝓝 ⟪x', y'⟫) := by
  simp only [inner_eq_lovasz (x _), inner_eq_lovasz x']
  refine h.tendsto_lovasz hx (C := R') (hy.mono fun i bd S T le => ?_) fun S S' hS => ?_
  · have := mul_sub_le_inner_indicator_sub le (le_top.trans (bd.top _ le_rfl).ge)
    dsimp only; linarith
  · simp only [inner_indicator_eq_lovasz_val_inf]
    refine k.tendsto_lovasz hy (C := 0) (.of_forall fun i T U le => ?_) fun T T' hT => (hS.inf hT).tendsto_val
    simpa using val_mono (inf_le_inf_left (S i) le)

theorem tendsto_dist (h : A.StepLim x x') (k : A.StepLim y y')
    (hx : ∀ᶠ i in c.filter, (x i).IsBounded R) (hy : ∀ᶠ i in c.filter, (y i).IsBounded R') :
    Tendsto (fun i => dist (x i) (y i)) c.filter (𝓝 (dist x' y')) := by
  simpa only [← RealFiltration.dist_sq_eq_inner, Real.sqrt_sq dist_nonneg] using
    (((h.tendsto_inner h hx hx).add (k.tendsto_inner k hy hy)).sub
      ((h.tendsto_inner k hx hy).const_mul 2)).sqrt

end StepLim

theorem exists_stepLim (bd : ∀ᶠ i in c.filter, (x i).IsBounded R)
    (h : ∀ a b, a < b → ∃ T, A.HasLim T ∧ ∀ᶠ i in c.filter, (x i).step b ≤ T i ∧ T i ≤ (x i).step a) :
    ∃ x', A.StepLim x x' := by
  let s (a : ℝ) : E'.Sub :=
    sInf {T' | ∃ T b, A.SubLim T T' ∧ b < a ∧ ∀ᶠ i in c.filter, (x i).step b ≤ T i}
  have s_le {T T' a b} (lim : A.SubLim T T') (lt : b < a) (le : ∀ᶠ i in c.filter, (x i).step b ≤ T i) :
      s a ≤ T' := sInf_le ⟨T, b, lim, lt, le⟩
  have le_s {T T' a} (lim : A.SubLim T T') (le : ∀ᶠ i in c.filter, T i ≤ (x i).step a) : T' ≤ s a :=
    le_sInf fun _ ⟨U, b, k, lt, le'⟩ => lim.le k <| (le.and le').mono fun i h =>
      h.1.trans (((x i).antitone_step lt.le).trans h.2)
  have anti : Antitone s := fun a b le => le_sInf fun _ ⟨_, _, k, lt, le'⟩ => s_le k (lt.trans_le le) le'
  refine ⟨⟨s, anti, fun a => le_sInf fun _ ⟨_, b, k, lt, le⟩ => ?_,
    anti.integrable_mul_of_abs_le (integrable_zero _ _ _) (eventually_sup.2 ⟨?_, ?_⟩)⟩,
    .of_between fun a b lt => ?_⟩
  · obtain ⟨t, h₁, h₂⟩ := exists_between lt
    exact iInf₂_le_of_le t h₂ (s_le k h₁ le)
  · filter_upwards [eventually_le_atBot 0, eventually_le_atBot (-R)] with a h₁ h₂
    have : s a = ⊤ := top_unique (le_s .top (bd.mono fun _ h => (h.top a h₂).ge))
    simp [layerCakeIntegrand, this, h₁]
  · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (R + 1)] with a h₁ h₂
    have : s a = ⊥ := bot_unique (s_le .bot h₂ (bd.mono fun _ h => (h.bot _ (lt_add_one R)).le))
    simp [layerCakeIntegrand, this, h₁.not_ge]
  · obtain ⟨t, h₁, h₂⟩ := exists_between lt
    obtain ⟨T, ⟨T', lim⟩, le⟩ := h a t h₁
    exact ⟨T, T', lim, s_le lim h₂ (le.mono fun _ h => h.1), le_s lim (le.mono fun _ h => h.2),
      le.mono fun i h => ⟨((x i).antitone_step h₂.le).trans h.1, h.2⟩⟩

end BundleLimit

end FontaineMazurTheory.Scales
