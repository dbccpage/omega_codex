import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.JointLaws
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

universe u

variable {L : Type u} [CompleteMetricLattice L]

namespace FontaineMazurTheory

theorem JointLaw.exists_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (J : JointLaw L μ)
    {x : RealFiltration L} (h : ∀ a, ∃ A, J.Event (x.step a) A) : ∃ X, J.Var x X := by
  classical
  choose A hA using h
  let Z (ω) : EReal := ⨆ q : ℚ, if ω ∈ A q then ((q : ℝ) : EReal) else ⊥
  have meas : Measurable fun ω => (Z ω).toReal :=
    (Measurable.iSup fun q : ℚ => measurable_const.ite (hA q).1 measurable_const).ereal_toReal
  have top : ⊤ ≤ ⨆ q : ℚ, x.step q := ge_of_eq <| eq_top_of_mass_le <|
    le_of_tendsto' x.tendsto_val_step_mass fun a => (exists_rat_lt a).elim fun q h =>
      val_mono (le_iSup_of_le q (x.antitone_step h.le))
  have bot : ⨅ q : ℚ, x.step q ≤ ⊥ := le_of_eq <| eq_bot_of_val_nonpos <|
    ge_of_tendsto' x.tendsto_val_step_zero fun a => (exists_rat_gt a).elim fun q h =>
      val_mono (iInf_le_of_le q (x.antitone_step h.le))
  have anti : ∀ᵐ ω ∂μ, ∀ q r : ℚ, (q : ℝ) ≤ r → ω ∈ A r → ω ∈ A q := ae_all_iff.2 fun q => ae_all_iff.2 fun r =>
    ae_all_iff.2 fun le => ((hA r).le_iff (hA q)).1 (x.antitone_step le)
  refine ⟨fun ω => (Z ω).toReal, ⟨fun a => ?_⟩⟩
  have e : x.step a = ⨅ (q : ℚ) (_ : q < a), x.step q :=
    le_antisymm (le_iInf₂ fun q h => x.antitone_step h.le) <| le_trans (le_iInf₂ fun b lt =>
      (exists_rat_btwn lt).elim fun q h => iInf₂_le_of_le q h.2 (x.antitone_step h.1.le)) (x.iInf_le_step a)
  rw [e]
  refine (Event.iInf fun q : ℚ => .iInf fun _ => hA q).congr (meas measurableSet_Ici) (eventuallyEq_set.2 ?_)
  filter_upwards [anti, (Event.top.le_iff (.iSup fun q : ℚ => hA q)).1 top,
    ((Event.iInf fun q : ℚ => hA q).le_iff .bot).1 bot] with ω anti top bot
  have ge (q : ℚ) (h : ω ∈ A q) : ((q : ℝ) : EReal) ≤ Z ω := le_iSup_of_le q (by simp [h])
  have le (q : ℚ) (h : ω ∉ A q) : Z ω ≤ (q : ℝ) := iSup_le fun r => by
    split_ifs with hr
    exacts [EReal.coe_le_coe (le_of_not_ge fun le => h (anti q r le hr)), bot_le]
  obtain ⟨p, hp⟩ := mem_iUnion.1 (top trivial)
  obtain ⟨r, hr⟩ := not_forall.1 fun h => bot (mem_iInter.2 h)
  have real := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (le r hr))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (ge p hp))
  rw [← real] at ge le
  simp only [EReal.coe_le_coe_iff, mem_iInter] at ge le ⊢
  exact ⟨fun h => le_of_forall_rat_lt_imp_le fun q lt => ge q (h q lt),
    fun h q lt => by_contra fun hq => lt.not_ge (le_trans h (le q hq))⟩

section Stone

variable [MeasurableSpace (Ultrafilter L)] [BorelSpace (Ultrafilter L)] {D : Sublattice L}

private theorem exists_measure_finset (h : D.IsDistributive) (s : Finset D) {V J : L} (hV : V ∈ D)
    (hJ : J ∈ D) : ∃ μ : Measure (Ultrafilter L), ∀ S : D, S ∈ s ∨ V ≤ S ∨ S ≤ J →
      μ {u | Iic S.1 ∈ u} = .ofReal (relVal (V ⊓ S) J) := by
  classical
  induction s using Finset.induction generalizing V J with
  | empty =>
    refine ⟨ENNReal.ofReal (relVal V J) • .dirac (pure V), fun S hS => ?_⟩
    by_cases le : V ≤ S
    · simp [le]
    · simp [le, relVal_eq_zero_iff.2 (inf_le_of_right_le (a := V) (show S ≤ J by simpa [le] using hS))]
  | insert X s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (D.inf_mem hV X.2) hJ
    obtain ⟨ν, hν⟩ := ih hV (D.sup_mem hJ X.2)
    refine ⟨μ + ν, fun S hS => ?_⟩
    rw [Finset.mem_insert] at hS
    rw [Measure.add_apply, hμ S (by rcases hS with (rfl | h) | h | h <;> simp [*, inf_le_of_left_le]),
      hν S (by rcases hS with (rfl | h) | h | h <;> simp [*, le_sup_of_le_left]),
      ← ENNReal.ofReal_add (relVal_nonneg ..) (relVal_nonneg ..)]
    congr 1
    have := val_sup_add_val_inf (V ⊓ S ⊓ J) (V ⊓ S ⊓ X)
    rw [← h _ (D.inf_mem hV S.2) _ hJ _ X.2, ← inf_inf_distrib_left, inf_comm J, ← inf_assoc] at this
    simp only [relVal, inf_right_comm V X S]
    linarith

private theorem exists_measure (h : D.IsDistributive) (bot : ⊥ ∈ D) (top : ⊤ ∈ D) :
    ∃ μ : FiniteMeasure (Ultrafilter L), ∀ S ∈ D, μ.toMeasure.real {u | Iic S ∈ u} = val S := by
  have cont (S : L) : Continuous fun μ : FiniteMeasure (Ultrafilter L) => μ.toMeasure.real {u | Iic S ∈ u} :=
    (FiniteMeasure.continuous_integral_boundedContinuousFunction
      (.indicator _ ⟨ultrafilter_isClosed_basic (Iic S), ultrafilter_isOpen_basic _⟩)).congr fun μ =>
      integral_indicator_one (ultrafilter_isOpen_basic _).measurableSet
  obtain ⟨μ, -, hμ⟩ := (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (Ultrafilter L)
    (mass L).toNNReal).inter_iInter_nonempty (fun S : D => {μ | μ.toMeasure.real {u | Iic S.1 ∈ u} = val S.1})
    (fun S => isClosed_eq (cont S) continuous_const) fun s => by
      obtain ⟨μ, hμ⟩ := exists_measure_finset h s top bot
      simp only [top_inf_eq, relVal, inf_bot_eq, val_bot, sub_zero] at hμ
      have total : μ univ = .ofReal (mass L) := by
        rw [← val_top, ← hμ ⟨⊤, top⟩ (by simp), Iic_top, eq_univ_of_forall (s := {u | univ ∈ u}) fun u : Ultrafilter L => univ_mem]
      refine ⟨⟨μ, ⟨by simp [total]⟩⟩, congrArg ENNReal.toNNReal total, mem_iInter₂.2 fun S hS => ?_⟩
      exact (congrArg ENNReal.toReal (hμ S (.inl hS))).trans (ENNReal.toReal_ofReal (val_nonneg _))
  exact ⟨μ, fun S hS => mem_iInter.1 hμ ⟨S, hS⟩⟩

end Stone

theorem exists_jointLaw_of_isDistributive {D : Sublattice L} (h : D.IsDistributive) (bot : ⊥ ∈ D)
    (top : ⊤ ∈ D) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (J : JointLaw L μ),
      ∀ S ∈ D, ∃ A, J.Event S A := by
  borelize (Ultrafilter L)
  obtain ⟨ν, hμ⟩ := exists_measure h bot top
  let μ := ν.toMeasure
  let ev (S : L) : Set (Ultrafilter L) := {u | Iic S ∈ u}
  replace hμ : ∀ S ∈ D, μ.real (ev S) = val S := hμ
  have meas (S) : MeasurableSet (ev S) := (ultrafilter_isOpen_basic _).measurableSet
  have measure (S) (hS : S ∈ D) : μ (ev S) = .ofReal (val S) := by rw [← hμ S hS, ofReal_measureReal]
  have inf (S T) : ev (S ⊓ T) = ev S ∩ ev T := by
    simp only [ev, ← Iic_inter_Iic]; exact Set.ext fun u => inter_mem_iff (f := u.toFilter)
  have sup {S T} (hS : S ∈ D) (hT : T ∈ D) : (ev S ∪ ev T : Set _) =ᵐ[μ] ev (S ⊔ T) := by
    refine ae_eq_of_subset_of_measure_ge ((Monotone.of_map_inf inf).le_map_sup S T) ?_
      ((meas S).union (meas T)).nullMeasurableSet (measure_ne_top _ _)
    have := measureReal_union_add_inter (μ := μ) (s := ev S) (meas T)
    rw [← inf, hμ S hS, hμ T hT, hμ _ (D.inf_mem hS hT), ← val_sup_add_val_inf, add_left_inj] at this
    rw [measure _ (D.sup_mem hS hT), ← this, ofReal_measureReal]
  refine ⟨_, _, μ,
    { Rel S A := S ∈ D ∧ MeasurableSet A ∧ A =ᵐ[μ] ev S
      measurableSet h := h.2.1
      measure_eq h := (measure_congr h.2.2).trans (measure _ h.1)
      bot := ⟨bot, .empty, (ae_eq_empty.2 (by simp [measure _ bot, val_bot])).symm⟩
      top := ⟨top, .univ, .of_eq (eq_univ_of_forall (s := ev ⊤) fun u => univ_mem' (f := u.toFilter) fun _ => mem_Iic.2 le_top).symm⟩
      sup h h' := ⟨D.sup_mem h.1 h'.1, h.2.1.union h'.2.1, (h.2.2.union h'.2.2).trans (sup h.1 h'.1)⟩
      inf h h' := ⟨D.inf_mem h.1 h'.1, h.2.1.inter h'.2.1, inf _ _ ▸ h.2.2.inter h'.2.2⟩ },
    fun S hS => ⟨ev S, .of_rel ⟨hS, meas S, .rfl⟩⟩⟩

theorem exists_jointLaw_of_isFlat {K : Set (RealFiltration L)} (h : IsFlat K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (J : JointLaw L μ) (X : RealFiltration L → Ω → ℝ),
      ∀ x ∈ K, J.Var x (X x) := by
  obtain ⟨D, distrib, -, mem⟩ := h.exists_isDistributive
  obtain ⟨Ω, _, μ, J, hJ⟩ := exists_jointLaw_of_isDistributive distrib
    (by simpa [RealFiltration.step_zero, zero_lt_one.not_ge] using mem 0 h.zero_mem 1)
    (by simpa [RealFiltration.step_zero] using mem 0 h.zero_mem 0)
  choose! X hX using fun x hx => J.exists_var fun a => hJ _ (mem x hx a)
  exact ⟨Ω, _, μ, J, X, hX⟩

theorem exists_isFlat_pair {X : Type*} [CatZeroCone X] (x y : X) : ∃ K, IsFlat K ∧ x ∈ K ∧ y ∈ K := by
  obtain ⟨K, flat, mem⟩ := exists_isFlat_of_norm_sq_le (u := ![x, y]) (s := x ∔ y)
    (fun z => by simpa [inner_comm z] using inner_add_inner_le z x y)
    (by simp [norm_coneAdd_sq, inner_self, inner_comm y x]; linarith)
  exact ⟨K, flat, mem 0, mem 1⟩

theorem JointLaw.Var.map_prodMk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : JointLaw L μ}
    {x y : RealFiltration L} {X Y : Ω → ℝ} (hx : J.Var x X) (hy : J.Var y Y) {ν ν' : Measure ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ a b, val (x.step a ⊓ y.step b) = ν.real (Ici a) * ν'.real (Ici b)) :
    μ.map (fun ω => (X ω, Y ω)) = ν.prod ν' := by
  have span (ν : Measure ℝ) [IsFiniteMeasure ν] : ν.FiniteSpanningSetsIn (range Ici) :=
    ⟨fun n => Ici (-n), fun _ => mem_range_self _, fun _ => measure_lt_top ..,
      iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ h => mem_Ici.2 (neg_le.1 h)⟩
  have gen := (borel_eq_generateFrom_Ici ℝ).symm
  refine (Measure.prod_eq_generateFrom gen gen isPiSystem_Ici isPiSystem_Ici (span ν) (span ν') ?_).symm
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [Measure.map_apply (hx.measurable.prodMk hy.measurable) (measurableSet_Ici.prod measurableSet_Ici)]
  refine ((hx.step a).inf (hy.step b)).measure_eq.trans ?_
  rw [h, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

theorem JointLaw.Var.of_isOpposite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : JointLaw L μ}
    {x y : RealFiltration L} {X Y : Ω → ℝ} (hx : J.Var x X) (hy : J.Var y Y) (h : IsOpposite x y) :
    J.Var y fun ω => -X ω := by
  have sum := hx.coneAdd hy
  rw [h] at sum
  exact hy.congr hx.measurable.neg ((sum.ae_eq .zero).mono fun _ => eq_neg_of_add_eq_zero_right)

theorem exists_jointLaw (x y : RealFiltration L) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (J : JointLaw L μ) (X Y : Ω → ℝ),
      J.Var x X ∧ J.Var y Y := by
  obtain ⟨K, flat, hx, hy⟩ := exists_isFlat_pair x y
  obtain ⟨Ω, _, μ, J, X, h⟩ := exists_jointLaw_of_isFlat flat
  exact ⟨Ω, _, μ, J, _, _, h x hx, h y hy⟩

end FontaineMazurTheory

namespace RealFiltration

variable (x y : RealFiltration L)

theorem dist_truncate_sq_eq_integral_law (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 = ∫ a, max (|a| - R) 0 ^ 2 ∂x.law := by
  obtain ⟨Ω, _, μ, J, X, -, h, -⟩ := FontaineMazurTheory.exists_jointLaw x x
  rw [h.dist_sq_eq (h.truncate R), h.integral_law (by fun_prop)]
  congr 1 with ω
  rw [← sq_abs]
  congr 1
  have := R.coe_nonneg
  grind

theorem norm_integral_law_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} {C : ℝ≥0}
    (hf : LipschitzWith C f) : ‖∫ a, f a ∂x.law - ∫ a, f a ∂y.law‖ ≤ C * (√(mass L) * dist x y) := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := FontaineMazurTheory.exists_jointLaw x y
  have := J.isFiniteMeasure
  have int {X : Ω → ℝ} (h : Integrable X μ) : Integrable (fun ω => f (X ω)) μ :=
    ((h.norm.const_mul C).fun_add (integrable_const ‖f 0‖)).mono' (hf.continuous.comp_aestronglyMeasurable h.1) <|
      .of_forall fun ω => by simpa using (norm_sub_norm_le ..).trans (hf.norm_sub_le (X ω) 0)
  rw [hx.integral_law hf.continuous.stronglyMeasurable, hy.integral_law hf.continuous.stronglyMeasurable,
    ← integral_sub (int hx.integrable) (int hy.integrable)]
  refine (norm_integral_le_of_norm_le ((hx.integrable.sub hy.integrable).norm.const_mul C)
    (.of_forall fun ω => hf.norm_sub_le ..)).trans ?_
  rw [integral_const_mul]
  gcongr
  have := inner_sub_inner_le (const 1) (x ⊔ y) (x ⊓ y)
  rw [inner_comm, inner_comm (const 1), inner_const_right, inner_const_right, norm_const, dist_comm,
    IsSortingLattice.dist_inf_sup, one_mul, one_mul, (hx.sup hy).mean_eq, (hx.inf hy).mean_eq,
    ← integral_sub (hx.sup hy).integrable (hx.inf hy).integrable] at this
  simpa [max_sub_min_eq_abs'] using this

theorem law_of_isOpposite (h : IsOpposite x y) : y.law = x.law.map (fun a : ℝ => -a) := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := FontaineMazurTheory.exists_jointLaw x y
  rw [(hx.of_isOpposite hy h).law_eq, hx.law_eq, Measure.map_map measurable_neg hx.measurable]; rfl

theorem isCompl_step_of_isOpposite (h : IsOpposite x y) {a : ℝ} (ha : x.law {a} = 0) :
    IsCompl (x.step a) (y.step (-a)) := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := FontaineMazurTheory.exists_jointLaw x y
  have opp := (hx.of_isOpposite hy h).step (-a)
  rw [hx.law_eq, Measure.map_apply hx.measurable (.singleton a)] at ha
  refine .of_le ((((hx.step a).inf opp).le_iff .bot).2 (ae_le_set.2 (measure_mono_null ?_ ha)))
    (FontaineMazurTheory.JointLaw.Event.top.le ((hx.step a).sup opp) ?_) <;> grind

theorem law_coneAdd_of_independent {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ a b, val (x.step a ⊓ y.step b) = ν.real (Ici a) * ν'.real (Ici b)) :
    (x ∔ y).law = ν.conv ν' := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := FontaineMazurTheory.exists_jointLaw x y
  rw [(hx.coneAdd hy).law_eq, Measure.conv, ← hx.map_prodMk hy h,
    Measure.map_map (by fun_prop) (hx.measurable.prodMk hy.measurable)]; rfl

end RealFiltration
