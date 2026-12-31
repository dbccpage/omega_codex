import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Basic
import Gln.ForMathlib.CatZeroCone.FiniteSum

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace
open scoped symmDiff

namespace FontaineMazurTheory

variable {L Ω : Type*} [CompleteMetricLattice L] [MeasurableSpace Ω] {μ : Measure Ω}

variable (L μ) in
structure JointLaw where
  Rel : L → Set Ω → Prop
  measurableSet : ∀ {S A}, Rel S A → MeasurableSet A
  measure_eq : ∀ {S A}, Rel S A → μ A = .ofReal (val S)
  bot : Rel ⊥ ∅
  top : Rel ⊤ univ
  sup : ∀ {S A T B}, Rel S A → Rel T B → Rel (S ⊔ T) (A ∪ B)
  inf : ∀ {S A T B}, Rel S A → Rel T B → Rel (S ⊓ T) (A ∩ B)

namespace JointLaw

structure Event (J : JointLaw L μ) (S : L) (A : Set Ω) : Prop where
  measurableSet : MeasurableSet A
  approx : ∀ ε > (0 : ℝ), ∃ T B, J.Rel T B ∧ dist S T + μ.real (A ∆ B) ≤ ε

structure Var (J : JointLaw L μ) (x : RealFiltration L) (X : Ω → ℝ) : Prop where
  step : ∀ a, J.Event (x.step a) {ω | a ≤ X ω}

theorem isFiniteMeasure (J : JointLaw L μ) : IsFiniteMeasure μ := ⟨by simp [J.measure_eq J.top]⟩

theorem isProbabilityMeasure (J : JointLaw L μ) (h : mass L = 1) : IsProbabilityMeasure μ :=
  ⟨by simp [J.measure_eq J.top, val_top, h]⟩

variable {J : JointLaw L μ} {S T : L} {A B : Set Ω} {x y : RealFiltration L} {X Y : Ω → ℝ}

namespace Event

theorem of_rel (h : J.Rel S A) : J.Event S A :=
  ⟨J.measurableSet h, fun _ pos => ⟨S, A, h, by simpa using pos.le⟩⟩

theorem bot : J.Event ⊥ ∅ := of_rel J.bot

theorem top : J.Event ⊤ univ := of_rel J.top

theorem val_eq (h : J.Event S A) : val S = μ.real A := by
  have := J.isFiniteMeasure
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨T, B, hT, le⟩ := h.approx ε pos
  have e : μ.real B = val T := by simp [Measure.real, J.measure_eq hT, val_nonneg]
  have := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) h.1.nullMeasurableSet
    (J.measurableSet hT).nullMeasurableSet
  rw [e] at this
  exact (dist_triangle_right _ _ (val T)).trans ((add_le_add (abs_val_sub_val_le S T) this).trans le)

theorem measure_eq (h : J.Event S A) : μ A = .ofReal (val S) := by
  have := J.isFiniteMeasure
  rw [h.val_eq, ofReal_measureReal]

theorem of_approx (hA : MeasurableSet A)
    (h : ∀ ε > (0 : ℝ), ∃ T B, J.Event T B ∧ dist S T + μ.real (A ∆ B) ≤ ε) : J.Event S A := by
  have := J.isFiniteMeasure
  refine ⟨hA, fun ε pos => ?_⟩
  obtain ⟨T, B, hT, le⟩ := h _ (half_pos pos)
  obtain ⟨U, C, hU, le'⟩ := hT.approx _ (half_pos pos)
  exact ⟨U, C, hU, by linarith [dist_triangle S T U, measureReal_symmDiff_le (μ := μ) (s := A) (t := B) C]⟩

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → L} {B : ι → Set Ω} (hA : MeasurableSet A)
    (h : ∀ i, J.Event (T i) (B i)) (nested : ∀ i, B i ⊆ A ∨ A ⊆ B i) (lim : Tendsto T l (𝓝 S))
    (lim' : Tendsto (fun i => μ (B i)) l (𝓝 (μ A))) : J.Event S A := by
  have := J.isFiniteMeasure
  refine of_approx hA fun ε pos => ?_
  have real : Tendsto (fun i => μ.real (B i)) l (𝓝 (μ.real A)) := (ENNReal.tendsto_toReal (by simp)).comp lim'
  obtain ⟨i, h₁, h₂⟩ :=
    ((Metric.tendsto_nhds.1 lim _ (half_pos pos)).and (Metric.tendsto_nhds.1 real _ (half_pos pos))).exists
  obtain ⟨h₂, h₃⟩ := abs_lt.1 h₂
  refine ⟨_, _, h i, ?_⟩
  rw [dist_comm]
  obtain le | le := nested i
  · rw [symmDiff_of_ge le, measureReal_sdiff le (h i).1]; linarith
  · rw [symmDiff_of_le le, measureReal_sdiff le hA]; linarith

theorem sup_and_inf (h : J.Event S A) (h' : J.Event T B) :
    J.Event (S ⊔ T) (A ∪ B) ∧ J.Event (S ⊓ T) (A ∩ B) := by
  have := J.isFiniteMeasure
  refine ⟨⟨h.1.union h'.1, fun ε pos => ?_⟩, ⟨h.1.inter h'.1, fun ε pos => ?_⟩⟩
  all_goals
    obtain ⟨S', A', hS, le⟩ := h.approx _ (half_pos pos)
    obtain ⟨T', B', hT, le'⟩ := h'.approx _ (half_pos pos)
    have key (C) (h : C ⊆ A ∆ A' ∪ B ∆ B') := (measureReal_mono (μ := μ) h).trans (measureReal_union_le ..)
  · exact ⟨_, _, J.sup hS hT, by linarith [dist_sup_sup_le_add S S' T T', key ((A ∪ B) ∆ (A' ∪ B')) (by grind)]⟩
  · exact ⟨_, _, J.inf hS hT, by linarith [dist_inf_inf_le_add S S' T T', key ((A ∩ B) ∆ (A' ∩ B')) (by grind)]⟩

theorem of_iff (h : J.Event S A) (e : ∀ ω, ω ∈ A ↔ ω ∈ B) : J.Event S B := Set.ext e ▸ h

theorem congr (h : J.Event S A) (hB : MeasurableSet B) (e : A =ᵐ[μ] B) : J.Event S B :=
  of_approx hB fun ε pos => ⟨S, A, h, by simpa [Measure.real, measure_symmDiff_eq_zero_iff.2 e.symm] using pos.le⟩

theorem sup (h : J.Event S A) (h' : J.Event T B) : J.Event (S ⊔ T) (A ∪ B) := (h.sup_and_inf h').1

theorem inf (h : J.Event S A) (h' : J.Event T B) : J.Event (S ⊓ T) (A ∩ B) := (h.sup_and_inf h').2

theorem relVal_eq (h : J.Event S A) (h' : J.Event T B) : relVal S T = μ.real (A \ B) := by
  have := J.isFiniteMeasure
  rw [relVal, h.val_eq, (h.inf h').val_eq, ← measureReal_inter_add_sdiff (s := A) h'.1, add_sub_cancel_left]

theorem dist_eq (h : J.Event S A) (h' : J.Event T B) : dist S T = μ.real (A ∆ B) := by
  have := J.isFiniteMeasure
  rw [dist_eq_relVal_add_relVal, h.relVal_eq h', h'.relVal_eq h, measureReal_symmDiff_eq h.1 h'.1]

theorem le_iff (h : J.Event S A) (h' : J.Event T B) : S ≤ T ↔ A ≤ᵐ[μ] B := by
  have := J.isFiniteMeasure
  rw [← relVal_eq_zero_iff, h.relVal_eq h', measureReal_eq_zero_iff, ae_le_set]

theorem le (h : J.Event S A) (h' : J.Event T B) (le : A ⊆ B) : S ≤ T := (h.le_iff h').2 (.of_forall le)

theorem ae_eq (h : J.Event S A) (h' : J.Event S B) : A =ᵐ[μ] B :=
  ((h.le_iff h').1 le_rfl).antisymm ((h'.le_iff h).1 le_rfl)

theorem unique (h : J.Event S A) (h' : J.Event T A) : S = T := (h.le h' .rfl).antisymm (h'.le h .rfl)

theorem finsetSup {ι : Type*} {s : Finset ι} {S : ι → L} {A : ι → Set Ω} (h : ∀ i ∈ s, J.Event (S i) (A i)) :
    J.Event (s.sup S) (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using bot
  | insert i s _ ih => simpa using (h i (by simp)).sup (ih fun j hj => h j (by simp [hj]))

theorem finsetInf {ι : Type*} {s : Finset ι} {S : ι → L} {A : ι → Set Ω} (h : ∀ i ∈ s, J.Event (S i) (A i)) :
    J.Event (s.inf S) (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using top
  | insert i s _ ih => simpa using (h i (by simp)).inf (ih fun j hj => h j (by simp [hj]))

protected theorem iSup {ι : Sort*} [Countable ι] {S : ι → L} {A : ι → Set Ω} (h : ∀ i, J.Event (S i) (A i)) :
    J.Event (⨆ i, S i) (⋃ i, A i) := by
  refine of_tendsto (l := atTop) (.iUnion fun i => (h i).1)
    (fun s : Finset (PLift ι) => finsetSup (s := s) fun i _ => h i.down)
    (fun s => .inl (iUnion₂_subset fun i _ => subset_iUnion A _)) ?_ ?_
  · rw [iSup_eq_iSup_finset']
    simp only [← Finset.sup_eq_iSup]
    exact tendsto_atTop_iSup fun _ _ => Finset.sup_mono
  · rw [iUnion_eq_iUnion_finset' A]
    exact tendsto_measure_iUnion_atTop fun _ _ le => biUnion_subset_biUnion_left le

protected theorem iInf {ι : Sort*} [Countable ι] {S : ι → L} {A : ι → Set Ω} (h : ∀ i, J.Event (S i) (A i)) :
    J.Event (⨅ i, S i) (⋂ i, A i) := by
  have := J.isFiniteMeasure
  have fin (s : Finset (PLift ι)) := finsetInf (s := s) fun i _ => h i.down
  refine of_tendsto (l := atTop) (.iInter fun i => (h i).1) fin
    (fun s => .inr (subset_iInter₂ fun i _ => iInter_subset A _)) ?_ ?_
  · rw [iInf_eq_iInf_finset']
    simp only [← Finset.inf_eq_iInf]
    exact tendsto_atTop_iInf fun _ _ => Finset.inf_mono
  · rw [iInter_eq_iInter_finset' A]
    exact tendsto_measure_iInter_atTop (fun s => (fin s).1.nullMeasurableSet)
      (fun _ _ le => biInter_subset_biInter_left le) ⟨∅, measure_ne_top _ _⟩

theorem indicator (h : J.Event S A) : J.Var (.indicator S) (A.indicator 1) := by
  refine ⟨fun a => ?_⟩
  rw [RealFiltration.step_indicator]
  split_ifs <;> [apply top.of_iff; apply h.of_iff; apply bot.of_iff] <;> intro ω <;>
    by_cases m : ω ∈ A <;> simp [m] <;> linarith

end Event

namespace Var

theorem measurable (h : J.Var x X) : Measurable X := measurable_of_Ici fun a => (h.step a).1

theorem congr (h : J.Var x X) (hY : Measurable Y) (e : X =ᵐ[μ] Y) : J.Var x Y :=
  ⟨fun a => (h.step a).congr (hY measurableSet_Ici) (e.fun_comp (a ≤ ·))⟩

theorem ae_eq (h : J.Var x X) (h' : J.Var x Y) : X =ᵐ[μ] Y := by
  filter_upwards [ae_all_iff.2 fun q : ℚ => ((h.step q).ae_eq (h'.step q)).mem_iff] with ω e
  exact le_antisymm (le_of_forall_rat_lt_imp_le fun q lt => (e q).1 lt.le)
    (le_of_forall_rat_lt_imp_le fun q lt => (e q).2 lt.le)

theorem unique (h : J.Var x X) (h' : J.Var y X) : x = y := RealFiltration.ext fun a => (h.step a).unique (h'.step a)

theorem law_eq (h : J.Var x X) : x.law = μ.map X :=
  x.law_eq fun a => (Measure.map_apply h.measurable measurableSet_Ici).trans (h.step a).measure_eq

theorem const (c : ℝ) : J.Var (.const c) fun _ => c :=
  ⟨fun a => by by_cases h : a ≤ c <;> simp [RealFiltration.step_const, h, Event.top, Event.bot]⟩

theorem zero : J.Var 0 fun _ => 0 := RealFiltration.const_zero (L := L) ▸ const 0

theorem translate (h : J.Var x X) (c : ℝ) : J.Var (x.translate c) fun ω => X ω + c :=
  ⟨fun a => (h.step (a - c)).of_iff (by simp)⟩

theorem smul (h : J.Var x X) (c : ℝ≥0) : J.Var (c • x) fun ω => c * X ω := by
  obtain rfl | ne := eq_or_ne c 0
  · simpa [RealFiltration.zero_smul] using zero
  exact ⟨fun a => RealFiltration.step_smul ne x a ▸ (h.step _).of_iff fun ω => div_le_iff₀' (a := X ω) (by positivity)⟩

theorem sup (h : J.Var x X) (h' : J.Var y Y) : J.Var (x ⊔ y) fun ω => max (X ω) (Y ω) :=
  ⟨fun a => ((h.step a).sup (h'.step a)).of_iff (by simp)⟩

theorem inf (h : J.Var x X) (h' : J.Var y Y) : J.Var (x ⊓ y) fun ω => min (X ω) (Y ω) :=
  ⟨fun a => ((h.step a).inf (h'.step a)).of_iff (by simp)⟩

theorem truncate (h : J.Var x X) (R : ℝ≥0) : J.Var (x.truncate R) fun ω => max (min (X ω) R) (-R) :=
  (h.inf (const _)).sup (const _)

theorem coneAdd (h : J.Var x X) (h' : J.Var y Y) : J.Var (x ∔ y) fun ω => X ω + Y ω := by
  refine ⟨fun c => ?_⟩
  have V : J.Event (⨅ q : ℚ, x.step q ⊔ y.step (c - q)) {ω | c ≤ X ω + Y ω} := by
    refine (Event.iInf fun q : ℚ => (h.step q).sup (h'.step (c - q))).of_iff fun ω => ?_
    simp only [mem_iInter, mem_union, mem_ofPred_eq]
    refine ⟨fun all => le_of_not_gt fun lt => ?_, by grind⟩
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (lt_sub_iff_add_lt.2 lt)
    cases all q <;> linarith
  convert V
  refine le_antisymm (le_iInf fun q => by simpa using x.step_coneAdd_le_sup y q (c - q))
    (le_trans (le_iInf₂ fun b (lt : b < c) => ?_) ((x ∔ y).iInf_le_step c))
  refine (V.le (Event.iSup fun q : ℚ => (h.step q).inf (h'.step (b - q))) fun ω (le : c ≤ _) => ?_).trans
    (iSup_le fun q => by simpa using x.step_inf_step_le_step_coneAdd y q (b - q))
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b - Y ω < X ω by linarith)
  exact mem_iUnion.2 ⟨q, h₂.le, show _ ≤ Y ω by linarith⟩

theorem coneSum {ι : Type*} {s : Finset ι} {x : ι → RealFiltration L} {X : ι → Ω → ℝ}
    (h : ∀ i ∈ s, J.Var (x i) (X i)) : J.Var (coneSum s x) fun ω => ∑ i ∈ s, X i ω :=
  coneSum_induction_on (P := fun t z => J.Var z fun ω => ∑ i ∈ t, X i ω) s zero fun i hi t _ z hz => by
    simpa only [Finset.sum_cons] using (h i hi).coneAdd hz

theorem memLp (h : J.Var x X) : MemLp X 2 μ := (h.law_eq ▸ x.memLp_law).comp_of_map h.measurable.aemeasurable

theorem integrable (h : J.Var x X) : Integrable X μ :=
  have := J.isFiniteMeasure
  h.memLp.integrable one_le_two

theorem integrable_mul (h : J.Var x X) (h' : J.Var y Y) : Integrable (fun ω => X ω * Y ω) μ :=
  h.memLp.integrable_mul h'.memLp

theorem integral_law {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : J.Var x X) {f : ℝ → V}
    (hf : StronglyMeasurable f) : ∫ a, f a ∂x.law = ∫ ω, f (X ω) ∂μ := by
  rw [h.law_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

theorem mean_eq (h : J.Var x X) : x.mean = ∫ ω, X ω ∂μ := by
  rw [← x.integral_law, h.integral_law (by fun_prop)]

theorem norm_sq_eq (h : J.Var x X) : ‖x‖ ^ 2 = ∫ ω, X ω ^ 2 ∂μ := by
  rw [← x.integral_sq_law, h.integral_law (by fun_prop)]

theorem inner_eq (h : J.Var x X) (h' : J.Var y Y) : ⟪x, y⟫ = ∫ ω, X ω * Y ω ∂μ := by
  have e := (h.coneAdd h').norm_sq_eq
  simp only [add_sq', mul_assoc] at e
  rw [integral_add (h.memLp.integrable_sq.fun_add h'.memLp.integrable_sq) ((h.integrable_mul h').const_mul 2),
    integral_add h.memLp.integrable_sq h'.memLp.integrable_sq, integral_const_mul, norm_coneAdd_sq,
    h.norm_sq_eq, h'.norm_sq_eq] at e
  linarith

theorem dist_sq_eq (h : J.Var x X) (h' : J.Var y Y) : dist x y ^ 2 = ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
  simp only [sub_sq', mul_assoc]
  rw [integral_sub (h.memLp.integrable_sq.fun_add h'.memLp.integrable_sq) ((h.integrable_mul h').const_mul 2),
    integral_add h.memLp.integrable_sq h'.memLp.integrable_sq, integral_const_mul, EuclideanCone.dist_sq_eq,
    h.norm_sq_eq, h'.norm_sq_eq, h.inner_eq h']

end Var

end JointLaw

end FontaineMazurTheory
