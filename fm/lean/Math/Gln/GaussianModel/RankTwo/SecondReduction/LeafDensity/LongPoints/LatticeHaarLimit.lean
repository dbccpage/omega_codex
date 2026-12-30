import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.TranslateLaws

noncomputable section
namespace RankTwoForms.Integers.Dense
open Lattices Filter Topology MeasureTheory ProbabilityTheory Set
variable {W R : ℝ} {e : G → ℝ}

def longPoints : Filter G where
  sets := {s | ∃ t ⊇ sᶜ, MeasurableSet t ∧ ∀ k : FldInt, Tendsto (fun R => (boxLaw 0 R 1).real ((· * slide (k : Adele)) ⁻¹' t)) atTop (𝓝 0)}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨t, l, h⟩ k => ⟨t, (compl_subset_compl.2 k).trans l, h⟩
  inter_sets := fun ⟨t, l, m, h⟩ ⟨t', l', m', h'⟩ => ⟨t ∪ t', compl_inter .. ▸ union_subset_union l l', m.union m', fun k =>
    squeeze_zero (fun _ => measureReal_nonneg) (fun _ => preimage_union ▸ measureReal_union_le ..) (by simpa using (h k).add (h' k))⟩

structure Null (e : G → ℝ) : Prop where
  measurable : Measurable e
  mem (g) : e g ∈ Icc 0 1
  tendsto (k : FldInt) : Tendsto (fun R => ∫ g, e (g * slide (k : Adele)) ∂boxLaw 0 R 1) atTop (𝓝 0)

theorem Null.integrable (h : Null e) (μ : Measure G) [IsFiniteMeasure μ] : Integrable e μ := .of_mem_Icc 0 1 h.measurable.aemeasurable (.of_forall h.mem)

theorem exists_null {P : G → ℝ → Prop} (mono : ∀ g, Monotone (P g)) (top : ∀ g, P g 1) (h : ∀ ε > 0, ∀ᶠ g in longPoints, P g ε) :
    ∃ e, Null e ∧ ∀ g, ∀ ε > e g, P g ε := by
  classical
  choose t l m h using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  let u g (n : ℕ) : ℝ := if g ∈ t n then 1 else 1 / (n + 1)
  have z g n : 0 ≤ u g n := by positivity
  have le g n : iInf (u g) ≤ u g n := ciInf_le ⟨0, forall_mem_range.2 (z g)⟩ n
  have z g : 0 ≤ iInf (u g) := le_ciInf (z g)
  refine ⟨fun g => iInf (u g), ⟨.iInf fun n => .ite (m n) measurable_const measurable_const, fun g => ⟨z g, by simpa [u] using le g 0⟩, fun j =>
    tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (integral_nonneg fun _ => z _), fun ε o => ?_⟩⟩, fun g ε k => ?_⟩
  · obtain ⟨n, k⟩ := exists_nat_one_div_lt o
    filter_upwards [(h n j).eventually_lt_const (sub_pos.2 k), eventually_gt_atTop 0] with R k r
    have := isProbability_box (c := 0) r one_pos
    have m := measurable_mul_const (slide (j : Adele)) (m n)
    have i : Integrable (indicator _ (1 : G → ℝ)) (boxLaw 0 R 1) := (integrable_const 1).indicator m
    refine (integral_mono_of_nonneg (.of_forall fun _ => z _) (i.add (integrable_const (1 / (n + 1) : ℝ))) (.of_forall fun g => (le _ n).trans ?_)).trans_lt ?_
    · by_cases k : g * slide (j : Adele) ∈ t n <;> simp [u, k]; positivity
    · rw [integral_add' i (integrable_const _), integral_indicator_one m]; simpa [lt_sub_iff_add_lt] using k
  · obtain ⟨n, k⟩ := exists_lt_of_ciInf_lt k
    refine mono g k.le ?_
    simp only [u]; split; exacts [top g, not_not.1 (mt (@l n g) ‹_›)]

theorem tendsto_markAt (T : ℝ) : Tendsto (fun R => (boxLaw 0 R W).real {g | ∃ v, markAt (mark g) v < T}) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun R => axesConst * (max T 1 / R)) (.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using (tendsto_id.const_div_atTop (max T 1)).const_mul axesConst)
  filter_upwards [eventually_gt_atTop 0] with R r
  refine le_trans (measureReal_mono fun g ⟨v, h⟩ => ?_) (boxLaw_axes r)
  exact ⟨0, v, (div_mul_cancel₀ (max T 1) r.ne').symm ▸ le_max_of_le_left ((le_markAt (mark g) 0 v).trans h.le)⟩

theorem tendsto_mark (_ : 0 < W) (T : ℝ) : Tendsto (fun R => (boxLaw 0 R W).real {g | markLen (mark g) < T}) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono fun g h => by simpa using mt le_markLen (not_le.2 h)) (tendsto_markAt (W := W) T)

theorem boxLaw_angle (r : 0 < R) {S : Set Adele} (m : MeasurableSet S) : boxLaw 0 R W (angle ⁻¹' S) = volume[|Adele.cell W] S := by
  have := isProbability_markBall (c := 0) r
  rw [boxLaw_eq, Measure.map_apply measurable_horo (continuous_angle.measurable m)]
  refine (measure_congr (t := univ ×ˢ S) ?_).trans (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem (μ := volume) (s := markBall 0 R) measurableSet_markBall)] with z h
  exact propext (show angle (horo _ _) ∈ S ↔ z ∈ univ ×ˢ S by simp [angle_horo h.1])

theorem tendsto_short (θ : Adele) (T : ℝ) : Tendsto (fun R => (boxLaw 0 R W).real {g | markLen (mark (g * slide θ * quarter)) < T}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le measureReal_nonneg, fun ε o => ?_⟩
  have m (δ : ℝ) : MeasurableSet {x : Adele | ∃ v, ‖(auxMu * (x + θ)).1 v‖ < δ} := measurableSet_setOfPred.2 (by fun_prop)
  have t := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := volume[|Adele.cell W]) (𝓝[>] 0) .empty m <| by
    refine cond_absolutelyContinuous.ae_le ?_
    have n (v) : ∀ᵐ x : Arch, x v ≠ 0 := measure_eq_zero_iff_ae_notMem.1 <|
      Measure.addHaar_submodule volume (ArchOf.eval v).toLinearMap.ker fun e => by simpa using e.ge (Submodule.mem_top (x := 1))
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp (measurePreserving_add_right volume θ).quasiMeasurePreserving).ae
      (ae_all_iff.2 fun v => n v)] with x h
    filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun v => eventually_le_nhds (show 0 < ‖(auxMu * (x + θ)).1 v‖ by simpa [toArch_apply] using h v))] with δ h
    simpa using h
  obtain ⟨δ, k, d : 0 < δ⟩ := ((t.eventually_lt_const (u := .ofReal ε) (by simpa)).and eventually_mem_nhdsWithin).exists
  filter_upwards [(tendsto_markAt (W := W) (2 * T / δ)).eventually_lt_const (sub_pos.2 (ENNReal.toReal_lt_of_lt_ofReal k)), eventually_gt_atTop 0] with R k r
  rw [← boxLaw_angle r (m δ), lt_sub_iff_add_lt] at k
  refine ((measureReal_mono fun g h => ?_).trans (measureReal_union_le ..)).trans_lt k
  obtain ⟨v, h⟩ := not_forall.1 (mt le_markLen (not_le.2 h))
  have a := Columns.angle_mul_le (g * slide θ) v
  rw [angle_mul_slide, mark_mul_slide] at a
  refine (le_or_gt δ _).imp (fun l => ⟨v, (lt_div_iff₀' d).2 ?_⟩) (⟨v, ·⟩)
  nlinarith [markAt_nonneg (mark g) v]

theorem tendsto_lattice (b : G) {A : Set Lattices.Lat} (m : MeasurableSet A) :
    Tendsto (fun R => (boxLaw 0 R 1).real {g | ↑(g * b) ∈ A}) atTop (𝓝 (volume.real A)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => (random_lattice b e).mono fun R h => by
    have := h.set m
    rwa [map_measureReal_apply (by fun_prop) (measurable_mk m)] at this

end RankTwoForms.Integers.Dense
