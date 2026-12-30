import Mathlib

namespace GaussianFoundations.Galois.Normal
open Filter Topology Set Metric MeasureTheory
variable {T : Type*} [MetricSpace T] [m : MeasurableSpace T] {μ : Measure T} {U V : Set T}

structure Cell (μ : Measure T) (V : Set T) : Prop where
  measurable : MeasurableSet V
  null : μ (frontier V) = 0

namespace Cell

theorem empty : Cell μ ∅ := ⟨.empty, by simp⟩
theorem compl (h : Cell μ V) : Cell μ Vᶜ := ⟨h.1.compl, by simpa using h.2⟩
theorem inter (h : Cell μ U) (k : Cell μ V) : Cell μ (U ∩ V) := ⟨h.1.inter k.1, null_frontier_inter h.2 k.2⟩
theorem union (h : Cell μ U) (k : Cell μ V) : Cell μ (U ∪ V) := by simpa [compl_inter] using (h.compl.inter k.compl).compl

variable [BorelSpace T]

theorem mul [Group T] [IsTopologicalGroup T] [μ.IsMulRightInvariant] (h : Cell μ V) (g : T) : Cell μ ((· * g) ⁻¹' V) :=
  ⟨measurable_mul_const g h.1, measure_mono_null ((continuous_mul_const g).frontier_preimage_subset V) (by simpa using h.2)⟩

variable [IsFiniteMeasure μ]

theorem tendsto (h : Cell μ V) : Tendsto (fun δ => μ.real (cthickening δ V)) (𝓝 0) (𝓝 (μ.real V)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ V)).comp <|
    measure_closure_of_null_frontier h.2 ▸ tendsto_measure_cthickening ⟨1, one_pos, measure_ne_top _ _⟩

end Cell

variable [BorelSpace T] (μ) [IsFiniteMeasure μ]

theorem exists_cell {t : T} (h : U ∈ 𝓝 t) : ∃ V ⊆ U, t ∈ V ∧ IsOpen V ∧ Cell μ V := by
  obtain ⟨ε, p, l⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening μ {t} p
  exact ⟨ball t r, (ball_subset_ball m.2.le).trans l, mem_ball_self m.1, isOpen_ball, measurableSet_ball, by simpa using z⟩

theorem generateFrom_cell [SecondCountableTopology T] : m = .generateFrom {V | Cell μ V} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ => Cell.measurable)
  have b := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := {V | IsOpen V ∧ Cell μ V}) (fun _ h => h.1) fun _ _ h o =>
    (exists_cell μ (o.mem_nhds h)).imp fun _ h => ⟨h.2.2, h.2.1, h.1⟩
  exact (BorelSpace.measurable_eq.trans b.borel_eq_generateFrom).trans_le (MeasurableSpace.generateFrom_mono fun _ h => h.2)

end GaussianFoundations.Galois.Normal
