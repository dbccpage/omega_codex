import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Kakutani

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Deeper

variable {Λ : DepthSpace} {E : Bundle Λ} {x y : RealFiltration E.Sub} {δ δ' : Λ} {R : ℝ}

theorem tendsto_defect (hy : y.IsBounded R) (hx : x.IsBounded R) (hR : 0 ≤ R) {d : ℕ → Λ} (hd : ∀ n, 0 ≤ d n) (hδ : 0 ≤ δ)
    (lim : Tendsto d atTop (𝓝 δ)) : Tendsto (fun n => defect (d n) y x) atTop (𝓝 (defect δ y x)) := by
  have le {δ δ' : Λ} (h : 0 ≤ δ) (h' : 0 ≤ δ') : relVal (filtLat δ x) (filtLat δ' x) ≤ R * size |δ - δ'| * E.dim := by
    have : (0 : Λ) +ᵥ filtLat δ' x ≤ R • |δ - δ'| +ᵥ filtLat δ' x := by gcongr; exact smul_nonneg hR (abs_nonneg _)
    rw [zero_vadd] at this
    refine (relVal_mono (filtLat_le_vadd_filtLat h h' hx hR) le_rfl).trans ?_
    rw [relVal_of_ge this]; simp
  have size' : Continuous (size : Λ → ℝ) := by fun_prop
  have cont : Continuous fun d : Λ => R * (R * size |d - δ| * E.dim + R * size |δ - d| * E.dim) := by
    simp only [abs]; fun_prop
  refine (((size'.tendsto δ).comp lim).mul_const _).sub <| tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ((cont.tendsto' δ 0 (by simp)).comp lim)
  grw [pairing_eq_lovasz_vol (hd n) hx, pairing_eq_lovasz_vol hδ hx, Real.dist_eq, abs_lovasz_vol_sub_le hy hR,
    dist_eq_relVal_add_relVal, le (hd n) hδ, le hδ (hd n)]
  rfl

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (c : Chart Λ μ) {w φ : X → ℝ}

theorem integrable_mul (hw : Integrable w μ) (m : Measurable φ) (mem : ∀ v, φ v ∈ Icc (0 : ℝ) 1) :
    Integrable (fun v => φ v * w v) μ :=
  hw.bdd_mul (c := 1) m.aestronglyMeasurable (.of_forall fun v => (Real.norm_of_nonneg (mem v).1).trans_le (mem v).2)

theorem defect_simple_le (φ : SimpleFunc X unitInterval) (hw : Integrable w μ) (nonneg : 0 ≤ w) :
    defect (c fun v => φ v * w v) y x ≤ defect (c w) y x := by
  induction φ using SimpleFunc.induction' generalizing w with
  | const a =>
    have h := c.nonneg hw nonneg
    refine le_trans ?_ (mul_le_of_le_one_left (defect_nonneg h y x) a.2.2)
    have := mul_pairing_le_pairing_smul h y x a.2.1 a.2.2
    simp [c.fun_const_mul _ hw, defect]; linarith
  | @pcw f g s hs hf hg =>
    have split {w} (hw : Integrable w μ) (nonneg : 0 ≤ w) :
        defect (c w) y x = defect (c (s.indicator w)) y x + defect (c (sᶜ.indicator w)) y x := by
      rw [← c.indicator_add_compl hw hs]
      simp [defect, pairing_add_depth (c.inf_eq_zero (hw.indicator hs) (hw.indicator hs.compl)
        (indicator_inf_indicator_eq_zero nonneg nonneg disjoint_compl_right))]
      ring
    rw [split hw nonneg, split (integrable_mul hw (SimpleFunc.measurable _).subtype_val fun _ => Subtype.prop _)
      fun v => mul_nonneg (unitInterval.nonneg _) (nonneg v)]
    convert add_le_add (hf (hw.indicator hs) (indicator_nonneg fun v _ => nonneg v))
      (hg (hw.indicator hs.compl) (indicator_nonneg fun v _ => nonneg v)) using 3 <;>
    congr 1 <;> ext v <;> by_cases m : v ∈ s <;> simp [m]

theorem defect_mono (hδ : 0 ≤ δ) (le : δ ≤ δ') (y x : RealFiltration E.Sub) : defect δ y x ≤ defect δ' y x := by
  refine le_of_tendsto_of_tendsto' (Pairing.tendsto_defect y.tendsto_truncate x.tendsto_truncate hδ)
    (Pairing.tendsto_defect y.tendsto_truncate x.tendsto_truncate (hδ.trans le)) fun R => ?_
  obtain ⟨X, _, μ, c, _, rfl, all⟩ := Depth.exists_chart (hδ.trans le)
  obtain ⟨f, m, mem, rfl⟩ := all 0 1 δ (by simpa) (by simpa)
  obtain ⟨φ, lim⟩ : StronglyMeasurable fun v => (⟨f v, mem v⟩ : unitInterval) := m.subtype_mk.stronglyMeasurable
  have one : Integrable (1 : X → ℝ) μ := integrable_const 1
  have int n := integrable_mul one (φ n).measurable.subtype_val fun v => (φ n v).2
  refine le_of_tendsto' (tendsto_defect (y.isBounded_truncate R) (x.isBounded_truncate R) R.2
    (fun n => c.nonneg (int n) fun v => mul_nonneg (φ n v).2.1 zero_le_one) hδ ?_)
    fun n => defect_simple_le c (φ n) one zero_le_one
  exact c.tendsto_of_dominated (.of_forall fun n => (int n).1) (by simpa using integrable_mul one m mem) one
    (.of_forall fun n => .of_forall fun v => by simpa [abs_of_nonneg (φ n v).2.1] using (φ n v).2.2)
    (.of_forall fun v => by simpa using tendsto_subtype_rng.1 (lim v))

end FontaineMazurTheory.Local.Deeper
