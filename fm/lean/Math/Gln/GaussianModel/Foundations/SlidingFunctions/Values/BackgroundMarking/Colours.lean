import Gln.GaussianModel.Foundations.SlidingFunctions.Values.NearlyAllPoints

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open Filter Topology MeasureTheory Set Metric
open scoped ENNReal
variable {Y Y' : Flow} {ν G : ℝ}

theorem integral_preimage_pos_eq_mul_integral_band {f : Y → ℝ} (m : Measurable f) (b : ∀ z, f z ∈ Icc 0 1) (i : ∀ z t, f (z * Y.real t) = f z) {I : Set ℝ} (s : MeasurableSet I) :
    ∫ z in Y.pos ⁻¹' I, f z = volume.real I * ∫ z in unitBand Y 0, f z := by
  let μ := (volume.withDensity fun z => .ofReal (f z)).map Y.pos
  have e {I} (s : MeasurableSet I) : μ I = ∫⁻ z in Y.pos ⁻¹' I, .ofReal (f z) := by
    rw [Measure.map_apply Y.measurable_pos s, withDensity_apply _ (Y.measurable_pos s)]
  have : SigmaFinite μ := Measure.sigmaFinite_of_le volume <| Measure.le_iff.2 fun I s => by
    rw [e s, ← Y.volume_preimage_pos s, ← setLIntegral_one]; exact lintegral_mono fun z => ENNReal.ofReal_le_one.2 (b z).2
  have : μ.IsAddLeftInvariant := ⟨fun t => Measure.ext fun I s => by
    rw [Measure.map_apply (by fun_prop) s, e s, e (s.preimage (by fun_prop)),
      ← (measurePreserving_mul_right volume (Y.real t)).setLIntegral_comp_preimage (Y.measurable_pos s) m.ennreal_ofReal]
    simp [i, preimage, add_comm]⟩
  simp only [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (b z).1) m.aestronglyMeasurable, unitBand, ← e s, ← e measurableSet_Ico]
  conv_lhs => rw [measure_eq_sub_vadd μ volume (s := Ico 0 1) (by simp) (by simp)]
  simp [Measure.real, mul_comm]

structure IsColour (χ : Y → ℝ) : Prop where
  continuous : Continuous χ
  mem (z) : χ z ∈ Icc 0 1
  mul_real (z t) : χ (z * Y.real t) = χ z

theorem IsColour.phase {χ : Y → ℝ} (h : IsColour χ) (z) : χ (Y.phase z) = χ z := by rw [Y.phase_apply, Y.real_comm, h.mul_real]

structure CellColouring (P : (Y → ℝ) → Prop) (W : Set Y) (ν G : ℝ) where
  n : ℕ
  n_le : n ≤ G
  χ : Fin n → Y → ℝ
  (outer inner : Y → ℝ)
  smooth (i) : P (χ i)
  smooth_outer : P outer
  smooth_inner : P inner
  disjoint {i j z} : 0 < χ i z → 0 < χ j z → i = j
  near {i z z'} : 0 < χ i z → 0 < χ i z' → z * z'⁻¹ ∈ W
  core : Set Y
  measurable : MeasurableSet core
  mul_real (z t) : z * Y.real t ∈ core ↔ z ∈ core
  loss : Nearly (onBand Y 0) ν (· ∈ core)
  plateau {x} : x ∈ core → ∃ i, χ i x = 1 ∧ ∀ s s', 0 < outer s → 0 < outer s' → χ i (s * s'⁻¹ * x) = 1
  outer_eq {z} : 0 < inner z → outer z = 1
  le_inner : G⁻¹ ≤ ∫ z in unitBand Y 0, inner z
  outer_le : ∫ z in unitBand Y 0, outer z ≤ (1 + ν) * ∫ z in unitBand Y 0, inner z

def CellColouring.comap {P P'} {W : Set Y} (A : CellColouring P W ν G) (q : Y'.Hom Y) (c : ∀ χ, P χ → Continuous χ) (h : ∀ χ, P χ → P' (χ ∘ q)) :
    CellColouring P' (q ⁻¹' W) ν G :=
  have e {χ} (p : P χ) : ∫ z in unitBand Y' 0, (χ ∘ q) z = ∫ z in unitBand Y 0, χ z := by
    have m := preserving_onto (.ofHom q) 0
    exact (integral_map m.aemeasurable (c χ p).aestronglyMeasurable).symm.trans (by rw [m.map_eq])
  { n := A.n, n_le := A.n_le, χ i := A.χ i ∘ q, outer := A.outer ∘ q, inner := A.inner ∘ q, smooth i := h _ (A.smooth i)
    smooth_outer := h _ A.smooth_outer, smooth_inner := h _ A.smooth_inner, disjoint := A.disjoint, near a b := by simpa using A.near a b
    core := q ⁻¹' A.core, measurable := A.measurable.preimage (map_continuous q).measurable, mul_real := by simp [A.mul_real]
    loss := A.loss.onto (.ofHom q), plateau m := (A.plateau m).imp fun i k => ⟨k.1, fun _ _ a b => by simpa using k.2 _ _ a b⟩
    outer_eq := A.outer_eq, le_inner := e A.smooth_inner ▸ A.le_inner, outer_le := by rw [e A.smooth_inner, e A.smooth_outer]; exact A.outer_le }

def CellColouring.one {P : (Y → ℝ) → Prop} (h : P 1) (p : 0 ≤ ν) (l : 1 ≤ G) : CellColouring P univ ν G :=
  { n := 1, n_le := by simpa, χ _ := 1, outer := 1, inner := 1, smooth _ := h, smooth_outer := h, smooth_inner := h
    disjoint _ _ := Subsingleton.elim .., near _ _ := trivial, core := univ, measurable := .univ, mul_real := by simp
    loss := .of_forall mem_univ p, plateau := by simp, outer_eq _ := rfl, le_inner := by simpa [Measure.real] using inv_le_one_of_one_le₀ l
    outer_le := by simpa [Measure.real] }

theorem exists_compacts (μ : Measure Y) [IsFiniteMeasure μ] {r : ℝ} (p : 0 < r) (q : 0 < ν) : ∃ (n : ℕ) (K : Fin n → Set Y),
    (∀ i, IsCompact (K i) ∧ ∃ c, K i ⊆ ball c r) ∧ Pairwise (fun i j => Disjoint (K i) (K j)) ∧ Nearly μ ν fun z => Y.pos z = 0 → ∃ i, z ∈ K i := by
  obtain ⟨t, -, fin, cov⟩ := finite_approx_of_totallyBounded Y.isCompact_ker.totallyBounded _ p
  obtain ⟨n, c, rfl⟩ := fin.fin_embedding
  let B := disjointed fun i => ball (c i) r
  have m i : MeasurableSet (B i) := disjointedRec (fun _ _ h => h.diff measurableSet_ball) measurableSet_ball
  choose K s k l using fun i => (m i).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ε := .ofReal (ν / (n + 1))) (by positivity)
  refine ⟨n, K, fun i => ⟨k i, _, (s i).trans (disjointed_subset _ i)⟩, fun i j h => (disjoint_disjointed _ h).mono (s i) (s j), ?_⟩
  refine (Nearly.all (P := fun i z => z ∉ B i \ K i) (ε := ν / (n + 1)) .univ fun i _ => (Nearly.iff_le (by positivity)).2
    (by simpa only [not_not, ofPred_mem_eq] using (l i).le)).mono (by simp; field_simp; linarith) fun z h e => ?_
  obtain ⟨i, b⟩ := mem_iUnion.1 (show z ∈ ⋃ i, B i by rw [iUnion_disjointed]; simpa using cov e)
  exact ⟨i, by simpa [b] using h i⟩

theorem eventually_nonempty_cellColouring {P : ℝ → (Y → ℝ) → Prop} (h : ∀ {A U : Set Y}, IsClosed A → IsOpen U → A ⊆ U →
    ∃ χ, IsColour χ ∧ (∀ᶠ G in atTop, P G χ) ∧ (∀ z, Y.phase z ∈ A → χ z = 1) ∧ ∀ z, 0 < χ z → Y.phase z ∈ U) {ρ : ℝ} (p : 0 < ρ) (q : 0 < ν) :
    ∀ᶠ G in atTop, Nonempty (CellColouring (P G) {z | dist (Y.phase z) 1 < ρ} ν G) := by
  let μ := (onBand Y 0).map Y.phase
  have mp : MeasurePreserving Y.phase (onBand Y 0) μ := ⟨Y.continuous_phase.measurable, rfl⟩
  obtain ⟨n, K, k, d, loss⟩ := exists_compacts μ (by positivity : 0 < ρ / 4) q
  have : ∀ᶠ r in 𝓝[>] 0, ∀ i j, i ≠ j → Disjoint (thickening r (K i)) (thickening r (K j)) := by
    simp only [eventually_all]; intro i j e
    obtain ⟨r, p, s⟩ := (d e).exists_thickenings (k i).1 (k j).1.isClosed
    filter_upwards [Ioc_mem_nhdsGT p] with _ l using s.mono (thickening_mono l.2 _) (thickening_mono l.2 _)
  obtain ⟨r, dis, r0, r1⟩ := (this.and (Ioc_mem_nhdsGT (by positivity : 0 < ρ / 4))).exists
  choose χ _ sm one zero using fun i => h isClosed_cthickening isOpen_thickening (cthickening_subset_thickening' r0 (half_lt_self r0) (K i))
  have pos : 0 < μ.real (ball 1 (r / 4)) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
    rw [Measure.map_apply mp.measurable measurableSet_ball, Measure.restrict_apply' (band_measurableSet ..)]
    refine mt (measure_mono_null (inter_subset_inter_right _ (preimage_mono Ioo_subset_Ico_self)))
      (((isOpen_ball.preimage Y.continuous_phase).inter (isOpen_Ioo.preimage Y.continuous_pos)).measure_ne_zero _ ⟨Y.real 2⁻¹, ?_, by norm_num⟩)
    simpa [Y.phase_apply, Y.real_neg]
  obtain ⟨A, sub, cA, big⟩ := isOpen_ball.exists_lt_isCompact (μ := μ) (r := .ofReal (μ.real (ball (1 : Y) (r / 4)) / (1 + ν)))
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ _)).2 (div_lt_self pos (by linarith)))
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ _), ← Measure.real] at big
  obtain ⟨s, s0, sub'⟩ := cA.exists_cthickening_subset_open isOpen_ball sub
  obtain ⟨f, cf, sf, f1, f0⟩ := h isClosed_cthickening isOpen_ball sub'
  obtain ⟨g, cg, sg, g1, g0⟩ := h cA.isClosed isOpen_thickening (self_subset_thickening s0 A)
  have e {A} (m : MeasurableSet A) : μ.real A = ∫ z in unitBand Y 0, (Y.phase ⁻¹' A).indicator 1 z := by
    rw [integral_indicator_one (mp.measurable m), map_measureReal_apply mp.measurable m]
  have lg : μ.real A ≤ ∫ z in unitBand Y 0, g z := (e cA.measurableSet).trans_le <| integral_mono_of_nonneg (.of_forall (indicator_nonneg (by simp)))
    (.of_mem_Icc 0 1 cg.1.aemeasurable (.of_forall cg.2)) (.of_forall (indicator_le' (fun z m => (g1 z m).ge) fun z _ => (cg.2 z).1))
  have lf : ∫ z in unitBand Y 0, f z ≤ μ.real (ball 1 (r / 4)) := (integral_mono_of_nonneg (.of_forall fun z => (cf.2 z).1)
    ((integrable_const 1).indicator (mp.measurable measurableSet_ball))
    (.of_forall (le_indicator (fun z _ => (cf.2 z).2) fun z m => not_lt.1 (mt (f0 z) m)))).trans (e measurableSet_ball).ge
  have pg := (lt_of_le_of_lt (by positivity) big).trans_le (a := 0) lg
  filter_upwards [eventually_all.2 sm, sf, sg, eventually_ge_atTop (n : ℝ), tendsto_inv_atTop_zero.eventually_le_const pg] with G sm sf sg l l'
  refine ⟨n, l, χ, f, g, sm, sf, sg, fun a b => by_contra fun e => disjoint_left.1 (dis _ _ e) (zero _ _ a) (zero _ _ b), fun {i z z'} a b => ?_,
    Y.phase ⁻¹' ⋃ i, K i, mp.measurable (.iUnion fun i => (k i).1.measurableSet), fun z t => ?_, (loss.comp mp).imp (by simp), fun {x} m => ?_,
    fun a => f1 _ (thickening_subset_cthickening _ _ (g0 _ a)), l', ?_⟩
  · obtain ⟨c, s⟩ := (k i).2
    have (z) (a : 0 < χ i z) := mem_ball.1 (thickening_ball c r _ (thickening_subset_of_subset r s (zero i z a)))
    rw [mem_ofPred_eq, map_mul, map_inv, ← dist_mul_right _ _ (Y.phase z'), inv_mul_cancel_right, one_mul]
    linarith [this z a, this z' b, dist_triangle_right (Y.phase z) (Y.phase z') c]
  · rw [mem_preimage, map_mul, show Y.phase (Y.real t) = 1 by simp [Y.phase_apply, Y.real_neg], mul_one]; rfl
  · obtain ⟨i, m⟩ := mem_iUnion.1 m
    refine ⟨i, one i _ (self_subset_cthickening _ m), fun s s' a b => one i _ (mem_cthickening_of_dist_le _ _ _ _ m ?_)⟩
    have := Y.dist_mul_mul_le (Y.phase s) (Y.phase s')⁻¹ 1 1⁻¹
    rw [dist_inv_inv, ← dist_mul_right _ _ (Y.phase x), mul_inv_cancel, one_mul] at this
    simp only [map_mul, map_inv]; linarith [mem_ball.1 (f0 _ a), mem_ball.1 (f0 _ b)]
  · exact lf.trans ((div_le_iff₀' (by positivity)).1 (big.le.trans lg))

end GaussianFoundations.SlidingFunctions.Cells.Build
