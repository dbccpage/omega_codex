import Gln.Reciprocity.FontaineMazur.Cover.Sheet.MarksFarPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {r ra rb : ℝ} {Wa Wb : Bundle Λ}

def _root_.FontaineMazurTheory.Cover.Net.edge (C : Net K r) (ρ : ℝ) : Set K := {k | ∃ k', dist k k' < ρ ∧ C.round k' ≠ C.round k}

theorem _root_.FontaineMazurTheory.Cover.Net.measurableSet_edge (C : Net K r) (ρ : ℝ) : MeasurableSet (C.edge ρ) := by
  convert C.points.measurableSet_biUnion fun γ _ =>
    (Congruence.measurableSet_cell C γ).inter (Metric.isOpen_thickening (δ := ρ) (E := (C.cell γ)ᶜ)).measurableSet
  ext k
  simp [Net.edge, Net.cell, Metric.mem_thickening_iff, C.round_mem, and_comm]

theorem _root_.FontaineMazurTheory.Cover.Net.sum_weight_mul (N : Net K r) (f : K → ℝ) :
    ∑ κ ∈ N.points, N.weight κ * f κ = ∫ κ, f (N.round κ) := (Congruence.integral_round N f).symm

theorem exists_jordanNet (pos : 0 < r) : ∃ C : Net K r, Tendsto (fun ρ => volume.real (C.edge ρ)) (𝓝[>] 0) (𝓝 0) := by
  classical
  choose ρ mem null using fun x : K => exists_null_frontier_thickening volume {x} pos
  simp only [Metric.thickening_singleton] at null
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover (fun x : K => Metric.ball x (ρ x)) (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (mem x).1⟩
  let pattern (k : K) (x : s) : Prop := k ∈ Metric.ball x.1 (ρ x)
  have ex (k) : ∃ x, pattern k x := by simpa [pattern] using cover (mem_univ k)
  have : Nonempty s := (ex 1).nonempty
  let C : Net K r := ⟨s, fun k => (Classical.epsilon (pattern k)).1,
    (measurable_of_finite fun q : s → Prop => (Classical.epsilon q).1).comp
      (CompatibilityTheory.measurable_pi_lambda pattern fun _ => measurableSet_ball.mem),
    fun _ => Subtype.prop _, fun k => ((Metric.mem_ball'.1 (Classical.epsilon_spec (ex k))).trans (mem _).2).le⟩
  have zero : volume (⋂ t > (0 : ℝ), C.edge t) = 0 := by
    refine measure_mono_null (fun k hk => by_contra fun out => ?_) (measure_iUnion_null fun x : s => null x)
    have same (x : s) : ∀ᶠ k' in 𝓝 k, pattern k' x = pattern k x := by
      have : k ∈ (frontier (Metric.ball x.1 (ρ x)))ᶜ := fun m => out (mem_iUnion.2 ⟨x, m⟩)
      rw [compl_frontier_eq_union_interior] at this
      rcases this with m | m <;> filter_upwards [mem_interior_iff_mem_nhds.1 m] with k' m'
      · exact propext (iff_of_true m' (interior_subset m))
      · exact propext (iff_of_false m' (interior_subset m))
    obtain ⟨t, ht, same⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 same)
    obtain ⟨k', lt, ne⟩ := mem_iInter₂.1 hk t ht
    exact ne (congrArg (fun q : s → Prop => (Classical.epsilon q).1) (funext (same ((dist_comm _ _).trans_lt lt))))
  have := tendsto_measure_biInter_gt (μ := volume) (s := C.edge) (a := 0) (fun t _ => (C.measurableSet_edge t).nullMeasurableSet)
    (fun _ _ _ le _ ⟨k', lt, ne⟩ => ⟨k', lt.trans_le le, ne⟩) ⟨1, one_pos, measure_ne_top _ _⟩
  rw [zero] at this
  exact ⟨C, (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this⟩

open Classical in
def relative (w : Tensor Wa Wb W) (C : Net K r) (Na : Net K ra) (Nb : Net K rb) (a : K → Wa.Sub) (b : K → Wb.Sub)
    (γ : K) : W.Sub :=
  {i ∈ Na.points ×ˢ Nb.points | C.round (i.1⁻¹ * i.2) = γ}.sup fun i => w.left (a i.1) ⊓ w.right (b i.2)

variable [IsSpace Wa] [IsSpace Wb] (w : Tensor Wa Wb W) {C : Net K r} {Na : Net K ra} {Nb : Net K rb} {ε : ℝ}

namespace Position

theorem error_nonneg {m : K → W.Sub} (h : IsGrading C ε m) : 0 ≤ ε := le_trans (by positivity) h.sum_le

theorem sum_val_le {m : K → W.Sub} (h : IsGrading C ε m) {s : Finset K} (le : s ⊆ C.points) :
    ∑ κ ∈ s, val (m κ) ≤ volume.real (C.round ⁻¹' s) + ε := by
  have h₁ := ((Finset.sum_le_sum fun κ _ => le_abs_self _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg le fun _ _ _ => abs_nonneg _)).trans h.sum_le
  have h₂ : ∑ κ ∈ s, C.weight κ = volume.real (C.round ⁻¹' s) :=
    sum_measureReal_preimage_singleton s fun κ _ => Congruence.measurableSet_cell C κ
  rw [Finset.sum_sub_distrib] at h₁
  linarith

theorem sum_val_le_one {m : K → W.Sub} (h : IsGrading C ε m) : ∑ κ ∈ C.points, val (m κ) ≤ 1 + ε :=
  (sum_val_le h le_rfl).trans (add_le_add measureReal_le_one le_rfl)

omit [IsSpace Wa] [IsSpace Wb] in
theorem sup_product (s s' : Finset K) (a : K → Wa.Sub) (b : K → Wb.Sub) :
    w.left (s.sup a) ⊓ w.right (s'.sup b) = (s ×ˢ s').sup fun i => w.left (a i.1) ⊓ w.right (b i.2) := by
  rw [w.left_finsetSup_inf_right, Finset.sup_product_left]
  simp only [w.left_inf_right_finsetSup]

omit [IsSpace Wa] [IsSpace Wb] in
theorem val_sup_le {a : K → Wa.Sub} {b : K → Wb.Sub} (ha : IsGrading Na ε a) (hb : IsGrading Nb ε b) (small : ε ≤ 1)
    (q : K → Prop) [DecidablePred q] (A : Set K) (inside : ∀ k k', dist k k' ≤ rb → q k' → k ∈ A) :
    val ({i ∈ Na.points ×ˢ Nb.points | q (i.1⁻¹ * i.2)}.sup fun i => w.left (a i.1) ⊓ w.right (b i.2)) ≤
      volume.real A + 3 * ε := by
  have nonneg := error_nonneg ha
  have row (κ : K) : ∑ β ∈ Nb.points with q (κ⁻¹ * β), val (b β) ≤ volume.real A + ε := by
    refine (sum_val_le hb (Finset.filter_subset ..)).trans (add_le_add ?_ le_rfl)
    refine le_of_le_of_eq (b := volume.real ((κ⁻¹ * ·) ⁻¹' A)) (measureReal_mono fun k m => ?_)
      (congrArg ENNReal.toReal (measure_preimage_mul volume κ⁻¹ A))
    rw [mem_preimage, Finset.mem_coe, Finset.mem_filter] at m
    exact inside (κ⁻¹ * k) _ (by rw [dist_mul_left, dist_comm]; exact Nb.dist_le k) m.2
  calc _ ≤ _ := Overlap.val_le ..
    _ = ∑ κ ∈ Na.points, val (a κ) * ∑ β ∈ Nb.points with q (κ⁻¹ * β), val (b β) := by
      simp [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    _ ≤ (∑ κ ∈ Na.points, val (a κ)) * (volume.real A + ε) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (row κ) (CompleteMetricLattice.val_nonneg _)
    _ ≤ (1 + ε) * (volume.real A + ε) := by gcongr; exact sum_val_le_one ha
    _ ≤ _ := by nlinarith [measureReal_le_one (μ := volume) (s := A)]

omit [IsSpace Wa] [IsSpace Wb] in
theorem lengthMod_pair_le {X : Scales ℕ} [X.IsFar] [law.Along X] {ε' θa θb ϑa ϑb h h' : ℝ} {a : ℝ → K → Wa.Sub}
    {b : ℝ → K → Wb.Sub} {a' b'} (ha : IsFarMarks X V Na ε' θa ϑa h a a') (hb : IsFarMarks X V Nb ε θb ϑb h' b b')
    (le : ra ≤ rb) {u : ℝ} {c : ℝ → ℝ} (hc : BaseCurve.IsDivisor c) (low : ∀ v, c v ≤ θa ∧ c v ≤ θb)
    (near : ∀ v, c v ≠ 0 → |v - u| ≤ ϑa ∧ |v - u| ≤ ϑb) {κ β : K} (hκ : κ ∈ Na.points) (hβ : β ∈ Nb.points)
    {Y : (X.farBundle W).Sub} (mem : ∀ κ' ∈ Na.points, ∀ β' ∈ Nb.points, dist (κ⁻¹ * β) (κ'⁻¹ * β') ≤ 18 * rb →
      (X.farTensor w).left (a' κ') ⊓ (X.farTensor w).right (b' β') ≤ Y) :
    lengthMod (X.farDepth V (base c)) (X.old (w.left (a u κ) ⊓ w.right (b u β))) Y ≤ Nb.points.card *
      (val (b u β) * (ε' / Na.points.card ^ 2 * Weil.deg c) + val (a u κ) * (ε / Nb.points.card ^ 2 * Weil.deg c)) := by
  classical
  have hD (g) := Congruence.isDivisor_mul_indicator hc (Congruence.measurableSet_cell Nb g)
  have split : base c = ∑ g ∈ Nb.points, fun y : Pt K => c y.u * (Nb.cell g).indicator 1 y.sheet := by
    ext y; simp [Congruence.indicator_cell, Nb.round_mem, base]
  have apart : Depth.Apart Nb.points fun g => X.farDepth V fun y => c y.u * (Nb.cell g).indicator 1 y.sheet :=
    (X.farChart V).apart (fun g _ => (hD g).integrable) (fun g _ => (hD g).nonneg) fun i _ j _ ne y => by
      simp only [Congruence.indicator_cell]; grind
  rw [split, X.farDepth_sum V fun g _ => (hD g).integrable, lengthMod_sum apart, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_
  have close {s} (m : s ∈ Nb.cell g) {x y : K} (h : dist (s * x) y ≤ 8 * rb) : dist (g * x) y ≤ 9 * rb := by
    obtain rfl : Nb.round s = g := m
    linarith [dist_triangle (Nb.round s * x) (s * x) y, dist_mul_right (Nb.round s) s x, Nb.dist_le s]
  have inside : (X.farTensor w).left ({κ' ∈ Na.points | dist (g * κ') κ ≤ 9 * rb}.sup a') ⊓
      (X.farTensor w).right ({β' ∈ Nb.points | dist (g * β') β ≤ 9 * rb}.sup b') ≤ Y := by
    rw [sup_product]
    refine Finset.sup_le fun ⟨κ', β'⟩ m => ?_
    simp only [Finset.mem_product, Finset.mem_filter] at m
    refine mem κ' m.1.1 β' m.2.1 ?_
    have := dist_triangle ((g * κ')⁻¹ * (g * β')) ((g * κ')⁻¹ * β) (κ⁻¹ * β)
    rw [dist_mul_left, dist_mul_right, dist_inv_inv, show (g * κ')⁻¹ * (g * β') = κ'⁻¹ * β' by group, dist_comm] at this
    linarith [m.1.2, m.2.2]
  rw [InfHomClass.map_inf, X.farSubspace_left, X.farSubspace_right]
  refine ((lengthMod_mono le_rfl le_rfl inside).trans ((X.farTensor w).lengthMod_inf_inf_le (apart.nonneg g hg) ..)).trans ?_
  simp only [Scales.BundleLimit.val_constLimit]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (CompleteMetricLattice.val_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (CompleteMetricLattice.val_nonneg _))
  · exact ha.lengthMod_le u c hc (low · |>.1) (near · · |>.1) κ hκ _ (Congruence.measurableSet_cell Nb g) _
      fun s m κ' m' h => Finset.le_sup (Finset.mem_filter.2 ⟨m', close m (by linarith)⟩)
  · exact hb.lengthMod_le u c hc (low · |>.2) (near · · |>.2) β hβ _ (Congruence.measurableSet_cell Nb g) _
      fun s m β' m' h => Finset.le_sup (Finset.mem_filter.2 ⟨m', close m h⟩)

end Position

theorem abs_val_relative_sub_le {a : K → Wa.Sub} {b : K → Wb.Sub} (ha : IsGrading Na ε a) (hb : IsGrading Nb ε b)
    (le : ra ≤ rb) (pos : 0 < rb) (small : ε ≤ 1) (edge : volume.real (C.edge (100 * rb)) ≤ ε) (γ : K) :
    |val (relative w C Na Nb a b γ) - C.weight γ| ≤ 20 * ε := by
  classical
  have nonneg := Position.error_nonneg ha
  have bound (q : K → Prop) [DecidablePred q] := (Position.val_sup_le w ha hb small (fun k => q (C.round k))
    ({k | q (C.round k)} ∪ C.edge (100 * rb)) fun k k' le h => or_iff_not_imp_left.2 fun no =>
      ⟨k', by linarith, fun e => no (show q _ from e ▸ h)⟩).trans
      (add_le_add ((measureReal_union_le ..).trans (add_le_add le_rfl edge)) le_rfl)
  have h₁ : val (relative w C Na Nb a b γ) ≤ C.weight γ + ε + 3 * ε := bound (· = γ)
  have h₂ := bound (¬· = γ)
  rw [show volume.real {k | ¬C.round k = γ} = 1 - C.weight γ from probReal_compl_eq_one_sub (Congruence.measurableSet_cell C γ)] at h₂
  have h₃ := mul_le_mul ha.span hb.span (by linarith) (CompleteMetricLattice.val_nonneg _)
  rw [← w.val_inf, Position.sup_product, ← Finset.filter_union_filter_not_eq (fun i : K × K => C.round (i.1⁻¹ * i.2) = γ) (_ ×ˢ _),
    Finset.sup_union] at h₃
  replace h₃ := h₃.trans (CompleteMetricLattice.val_sup_le (relative w C Na Nb a b γ) _)
  exact abs_le.2 ⟨by linarith [sq_nonneg ε], by linarith⟩

theorem degGE_relative {a : K → Wa.Sub} {b : K → Wb.Sub} {h h' : ℝ} (ha : ∀ κ ∈ Na.points, (a κ).DegGE (-h))
    (hb : ∀ β ∈ Nb.points, (b β).DegGE (-h')) (γ : K) :
    (relative w C Na Nb a b γ).DegGE (-(Nb.points.card * (Na.points.card * h + h'))) := by
  classical
  have := w.isNeutral
  have h0 : 0 ≤ h := by linarith [(ha _ (Na.round_mem 1)).le, Bundle.IsNeutral.deg_nonpos (ha _ (Na.round_mem 1)).finDeg]
  have e : relative w C Na Nb a b γ =
      Nb.points.sup fun β => w.left ({κ ∈ Na.points | C.round (κ⁻¹ * β) = γ}.sup a) ⊓ w.right (b β) := by
    refine eq_of_forall_ge_iff fun Y => ?_
    simp only [relative, w.left_finsetSup_inf_right, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_product, Prod.forall]
    exact ⟨fun H β mβ κ m => H κ β ⟨⟨m.1, mβ⟩, m.2⟩, fun H κ β m => H β m.1.2 κ ⟨m.1.1, m.2⟩⟩
  rw [e, ← mul_neg, ← nsmul_eq_mul, ← Finset.sum_const]
  refine .finsetSup fun β hβ => ?_
  have h₁ : ({κ ∈ Na.points | C.round (κ⁻¹ * β) = γ}.sup a).DegGE (-(Na.points.card * h)) := by
    refine (Bundle.Sub.DegGE.finsetSup fun κ m => ha κ (Finset.mem_filter.1 m).1).mono ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_neg]
    gcongr
    exact Finset.filter_subset ..
  have h₂ := hb β hβ
  rw [neg_add]
  refine .inf ⟨w.finDeg_left h₁.1, ?_⟩ ⟨w.finDeg_right h₂.1, ?_⟩
  · simpa [w.deg_left h₁.1, IsSpace.dim_eq, -map_finset_sup] using h₁.le
  · simpa [w.deg_right h₂.1, IsSpace.dim_eq] using h₂.le

theorem nearlyRational_relative {X : Scales ℕ} [X.IsFar] [law.Along X] {θa θb ϑa ϑb h h' : ℝ} {a : ℝ → K → Wa.Sub}
    {b : ℝ → K → Wb.Sub} {a' b'} (ha : IsFarMarks X V Na (ε / Nb.points.card) θa ϑa h a a')
    (hb : IsFarMarks X V Nb ε θb ϑb h' b b') (le : ra ≤ rb) (pos : 0 < rb) (small : ε ≤ 1)
    (edge : volume.real (C.edge (100 * rb)) ≤ ε) (γ : K) :
    NearlyRational X P (100 * ε) (relative (X.farTensor w) C Na Nb a' b' γ) fun u => relative w C Na Nb (a u) (b u) γ := by
  classical
  have nonneg := Position.error_nonneg hb.grading_far
  have na := Congruence.one_le_card Na
  have nb := Congruence.one_le_card Nb
  have less := div_le_self nonneg nb
  have ga (u) : IsGrading Na ε (a u) := ⟨(ha.grading u).sum_le.trans less, by linarith [(ha.grading u).span]⟩
  have ga' : IsGrading Na ε a' := ⟨ha.grading_far.sum_le.trans less, by linarith [ha.grading_far.span]⟩
  refine ⟨fun u => (degGE_relative w (ha.degGE u) (hb.degGE u) γ).1, fun u => ?_, min (min θa θb) (min ϑa ϑb),
    by simp [ha.depth_pos, hb.depth_pos, ha.width_pos, hb.width_pos], fun u c hc low near => ?_⟩
  · have h₁ := abs_le.1 (abs_val_relative_sub_le w (ga u) (hb.grading u) le pos small edge γ)
    have h₂ := abs_le.1 (abs_val_relative_sub_le (X.farTensor w) ga' hb.grading_far le pos small edge γ)
    exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  simp only [le_min_iff] at low near
  rw [farDepth_line V X hc.integrable]
  have hδ := X.farDepth_nonneg V (hc.base (K := K))
  have deg0 : 0 ≤ Weil.deg c := integral_nonneg hc.nonneg
  let cell (i : K × K) := w.left (a u i.1) ⊓ w.right (b u i.2)
  let s := {i ∈ Na.points ×ˢ Nb.points | C.round (i.1⁻¹ * i.2) = γ ∧ i.1⁻¹ * i.2 ∉ C.edge (50 * rb)}
  have h₁ : relVal (relative w C Na Nb (a u) (b u) γ) (s.sup cell) ≤ 4 * ε := by
    have few := Position.val_sup_le w (ga u) (hb.grading u) small (· ∈ C.edge (50 * rb)) (C.edge (100 * rb))
      fun k k' le ⟨k'', lt, ne⟩ => by
        by_cases e : C.round k' = C.round k
        · exact ⟨k'', by linarith [dist_triangle k k' k''], e ▸ ne⟩
        · exact ⟨k', by linarith, e⟩
    have : relative w C Na Nb (a u) (b u) γ ⊔ s.sup cell ≤
        {i ∈ Na.points ×ˢ Nb.points | i.1⁻¹ * i.2 ∈ C.edge (50 * rb)}.sup cell ⊔ s.sup cell := by
      refine sup_le ?_ le_sup_right
      rw [← Finset.sup_union]
      exact Finset.sup_mono fun i => by simp only [s, Finset.mem_union, Finset.mem_filter]; tauto
    rw [relVal_eq_val_sup_sub]
    linarith [(val_mono this).trans ((CompleteMetricLattice.val_sup_le ..).trans (add_le_add few le_rfl))]
  have h₂ : lengthMod (X.farDepth V (base c)) (X.old (s.sup cell)) (relative (X.farTensor w) C Na Nb a' b' γ) ≤
      4 * ε * Weil.deg c := by
    rw [map_finset_sup]
    calc _ ≤ _ := relVal_red_finsetSup_le (h := fun _ => 0) hδ
          (fun i _ => by simpa using (X.farLimit W).degGE_zero_copy (cell i)) (Bundle.Sub.le_red ..)
      _ ≤ ∑ i ∈ Na.points ×ˢ Nb.points, Nb.points.card * (val (b u i.2) * (ε / Nb.points.card / Na.points.card ^ 2 * Weil.deg c) +
          val (a u i.1) * (ε / Nb.points.card ^ 2 * Weil.deg c)) := by
        refine (Finset.sum_le_sum fun i m => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          fun i _ _ => by positivity [CompleteMetricLattice.val_nonneg (a u i.1), CompleteMetricLattice.val_nonneg (b u i.2)])
        simp only [s, Finset.mem_filter, Finset.mem_product] at m
        rw [add_zero]
        refine Position.lengthMod_pair_le w ha hb le hc (low · |>.1) (near · · |>.2) m.1.1 m.1.2 fun κ' hκ β' hβ close => ?_
        exact Finset.le_sup_of_le (b := (κ', β')) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hκ, hβ⟩,
          Eq.trans (by_contra fun ne => m.2.2 ⟨κ'⁻¹ * β', by linarith, ne⟩) m.2.1⟩) le_rfl
      _ = ((∑ β ∈ Nb.points, val (b u β)) / Na.points.card + ∑ κ ∈ Na.points, val (a u κ)) * ε * Weil.deg c := by
        simp only [Finset.sum_product, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        gcongr
        linarith [Position.sum_val_le_one (ga u), Position.sum_val_le_one (hb.grading u),
          div_le_self (Finset.sum_nonneg (s := Nb.points) fun β _ => CompleteMetricLattice.val_nonneg (b u β)) na]
  refine (lengthMod_triangle _ _ (X.old (s.sup cell)) _).trans ((add_le_add (lengthMod_le hδ _ _) h₂).trans ?_)
  rw [X.size_farDepth V (integrable_base hc.integrable), deg_base, Scales.BundleLimit.relVal_constLimit]
  linarith [mul_le_mul_of_nonneg_left h₁ deg0, mul_nonneg nonneg deg0]

end FontaineMazurTheory.Cover.Sheet
