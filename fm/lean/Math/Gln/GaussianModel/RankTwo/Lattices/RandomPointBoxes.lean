import Gln.GaussianModel.RankTwo.Lattices.SiegelFormula
import Gln.GaussianModel.RankTwo.Lattices.LevelCovers

noncomputable section
namespace RankTwoForms.Lattices
open Function Filter MeasureTheory ProbabilityTheory Set Metric
open scoped MatrixGroups ENNReal
variable {H H' : Subgroup G} {W R T r ε δ : ℝ} {N : Ideal FldInt} {c : Plane} {μ : Measure G} {g : G}

structure Random (H : Subgroup G) (ε : ℝ) (μ : Measure G) : Prop extends IsProbabilityMeasure μ where
  near {F : G ⧸ H → ℝ} : Measurable F → (∀ x, |F x| ≤ 1) → |∫ g, F g ∂μ - ∫ x, F x| ≤ ε

theorem abs_mean_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {F : X → ℝ} (h : ∀ᵐ x ∂μ, |F x| ≤ R) : |∫ x, F x ∂μ| ≤ R := by
  simpa using norm_integral_le_of_norm_le_const (f := F) h

namespace Random
theorem mono (h : Random H ε μ) (l : ε ≤ δ) : Random H δ μ := ⟨h.1, fun m b => (h.near m b).trans l⟩
variable [IsLattice H] [IsLattice H']
theorem two [IsProbabilityMeasure μ] : Random H 2 μ := ⟨‹_›, fun _ b => by
  grw [abs_sub, abs_mean_le _ (.of_forall fun _ => b _), abs_mean_le _ (.of_forall b)]; norm_num⟩
theorem mul_right (h : Random H' ε μ) {m : G} (k : ∀ γ ∈ H', m⁻¹ * γ * m ∈ H) : Random H ε (μ.map (· * m)) := have := h.1; ⟨inferInstance, fun a b => by
  have p := preserving_shift k
  rw [← p.map_eq, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), integral_map p.aemeasurable (by fun_prop)]
  simpa [shift_mk k] using h.near (a.comp p.1) fun _ => b _⟩
theorem of_le (h : Random H' ε μ) (l : H' ≤ H) : Random H ε μ := by simpa using h.mul_right (H := H) (m := 1) (by simpa using fun _ m => l m)
theorem mul_left (h : Random H ε μ) (g : G) : Random H ε (μ.map (g * ·)) := have := h.1; ⟨inferInstance, fun {F} a b => by
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), ← integral_smul_eq_self F (g := g)]
  exact h.near (a.comp (measurable_const_smul g)) fun _ => b _⟩
omit [IsLattice H] in
theorem set (h : Random H ε μ) {A : Set (G ⧸ H)} (m : MeasurableSet A) : |μ.real ((↑) ⁻¹' A) - volume.real A| ≤ ε := by
  rw [← integral_indicator_one m, ← integral_indicator_one (measurable_mk m)]
  exact h.near (measurable_one.indicator m) fun x => by by_cases x ∈ A <;> simp [*]
omit [IsLattice H] [IsLattice H'] in
theorem mul_ofInt [NeZero N] (h : Random (Γm N) ε μ) (γ) : Random (Γm N) ε (μ.map (· * ofInt γ)) :=
  h.mul_right <| by rintro _ ⟨δ, m, rfl⟩; exact ⟨γ⁻¹ * δ * γ, (gamma_normal N).conj_mem' δ m γ, by simp⟩
end Random

def box (c : Plane) (R W : ℝ) : Set G := (fun g => (mark g, angle g)) ⁻¹' markBall c R ×ˢ Adele.cell W
abbrev boxLaw (c : Plane) (R W : ℝ) : Measure G := volume[|box c R W]

theorem measurableSet_box : MeasurableSet (box c R W) := preserving_mark.1 (measurableSet_markBall.prod Adele.measurableSet_cell)
theorem volume_box (r : 0 < R) (w : 0 ≤ W := by positivity) : volume (box c R W) = .ofReal (ballVol * R ^ (2 * fldDeg) * W ^ fldDeg) := by
  have := ballVol_pos
  rw [box, preserving_mark.measure_preimage (measurableSet_markBall.prod Adele.measurableSet_cell).nullMeasurableSet, Measure.prod_prod,
    Measure.restrict_eq_self _ fun _ h => h.1, volume_markBall r.le, Adele.volume_cell w, ← ENNReal.ofReal_mul (by positivity)]
theorem isProbability_box (r : 0 < R) (w : 0 < W) : IsProbabilityMeasure (boxLaw c R W) :=
  cond_isProbabilityMeasure_of_finite (by have := ballVol_pos; rw [volume_box r]; positivity) (by simp [volume_box r w.le])
theorem isProbability_markBall (r : 0 < R) : IsProbabilityMeasure volume[|markBall c R] :=
  cond_isProbabilityMeasure_of_finite (by have := ballVol_pos; rw [volume_markBall r.le]; positivity) (by simp [volume_markBall r.le])
theorem isProbability_cell (w : 0 < W) : IsProbabilityMeasure volume[|Adele.cell W] :=
  cond_isProbabilityMeasure_of_finite (by rw [Adele.volume_cell w.le]; positivity) (by simp [Adele.volume_cell w.le])
@[simp] theorem cond_cell_one : volume[|Adele.cell 1] = volume.restrict (Adele.cell 1) := by simp [ProbabilityTheory.cond]
theorem boxLaw_eq (c R W) : boxLaw c R W = (volume[|markBall c R].prod volume[|Adele.cell W]).map fun z => horo z.1 z.2 := by
  have m : MeasurableSet (markBall c R ×ˢ Adele.cell W) := measurableSet_markBall.prod Adele.measurableSet_cell
  have s : markBall c R ⊆ {y | Unimodular y} := fun _ h => h.1
  have a : volume (markBall c R) ≠ ⊤ := ne_top_of_le_ne_top (by simp [volume_markBall (abs_nonneg R)])
    (measure_mono (t := markBall c |R|) fun _ h => ⟨h.1, fun v => (h.2 v).trans (le_abs_self R)⟩)
  have b : volume (Adele.cell W) ≠ ⊤ := ne_top_of_le_ne_top (by simp [Adele.volume_cell (abs_nonneg W)]) (measure_mono (Adele.cell_mono (le_abs_self W)))
  simp only [boxLaw, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [← Measure.restrict_restrict_of_subset s, Measure.prod_restrict, Measure.map_smul _ (by fun_prop), ← (preserving_mark.restrict_preimage m).map_eq,
    Measure.map_map measurable_horo preserving_mark.1, box, preserving_mark.measure_preimage m.nullMeasurableSet, Measure.prod_prod,
    Measure.restrict_eq_self _ s, ENNReal.mul_inv (.inr b) (.inl a), mul_comm]
  simp [Function.comp_def]
theorem boxLaw_mul_dil (r : ℝ) : (boxLaw c R W).map (· * dil (.real r)) = boxLaw ((Leg.real r)⁻¹.root • c) ((fldRoot r)⁻¹ * R) (fldRoot r ^ 2 * W) := by
  have p : 0 < fldRoot r := by positivity
  have e : (· * dil (.real r)) ⁻¹' box ((Leg.real r)⁻¹.root • c) ((fldRoot r)⁻¹ * R) (fldRoot r ^ 2 * W) = box c R W := by
    ext g
    have a v : ‖(Leg.real r)⁻¹.root.1 v‖ = (fldRoot r)⁻¹ := by
      rw [← Leg.real_inv, Leg.root_real, Complex.norm_of_nonneg (by positivity), fldRoot_inv]
    have b : ((Leg.real r).val * angle g).1 = fldRoot r ^ 2 • (angle g).1 := ArchOf.ext fun v => by
      rw [Prod.fst_mul, ArchOf.mul_apply, Leg.val_real]; rfl
    refine and_congr (and_congr (iff_of_true (mark_ne_zero _) (mark_ne_zero _)) (forall_congr' fun v => ?_)) (forall_congr' fun i => ?_) <;> dsimp only
    · rw [mark_mul_dil, ← smul_sub, markAt_smul, a, mul_le_mul_iff_right₀ (inv_pos.2 p)]
    · rw [angle_mul_dil, b]; generalize fldRoot r = t at p; simp [p]
  simp only [boxLaw, ProbabilityTheory.cond]
  rw [← e, Measure.map_smul _ (by fun_prop), ← Measure.restrict_map (by fun_prop) measurableSet_box, map_mul_right_eq_self, measure_preimage_mul_right]

theorem markBall_axis (r : 0 < R) (p : 0 < ε) (i v) :
    volume (markBall c R ∩ {y | ‖(y i).1 v‖ ≤ ε * R}) ≤ .ofReal (4 ^ (2 * fldDeg) * ε) * volume (markBall c R) := by
  set S := markBall c R ∩ {y | ‖(y i).1 v‖ ≤ ε * R}
  have m : MeasurableSet S := measurableSet_markBall.inter (measurableSet_le (by fun_prop) measurable_const)
  let T (k : ℕ) := (· + fun _ => Adele.inf (algebraMap ℝ _ (3 * ε * R * k))) ⁻¹' S
  have d : Pairwise (Disjoint on T) := pairwise_disjoint_on _ |>.2 fun j k l => disjoint_left.2 fun y a b => by
    have a := abs_le.1 ((Complex.abs_re_le_norm _).trans a.2)
    have b := abs_le.1 ((Complex.abs_re_le_norm _).trans b.2)
    simp at a b; nlinarith [mul_pos p r, show (j + 1 : ℝ) ≤ k from mod_cast l]
  have l : volume (⋃ k ∈ Finset.range ⌈ε⁻¹⌉₊, T k) ≤ volume (markBall c (4 * R)) := measure_mono_ae <| ae_markAt_pos.mono fun y n h => by
    obtain ⟨k, l, h, -⟩ := mem_iUnion₂.1 h
    refine ⟨unimodular_iff.2 ⟨n, by simpa using (unimodular_iff.1 h.1).2⟩, fun w => Reduction.markAt_le_iff.2 fun j => ?_⟩
    have := norm_sub_le_of_le (Reduction.markAt_le_iff.1 (h.2 w) j) (Complex.norm_of_nonneg (r := 3 * ε * R * k) (by positivity)).le
    refine le_trans (congrArg _ (by simp; ring)).le (this.trans ?_)
    grw [Nat.lt_ceil.1 (Finset.mem_range.1 l)]; field_simp; norm_num
  rw [measure_biUnion_finset (d.set_pairwise _) fun _ _ => measurable_add_const _ m] at l
  simp only [T, measure_preimage_add_right, Finset.sum_const, Finset.card_range] at l
  have f : volume S ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (by simp [volume_markBall r.le])
  have := ballVol_pos
  rw [← ofReal_measureReal f, volume_markBall (by positivity)] at l ⊢
  rw [← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), nsmul_eq_mul, mul_pow] at l
  grw [← Nat.le_ceil, inv_mul_le_iff₀ p] at l
  grw [← ENNReal.ofReal_mul (by positivity), l]; exact (congrArg _ (by ring)).le

def axesConst : ℝ := 2 * Fintype.card (NumberField.InfinitePlace Fld) * 4 ^ (2 * fldDeg)
theorem one_le_axesConst : 1 ≤ axesConst := by rw [axesConst]; norm_cast; exact Nat.succ_le_of_lt (by positivity)
theorem boxLaw_axes (r : 0 < R) (p : 0 < ε := by positivity) : (boxLaw c R W).real {g | ∃ i v, ‖(g i 1).1 v‖ ≤ ε * R} ≤ axesConst * ε := by
  have k (z : Fin 2 × _) : (boxLaw c R W).real {g | ‖(g z.1 1).1 z.2‖ ≤ ε * R} ≤ 4 ^ (2 * fldDeg) * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have e {S} (m : MeasurableSet S) := preserving_mark.measure_preimage (m.prod (Adele.measurableSet_cell (W := W))).nullMeasurableSet
    rw [cond_apply measurableSet_box, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul (((measure_mono ?_).trans (e (S := markBall c R ∩ {y | ‖(y z.1).1 z.2‖ ≤ ε * R})
      (measurableSet_markBall.inter (measurableSet_le (by fun_prop) measurable_const))).le).trans ?_)
    · exact fun g h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    · grw [box, e measurableSet_markBall, Measure.prod_prod, Measure.prod_prod, Measure.restrict_eq_self _ fun _ h => h.1.1,
        Measure.restrict_eq_self _ fun _ h => h.1, markBall_axis r p, mul_assoc]
  refine (le_of_eq ?_).trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun z _ => k z).trans_eq ?_))
  · congr 1; ext; simp only [mem_iUnion, Prod.exists]; rfl
  · simp [axesConst, mul_assoc]

def angleSize : ℝ := ‖toAdele auxMu‖ * Adele.cellSize
theorem one_le_angleSize : 1 ≤ angleSize := one_le_mul_of_one_le_of_one_le (one_le_norm_toAdele auxMu_ne_zero) Adele.one_le_cellSize
theorem angleSize_pos : 0 < angleSize := one_pos.trans_le one_le_angleSize
theorem norm_mu_mul_le {x} (w : 1 ≤ W) (m : x ∈ Adele.cell W) : ‖auxMu * x‖ ≤ angleSize * W := by
  grw [norm_mul_le, Adele.norm_le_of_mem_cell w m, angleSize, mul_assoc]
theorem size_le_of_box (r : 1 ≤ R) (w : 1 ≤ W) (m : g ∈ box 0 R W) (l : ∀ v, 1 ≤ markAt (mark g) v) : size g ≤ 6 * angleSize * R * W := by
  have c := one_le_angleSize
  grw [size_le_mark, norm_coMark_le one_pos l, mem_closedBall_zero_iff.1 ((mem_markBall r).1 m.1).2, norm_mu_mul_le w m.2, inv_one, max_self]
  nlinarith [one_le_mul_of_one_le_of_one_le c w]
theorem mark_mem_of_box (m : g ∈ box (fun _ => Adele.inf (algebraMap ℝ _ (2 * T))) T W) (i v) : ‖(g i 1).1 v‖ ∈ Icc T (3 * T) := by
  have a : ‖(g i 1).1 v - (2 * T : ℝ)‖ ≤ T := (le_markAt _ i v).trans (m.1.2 v)
  have := (norm_nonneg _).trans a
  have b := abs_le.1 ((abs_norm_sub_norm_le ..).trans a)
  rw [Complex.norm_of_nonneg (by positivity)] at b
  constructor <;> linarith
theorem size_le_of_centred (o : 1 ≤ T) (w : 1 ≤ W) (m : g ∈ box (fun _ => Adele.inf (algebraMap ℝ _ (2 * T))) T W) :
    size g ≤ (8 + 6 * angleSize * W) * T := by
  have a : ‖mark g‖ ≤ 3 * T := (pi_norm_le_iff_of_nonempty _).2 fun i => (Adele.norm_le_iff (by linarith)).2 fun v => (mark_mem_of_box m i v).2
  grw [size_le_mark, norm_coMark_le one_pos fun v => o.trans ((mark_mem_of_box m 0 v).1.trans (le_markAt (mark g) 0 v)), a,
    norm_mu_mul_le w m.2, inv_one, max_self]
  linarith

def standard (T : ℝ) : Measure G := boxLaw (fun _ => Adele.inf (algebraMap ℝ _ (2 * T))) T (3 * T ^ 3)
theorem size_standard (o : 1 ≤ T) : ∀ᵐ g ∂standard T, size g ≤ 26 * angleSize * T ^ 4 := (ae_cond_mem measurableSet_box).mono fun g m => by
  grw [size_le_of_centred o (by grw [← o]; norm_num) m]
  linarith [show T ≤ angleSize * T ^ 4 by grw [← one_le_angleSize, one_mul]; exact le_self_pow₀ o (by simp)]
theorem mark_standard : ∀ᵐ g ∂standard T, ∀ i v, ‖(g i 1).1 v‖ ∈ Icc T (3 * T) := (ae_cond_mem measurableSet_box).mono fun _ => mark_mem_of_box

end RankTwoForms.Lattices
