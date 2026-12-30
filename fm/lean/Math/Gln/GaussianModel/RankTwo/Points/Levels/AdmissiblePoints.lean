import Gln.GaussianModel.RankTwo.Points.Levels.LegCube

noncomputable section
namespace RankTwoForms.Points.Levels
open Lattices Filter Topology MeasureTheory Set Real
open scoped ENNReal NNReal

def inadmissibleLegs (η : ℝ) (bad : G → Set MainLog) (B : G) : Set MainLog := {ξ ∈ legCube 1 | ∀ v, move v < η → ξ ∈ bad (v * (B * dil (mainLeg (-ξ))))}

def Admissible (μ : ℝ → Measure G) : Prop := ∀ η > 0, ∃ C : ℕ, ∀ᶠ t in atTop, ∀ ε δ bad, (∀ g, volume (bad g) ≤ δ) →
  ε * μ t {B | ε ≤ volume (inadmissibleLegs η bad B)} ≤ C * δ

variable {μ ν : ℝ → Measure G} {η : ℝ}

theorem isOpen_near (c : G) : IsOpen {g : G | move (c * g⁻¹) < η} := isOpen_lt (by fun_prop) (by fun_prop)

theorem measurableSet_family {X N : Type} [MeasurableSpace X] [Countable N] {b : N → Set MainLog} (m : ∀ n, MeasurableSet (b n)) {n : X → N} {ξ : X → MainLog}
    (h : ∀ a, Measurable (n · = a)) (k : Measurable ξ) : MeasurableSet {x | ξ x ∈ b (n x)} := by
  convert MeasurableSet.iUnion fun n => (h n).setOf.inter (k (m n))
  ext; simp

theorem exists_measurable_bad (e : 0 < η) {bad : G → Set MainLog} {δ} (l : ∀ g, volume (bad g) ≤ δ) : ∃ S : Set (G × MainLog), MeasurableSet S ∧
    (∀ g, volume (Prod.mk g ⁻¹' S) ≤ δ) ∧ ∀ g ξ, (∀ v, move v < η → ξ ∈ bad (v * g)) → (g, ξ) ∈ S := by
  classical
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq G
  have ex (g : G) : ∃ n, move (u n * g⁻¹) < η := dense.exists_mem_open (s := {c | move (c * g⁻¹) < η}) 
    (isOpen_lt (continuous_move.comp' (continuous_mul_const _)) continuous_const) ⟨g, by simpa⟩
  have find {P : G → ℕ → Prop} (h : ∀ g, ∃ n, P g n) (m : ∀ n, IsOpen {g | P g n}) : ∃ n, Measurable n ∧ ∀ g, P g (n g) :=
    ⟨_, measurable_find h fun n => (m n).measurableSet, fun g => Nat.find_spec (h g)⟩
  obtain ⟨n, m, near⟩ := find ex fun n => isOpen_near (u n)
  choose b cover meas vol using fun n => exists_measurable_superset volume (bad (u n))
  exact ⟨{z | z.2 ∈ b (n z.1)}, measurableSet_family meas (m.comp measurable_fst).eq_const measurable_snd, fun g => by simpa [vol] using l _,
    fun g ξ h => cover _ (by simpa using h _ (near g))⟩

namespace Admissible

theorem add (h : Admissible μ) (k : Admissible ν) : Admissible (μ + ν) := fun η e =>
  let ⟨C, h⟩ := h η e; let ⟨D, k⟩ := k η e
  ⟨C + D, (h.and k).mono fun _ h ε δ bad l => by simpa [mul_add, add_mul] using add_le_add (h.1 ε δ bad l) (h.2 ε δ bad l)⟩

theorem sum {α : Type*} {μ : α → ℝ → Measure G} (s : Finset α) (h : ∀ a, Admissible (μ a)) : Admissible (∑ a ∈ s, μ a) :=
  Finset.sum_induction _ _ (fun _ _ => add) (fun _ _ => by simp) fun a _ => h a

theorem of_le {C : ℕ} (h : ∀ t, ν t univ ≤ C ∧ ∀ ξ ∈ legCube 1, (μ t).map (· * dil (mainLeg (-ξ))) ≤ ν t) [∀ t, SFinite (μ t)] : Admissible μ := fun η e =>
  ⟨C, .of_forall fun t ε δ bad l => by
    have : IsFiniteMeasure (ν t) := ⟨(h t).1.trans_lt (by simp)⟩
    obtain ⟨S, m, vol, cover⟩ := exists_measurable_bad e l
    have c : Continuous fun ξ => dil (mainLeg (-ξ)) := by fun_prop
    replace h := h t
    obtain ⟨d, eq⟩ : ∃ d : MainLog → G, ∀ ξ, dil (mainLeg (-ξ)) = d ξ := ⟨_, fun _ => rfl⟩
    simp only [inadmissibleLegs, eq] at c h ⊢
    have m' := m.preimage (f := fun z : G × MainLog => (z.1 * d z.2, z.2)) ((continuous_fst.mul c.snd').prodMk continuous_snd).measurable
    refine le_trans ?_ ((mul_meas_ge_le_lintegral (μ := μ t) (measurable_measure_prodMk_left (ν := volume.restrict (legCube 1)) m') ε).trans ?_)
    · gcongr 4 with B
      rw [Measure.restrict_apply' measurableSet_legCube]
      exact measure_mono fun ξ k => ⟨cover _ _ k.2, k.1⟩
    · rw [← Measure.prod_apply m', Measure.prod_apply_symm m']
      refine (setLIntegral_mono' (g := fun ξ => ν t ((·, ξ) ⁻¹' S)) measurableSet_legCube fun ξ k => ?_).trans ((setLIntegral_le_lintegral ..).trans ?_)
      · simpa only [preimage_preimage] using (Measure.le_map_apply (measurable_mul_const _).aemeasurable ((·, ξ) ⁻¹' S)).trans (h.2 ξ k _)
      grw [← Measure.prod_apply_symm m, Measure.prod_apply m, ← h.1, mul_comm, ← lintegral_const]
      exact lintegral_mono vol⟩

theorem column (B : G) (Z : ℝ → Finset FldInt) {C : ℝ} (fill : ∀ᶠ t in atTop, ∃ R ≥ 1, (∀ k ∈ Z t, ‖(k : Adele)‖ ≤ R) ∧ R ^ fldDeg ≤ C * (Z t).card) :
    Admissible fun t => ((Z t).card : ℝ≥0∞)⁻¹ • ∑ k ∈ Z t, .dirac (B * slide (k : Adele)) := fun η e => by
  classical
  have := dilConst_pos; have := Adele.cellSize_pos
  obtain ⟨s, cover⟩ := ((isCompact_closedBall (0 : MainLog) 1).prod (isCompact_size_le (2 + angleSize))).image (f := fun z => B * dil (mainLeg (-z.1)) * z.2) (by fun_prop)
    |>.elim_finite_subcover _ (isOpen_near (η := η)) fun g _ => mem_iUnion.2 ⟨g, by simpa⟩
  obtain ⟨D, d, ball⟩ := Adele.card_ball_le
  obtain ⟨N, hN⟩ := exists_nat_ge (D * (dilConst * Adele.cellSize) ^ fldDeg)
  obtain ⟨M, hM⟩ := exists_nat_ge (D * (dilConst + Adele.cellSize) ^ fldDeg * C)
  refine ⟨N * M * s.card, fill.mono fun t ⟨R, one, short, fill⟩ ε δ bad l => ?_⟩
  choose b cover' meas vol using fun m : FldInt => exists_measurable_superset volume (⋃ c ∈ s, bad (c * slide (m : Adele)))
  let x (ξ) (k : FldInt) : Adele := (mainLeg (-ξ)).val * k
  let A (k) := {ξ ∈ legCube 1 | ξ ∈ b (x ξ k).floor}
  have m (k) : MeasurableSet (A k) := measurableSet_legCube.inter <| measurableSet_family meas (n := fun ξ => (x ξ k).floor)
    (fun a => (Adele.measurable_floor (· = a)).comp (Continuous.measurable (by fun_prop))) measurable_id
  have sub (k : FldInt) : inadmissibleLegs η bad (B * slide (k : Adele)) ⊆ A k := fun ξ h => by
    obtain ⟨c, m, near⟩ := mem_iUnion₂.1 (cover ⟨(ξ, slide (x ξ k - (x ξ k).floor)),
      ⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_legCube h.1), (size_slide_le _).trans (by grw [Adele.norm_sub_floor, angleSize])⟩, rfl⟩)
    refine ⟨h.1, cover' _ (mem_iUnion₂.2 ⟨c, m, ?_⟩)⟩
    simpa [mul_assoc, slide_mul_dil, slide_inv, ← slide_add, x] using h.2 _ near
  have fin := Adele.finite_ball 0 ((dilConst + Adele.cellSize) * R)
  have card : fin.toFinset.card ≤ (Z t).card * M := by
    rify; grw [← ncard_eq_toFinset_card _ fin, ball _ _ (by nlinarith [one_le_dilConst]), mul_pow, fill, ← hM]; exact le_of_eq (by ring)
  have count : ∑ k ∈ Z t, volume (A k) ≤ N * ∑ m ∈ fin.toFinset, volume (b m) := by
    simp only [← lintegral_indicator_one (m _), ← lintegral_indicator_one (meas _)]
    rw [← lintegral_finsetSum _ fun _ _ => measurable_one.indicator (m _),
      ← lintegral_finsetSum _ fun _ _ => measurable_one.indicator (meas _), ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ξ => ?_
    simp only [indicator_apply, Pi.one_apply]; rw [Finset.sum_boole, Finset.sum_boole, ← Nat.cast_mul, Nat.cast_le]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun k => (x ξ k).floor) (fun k h => ?_) _ fun a _ => ?_
    · obtain ⟨z, h, bad⟩ := Finset.mem_filter.1 h
      refine Finset.mem_filter.2 ⟨fin.mem_toFinset.2 (mem_closedBall_zero_iff.2 ((norm_le_insert (x ξ k) _).trans ?_)), bad⟩
      grw [Adele.norm_sub_floor, show ‖x ξ k‖ ≤ _ from norm_mul_le .., val_le_dilConst (norm_exp_neg_le h), short k z]; nlinarith
    rify; grw [← hN, ← ball ((mainLeg ξ).val * a) _ (one_le_mul_of_one_le_of_one_le one_le_dilConst Adele.one_le_cellSize), Nat.cast_le, ← ncard_coe_finset]
    refine ncard_le_ncard (fun k h => ?_) (Adele.finite_ball ..)
    obtain ⟨z, rfl⟩ := Finset.mem_filter.1 h
    grw [mem_preimage, mem_closedBall_iff_norm, ← val_le_dilConst (r := mainLeg ξ) (by simpa using norm_le_of_mem_legCube (Finset.mem_filter.1 z).2.1),
      ← Adele.norm_sub_floor (x ξ k), ← norm_mul_le]
    simp [mul_sub, x, mainLeg_neg, ← mul_assoc]
  have small (m) : volume (b m) ≤ s.card * δ := (vol m).trans_le <| (measure_biUnion_finset_le ..).trans <| by
    simpa using Finset.sum_le_sum fun c (_ : c ∈ s) => l (c * slide (m : Adele))
  have markov (k : FldInt) : ε * Measure.dirac (B * slide (k : Adele)) {B | ε ≤ volume (inadmissibleLegs η bad B)} ≤ volume (A k) := by
    rw [Measure.dirac_apply, indicator_apply]; split_ifs with h
    exacts [by simpa using le_trans h (measure_mono (sub k)), by simp]
  rw [Measure.smul_apply, smul_eq_mul, mul_left_comm, Measure.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
  grw [Finset.sum_le_sum fun k _ => markov k, count, Finset.sum_le_sum fun m _ => small m, Finset.sum_const, nsmul_eq_mul, card]
  exact le_of_eq_of_le (by push_cast; ring) (mul_le_of_le_one_left' (ENNReal.inv_mul_le_one (Z t).card))

theorem fixed (B : G) : Admissible fun _ => .dirac B := by simpa using column B (fun _ => {0}) (C := 1) (.of_forall fun _ => ⟨1, by simp⟩)

end Admissible

def wideLaw (T : ℝ) (A := 6 * Adele.cellSize) : Measure G :=
  (volume (box (fun _ => Adele.inf (algebraMap ℝ _ (2 * T))) T (3 * T ^ 3)))⁻¹ • volume.restrict (markRegion (A * T) (A * (3 * T ^ 3)))

theorem standard_le_wideLaw {T : ℝ} {k : Adele} (o : 1 ≤ T) (l : ‖k‖ ≤ 3 * T ^ 3) (A : Set G) : standard T ((· * slide k) ⁻¹' A) ≤ (wideLaw T) A := by
  simp only [standard, ProbabilityTheory.cond, wideLaw, Measure.smul_apply, Measure.restrict_apply' measurableSet_box, Measure.restrict_apply' measurableSet_markRegion]
  rw [← measure_preimage_mul_right volume (slide k) (A ∩ _), preimage_inter]; gcongr
  have := Adele.one_le_cellSize; have := one_le_pow₀ (n := 3) o
  refine (box_subset_markRegion o (by linarith) ((norm_centre (by linarith)).le)).trans fun g ⟨a, b⟩ => ⟨by rw [mark_mul_slide]; nlinarith, ?_⟩
  grw [angle_mul_slide, norm_add_le]; nlinarith

theorem admissible_wideLaw {T : ℝ → ℝ} (p : ∀ t, 1 ≤ T t) : Admissible fun t => wideLaw (T t) := by
  have (t : ℝ) : SFinite (wideLaw (T t)) := by unfold wideLaw; infer_instance
  obtain ⟨C, h⟩ := exists_markRegion_le (A := dilConst * (6 * Adele.cellSize)) (by nlinarith [one_le_dilConst, Adele.one_le_cellSize])
  refine .of_le (C := C) (ν := fun t => wideLaw (T t) (dilConst * (6 * Adele.cellSize))) fun t => ⟨?_, fun ξ h => Measure.le_iff.2 fun A m => ?_⟩
  · rw [wideLaw, Measure.smul_apply, Measure.restrict_apply_univ]; exact h _ _ (p t) _ (by linarith [one_le_pow₀ (n := 3) (p t)])
  · rw [Measure.map_apply (measurable_mul_const _) m]
    simp only [wideLaw, Measure.smul_apply, Measure.restrict_apply' measurableSet_markRegion]
    rw [← measure_preimage_mul_right volume (dil (mainLeg (-ξ))) (A ∩ _), preimage_inter]; gcongr
    exact fun g k => mul_dil_mem k (norm_exp_neg_le h)

end RankTwoForms.Points.Levels
