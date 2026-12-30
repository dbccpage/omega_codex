import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FactorTests
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Galois Poincare Metric Set

theorem exists_cells (ν : Measure Chern) [IsFiniteMeasure ν] {R δ ρ : ℝ} (pos : 0 < ρ) {Q : Chern → Set Chern → Prop}
    (h : ∀ x, ‖x‖ ≤ R → ∀ s : Finset Chern, ∃ r ∉ s, ball x ρ ⊆ closedBall r δ ∧ ∀ B ⊆ ball x ρ, MeasurableSet B → ν (frontier B) = 0 → Q r B) :
    ∃ C : Cells ν δ, (∀ r ∈ C.rest, R < ‖r‖) ∧ ∀ r ∈ C.names, Q r (C.cell r) := by
  classical
  choose a ha null using fun x : Chern => exists_null_frontier_thickening ν {x} pos
  simp only [thickening_singleton] at null
  obtain ⟨t, sub, cover⟩ := (isCompact_closedBall (0 : Chern) R).elim_nhds_subcover (fun x => ball x (a x)) fun x _ => ball_mem_nhds x (ha x).1
  suffices ∃ C : Cells ν δ, C.rest = (⋃ x ∈ t, ball x (a x))ᶜ ∧ ν (frontier C.rest) = 0 ∧ ∀ r ∈ C.names, Q r (C.cell r) from
    this.imp fun C k => ⟨fun r m => not_le.1 fun l => (k.1 ▸ m) (cover (by simpa)), k.2.2⟩
  clear cover
  induction t using Finset.induction with
  | empty => exact ⟨⟨∅, fun _ => ∅, by simp, by simp, by simp, by simp⟩, by simp [Cells.rest]⟩
  | insert x t _ ih =>
    obtain ⟨C, e, n, q⟩ := ih fun _ m => sub _ (by simp [m])
    obtain ⟨r, new, near, k⟩ := h x (by simpa using sub x) C.names
    set B := ball x (a x) ∩ C.rest
    have m : MeasurableSet B := measurableSet_ball.inter (Finset.measurableSet_biUnion _ fun r _ => C.measurable r).compl
    have l : B ⊆ ball x ρ := inter_subset_left.trans (ball_subset_ball (ha x).2.le)
    have z := null_frontier_inter (null x) n
    have old (s) (m : s ∈ C.names) : Function.update C.cell r B s = C.cell s := Function.update_of_ne (ne_of_mem_of_not_mem m new) ..
    have all {P : Chern → Set Chern → Prop} (p : P r B) (p' : ∀ s ∈ C.names, P s (C.cell s)) : ∀ s ∈ insert r C.names, P s (Function.update C.cell r B s) := by
      simpa +contextual [p, old] using p'
    let C' : Cells ν δ := ⟨insert r C.names, Function.update C.cell r B, fun s => by by_cases s = r <;> simp [*, -e, C.measurable], by
      rw [Finset.coe_insert]
      refine (C.disjoint.mono_on fun s m => (old s m).le).insert fun s m _ => ?_
      rw [old s m, Function.update_self]
      exact disjoint_left.2 fun _ b c => b.2 (mem_biUnion m c), all (P := fun _ B => ν (frontier B) = 0) z C.frontier,
      all (P := fun r B => ∀ g ∈ B, dist r g ≤ δ) (fun g m => mem_closedBall'.1 (near (l m))) C.near⟩
    have e' : C'.rest = (ball x (a x))ᶜ ∩ C.rest := by
      have : C'.rest = Bᶜ ∩ C.rest := by simp +contextual [Cells.rest, C', old]
      rw [this]; ext; simp only [B, mem_inter_iff, mem_compl_iff]; tauto
    exact ⟨C', by simp [e', e], e' ▸ null_frontier_inter (by simpa using null x) n, all (k B l m z) q⟩

theorem exists_name (r : Chern) (s : Finset Chern) {δ : ℝ} (pos : 0 < δ) : ∃ r' ∉ s, dist r' r ≤ δ ∧ ∀ i, r' (1, i) = r (1, i) := by
  obtain ⟨a, m, n⟩ := (Icc_infinite (lt_add_of_pos_right (r (0, 0)) pos)).exists_notMem_finset (s.image (· (0, 0)))
  refine ⟨Function.update r (0, 0) a, fun m => n (Finset.mem_image.2 ⟨_, m, by simp⟩), (dist_pi_le_iff pos.le).2 fun i => ?_, by simp⟩
  rw [Function.update_apply]
  split_ifs with e
  · rw [e, Real.dist_eq, abs_le]; constructor <;> linarith [m.1, m.2]
  · simp [pos.le]

variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] {ι E : Type} [Finite ι] [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k (Fin 2 → E) K} {y : FlatSheafReading Unit F} {Y : Fin 2 → K.Sub ι} {t : Params} {m w c δ : ℝ}

theorem FlatSheafReading.Rounded.rename {V r r'} (h : y.Rounded V Y (t.shift m r) w c δ) (e : ∀ i, r' (1, i) = r (1, i)) : y.Rounded V Y (t.shift m r') w c δ := by
  obtain ⟨P, H, θ, b, i, n, r, h⟩ := h
  refine ⟨P, H, θ, ?_, i, n, by simpa only [Params.shift, e] using r, h⟩
  simp only [Params.shift, e]; cases b; constructor <;> assumption

theorem FlatSheafReading.exists_cells {g : Label K Chern} {R ρ : ℝ} (pos : 0 < ρ) (pos' : 0 < δ) (h : ∀ x : Chern, ‖x‖ ≤ R → ∃ r, dist r x ≤ δ ∧
      ∀ B ⊆ ball x ρ, MeasurableSet B → g.law (frontier B) = 0 → y.Rounded (g B) Y (t.shift m r) w c δ) :
    ∃ C : Cells g.law (3 * δ), (∀ r ∈ C.rest, R < ‖r‖) ∧ ∀ r ∈ C.names, ‖r‖ ≤ R + 3 * δ ∧ y.Rounded (g (C.cell r)) Y (t.shift m r) w c δ := by
  refine Construction.exists_cells _ (lt_min pos pos') (Q := fun r B => ‖r‖ ≤ R + 3 * δ ∧ y.Rounded (g B) Y (t.shift m r) w c δ) fun x l s => ?_
  obtain ⟨r, d, k⟩ := h x l
  obtain ⟨r', n, d', e⟩ := exists_name r s pos'
  refine ⟨r', n, fun z m => mem_closedBall'.2 ?_, fun B b m z => ⟨?_, (k B (b.trans (ball_subset_ball (min_le_left ..))) m z).rename e⟩⟩
  · linarith [dist_triangle4 r' r x z, mem_ball'.1 m, min_le_right ρ δ]
  · linarith [dist_triangle4 r' r x 0, dist_zero_right r', dist_zero_right x]

end GaussianFoundations.Points.Construction
