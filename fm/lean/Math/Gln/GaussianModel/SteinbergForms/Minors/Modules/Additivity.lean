import Gln.GaussianModel.SteinbergForms.Minors.Modules.Hypotheses
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
namespace SteinbergForms.Minors
open Filter Topology MeasureTheory Set Function
open SteinbergRankThree.Bundles (IsUnitFn)

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {A : Set LeafGroup}

@[simps] def Edge.inter (e : Edge ι) (h : MeasurableSet A) : Edge ι :=
  ⟨e.a, e.b, e.ne, e.U ∩ A, e.measurable.inter h, e.bounded.closure_of_subset (inter_subset_left.trans subset_closure), e.sparse.mono le_rfl inter_subset_left⟩

theorem Germ.res_divisor_pow (o : Germ ι) (e : Edge ι) (h : MeasurableSet A) {k} (n : k ≠ 0) :
    o.res (divisor e) ^ k = o.res (divisor (e.inter h)) ^ k + o.res (divisor (e.inter h.compl)) ^ k := by
  have gap (g z) : e.gap g z = (e.inter h).gap g z * (e.inter h.compl).gap g z ∧ ((e.inter h).gap g z = 1 ∨ (e.inter h.compl).gap g z = 1) := by
    obtain ⟨δ, far⟩ := e.exists_nearest (e.sparse.mono le_sup_right le_rfl) g z
    have k {A} (h : MeasurableSet A) := (e.inter h).prod_eq (g := g) (z := z) isKernel_gap fun γ p => far γ p.1
    simp only [Edge.gap, k, e.prod_eq isKernel_gap far]
    by_cases c : shift (g e.a) (g e.b) δ ∈ A <;> by_cases d : shift (g e.a) (g e.b) δ ∈ e.U <;> simp [Edge.parts, c, d]
  let t : Lines ι := ⟨_, twist_mem e⟩
  let l (e : Edge ι) : Lines ι := ⟨_, graph_mem e⟩
  have twist {A} (h : MeasurableSet A) : (e.inter h).twist = e.twist := rfl
  have add := o.res_eq_zero.2 (Ideal.subset_span (.apart (k := 1) (fun _ => l e + t) (fun _ => l (e.inter h) + l (e.inter h.compl)) _ (fun _ => IsUnitFn.one.1)
    (fun _ => .inr .one) (.of_forall fun g z _ => by simp [l, t, twist, (gap g z).1]; constructor <;> ring_nf; rfl)))
  have mul := o.res_eq_zero.2 (Ideal.subset_span (.apart (fun _ => t) ![l (e.inter h), l (e.inter h.compl)] _ (fun _ => IsUnitFn.one.1) (fun _ => .inr .one)
    (.of_forall fun g z _ => by simpa [l, t, twist, e.twist_pos, (e.twist_pos g z).ne', Edge.gap_le_one] using (gap g z).2)))
  simp only [divisor, twist, Fin.prod_univ_one, Fin.prod_univ_two, map_mul, map_sub, map_add, res_X, Matrix.cons_val, l, t] at add mul ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n
  have key {x y z : o.R} (a : x = y + z) (b : y * z = 0) (k) : x ^ (k + 1) = y ^ (k + 1) + z ^ (k + 1) := by
    induction k with
    | zero => simpa
    | succ k h => rw [pow_succ, h, a]; linear_combination (y ^ k + z ^ k) * b
  exact key (by linear_combination -add) mul k

namespace Modules

theorem exists_null_frontier {u : LeafGroup} (h : A ∈ 𝓝 u) : ∃ U ⊆ A, IsOpen U ∧ u ∈ U ∧ volume (frontier U) = 0 := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric LeafGroup
  obtain ⟨ε, q, s⟩ := (@Metric.mem_nhds_iff LeafGroup this ..).1 h
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening volume {u} q
  exact ⟨Metric.ball u r, (Metric.ball_subset_ball m.2.le).trans s, Metric.isOpen_ball, Metric.mem_ball_self m.1, by simpa using z⟩

variable {χ : Poly ι →ₗ[ℝ] ℝ} {p : κ × Fin 2 → ι} {k : (κ → LeafGroup) → ℝ}

theorem NearNumbers.continuous (h : NearNumbers χ p k) (ne : ∀ i, p (i, 0) ≠ p (i, 1)) : Continuous k := Metric.continuous_iff'.2 fun u ε q => by
  obtain ⟨N, n, a⟩ := h.1 u (ε / 3) (by positivity)
  filter_upwards [set_pi_mem_nhds finite_univ fun i _ => eventually_mem_nhds_iff.2 (n i)] with v near
  obtain ⟨M, m, b⟩ := h.1 v (ε / 3) (by positivity)
  choose C c mem using fun i => exists_compact_mem_nhds (v i)
  choose S s sparse using fun i => (eventually_sparse graphSpread (v i)).exists_mem_of_smallSets
  choose U sub o mem z using fun i => exists_null_frontier (inter_mem (inter_mem (near i trivial) (m i)) (inter_mem (mem i) (s i)))
  let e (i) : Edge ι := ⟨_, _, ne i, U i, (o i).measurableSet, (c i).closure_of_subset fun _ h => (sub i h).2.1, (sparse i).mono le_rfl fun _ h => (sub i h).2.2⟩
  have pos : 0 < ∏ i, volume.real (e i).U := Finset.prod_pos fun i _ =>
    ENNReal.toReal_pos ((o i).measure_ne_zero _ ⟨_, mem i⟩) (measure_ne_top_of_subset subset_closure (e i).bounded.measure_ne_top)
  have ⟨_, _⟩ := abs_le.1 (a e (fun i => ⟨z i, rfl, rfl⟩) fun i _ h => (sub i h).1.1)
  have ⟨_, _⟩ := abs_le.1 (b e (fun i => ⟨z i, rfl, rfl⟩) fun i _ h => (sub i h).1.2)
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

theorem NearNumbers.hasNumbers (h : NearNumbers χ p k) (cycle : IsCycle χ) (ne : ∀ i, p (i, 0) ≠ p (i, 1)) : Continuous k ∧ HasNumbers χ p k := by
  classical
  have cont := h.continuous ne
  obtain ⟨N, n, low⟩ := h.2
  refine ⟨cont, {U | volume (frontier U) = 0 ∧ ∃ u, ∀ g ∈ U, u⁻¹ * g ∈ N},
    fun u => ⟨_, (continuous_const_mul u⁻¹).tendsto' u 1 (by simp) n, fun _ s _ z => ⟨z, u, s⟩⟩, fun e mem => ?_⟩
  have good (i) := (mem i).imp_left And.left
  refine ⟨eq_of_forall_dist_le fun δ q => ?_, low e good (mem · |>.1.2)⟩
  let box (e : κ → Edge ι) := univ.pi fun i => (e i).U
  have compact (e : κ → Edge ι) := isCompact_univ_pi fun i => (e i).bounded
  have int {k : _ → ℝ} (c : Continuous k) (e) : IntegrableOn k (box e) := (c.continuousOn.integrableOn_compact (compact e)).mono_set (pi_mono fun _ _ => subset_closure)
  let Φ (e : κ → Edge ι) := χ (∏ i, divisor (e i) ^ (2 * m)) - ∫ u in box e, k u
  have cut {k : _ → ℝ} (c : Continuous k) (e i) {A} (a : MeasurableSet A) :
      ∫ u in box e, k u = (∫ u in box (update e i ((e i).inter a)), k u) + ∫ u in box (update e i ((e i).inter a.compl)), k u := by
    have k {A} (a : MeasurableSet A) : box (update e i ((e i).inter a)) = box e ∩ (· i) ⁻¹' A := by
      ext u; simp only [box, mem_inter_iff, mem_univ_pi, forall_update_iff e fun j f => u j ∈ f.U, Edge.inter_U]; grind
    rw [k, k]; exact (integral_inter_add_sdiff (measurable_pi_apply i a) (int c e)).symm
  have add (e i) {A} (a : MeasurableSet A) : Φ e = Φ (update e i ((e i).inter a)) + Φ (update e i ((e i).inter a.compl)) := by
    simp only [Φ]; rw [cut cont e i a, sub_add_sub_comm, sub_left_inj, ← sub_eq_zero, ← map_add, ← map_sub]
    exact cycle.bounded.eq_zero fun o => by
      simp only [apply_update fun _ f => divisor f ^ (2 * m), Finset.prod_update_of_mem (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.erase_eq]
      simp [o.res_divisor_pow (e i) a (NeZero.ne (2 * m)), add_mul]
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt q (2 * volume.real (box e))
  choose M near le using fun u => h.1 u ε q
  choose L mem osc using fun u => show ∃ L : κ → _, (∀ i, L i ∈ 𝓝 (u i)) ∧ ∀ v ∈ univ.pi L, ‖k v - k u‖ ≤ ε by
    obtain ⟨_, L, a, b⟩ := mem_pi'.1 (nhds_pi (a := u) ▸ cont.tendsto u (Metric.closedBall_mem_nhds _ q))
    exact ⟨L, a, fun _ m => b fun i _ => m i trivial⟩
  choose U sub o mem z using fun u i => exists_null_frontier (inter_mem (near u i) (mem u i))
  obtain ⟨t, -, cover⟩ := (compact e).elim_nhds_subcover _ fun u _ => set_pi_mem_nhds finite_univ fun i _ => (o u i).mem_nhds (mem u i)
  suffices ∀ (s : Finset _) (f : κ → Edge ι), (∀ i, (volume (frontier (f i).U) = 0 ∧ (f i).a = p (i, 0) ∧ (f i).b = p (i, 1)) ∧ (f i).U ⊆ (e i).U ∧
      ∀ u ∈ t, (u, i) ∉ s → (f i).U ⊆ U u i ∨ (f i).U ⊆ (U u i)ᶜ) → |Φ f| ≤ ∫ _ in box f, 2 * ε from
    (this (t ×ˢ .univ) e (by simp +contextual [good])).trans (by simp; linarith)
  intro s
  induction s using Finset.induction_on with intro f h
  | empty =>
    by_cases! c : ∃ i, (f i).U = ∅
    · obtain ⟨i, c⟩ := c
      have k {A} (a : MeasurableSet A) : (f i).inter a = f i := by simp only [Edge.inter, inter_eq_left.2 (c.trans_subset A.empty_subset)]
      rw [show Φ f = 0 by simpa [k] using add f i .univ, abs_zero]; positivity
    choose v w using c
    obtain ⟨u, a, b⟩ := mem_iUnion₂.1 (@cover v fun i _ => subset_closure ((h i).2.1 (w i)))
    have k (i) := (((h i).2.2 u a (by simp)).resolve_right (· (w i) (b i trivial))).trans (sub u i)
    have a := le u f (h · |>.1) fun i _ m => (k i m).1
    have b := norm_setIntegral_le_of_norm_le_const (s := box f) ((measure_mono (pi_mono fun _ _ => subset_closure)).trans_lt ((compact f).measure_lt_top (μ := volume)))
      fun v m => osc u v fun i t => (k i (m i t)).2
    rw [show ∏ i, volume.real (f i).U = volume.real (box f) by simp [box, Measure.real, volume_pi_pi]] at a
    rw [integral_sub (int cont f) (int continuous_const f)] at b
    simp only [setIntegral_const, smul_eq_mul, Real.norm_eq_abs, abs_le, Φ] at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  | insert x s _ ih =>
    obtain ⟨u, i⟩ := x
    have k {A} (a : MeasurableSet A) (z : volume (frontier A) = 0) (c : A = U u i ∨ A = (U u i)ᶜ) := ih (update f i ((f i).inter a)) fun j => by
      obtain ⟨g, l, h⟩ := h j
      obtain rfl | n := eq_or_ne j i
      swap; · simpa [n, g, l] using h
      rw [update_self]
      refine ⟨g.imp_left (null_frontier_inter · z), inter_subset_left.trans l, fun v a b => ?_⟩
      obtain rfl | n := eq_or_ne v u
      exacts [c.imp inter_subset_right.trans_eq inter_subset_right.trans_eq, (h v a (by simp [n, b])).imp inter_subset_left.trans inter_subset_left.trans]
    have a := (o u i).measurableSet
    grw [add f i a, cut continuous_const f i a, abs_add_le, k a (z u i) (.inl rfl), k a.compl (by simp [z]) (.inr rfl)]

end Modules
end SteinbergForms.Minors
