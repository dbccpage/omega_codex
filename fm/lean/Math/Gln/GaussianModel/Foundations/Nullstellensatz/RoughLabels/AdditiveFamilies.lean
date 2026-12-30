import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Metric MeasureTheory

variable {L L' : Lin} {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {e e' : Set T → L.Sub Unit} {V V' : Set T}

theorem Unions.mono (h : Unions e) (m : MeasurableSet V) (m' : MeasurableSet V') (l : V ⊆ V') : e V ≤ e V' := by
  rw [← union_eq_right.2 l, h m m']; exact le_sup_left

theorem Unions.comap (h : Unions e) {f : T → U} (m : Measurable f) : Unions fun V => e (f ⁻¹' V) := fun _ _ a b => h (m a) (m b)

variable [Ranked L] [Ranked L']

theorem Unions.emb (h : Unions e) (φ : Emb L L') : Unions fun V => φ (e V) := fun _ _ a b => by simp [h a b]

theorem unions_label (u : Label L T) : Unions u := fun _ _ => u.union

variable [MetricSpace T] [BorelSpace T] [MetricSpace U] [BorelSpace U] {u u' : Label L T}

theorem tendsto_cthickening (u : Label L T) (c : IsClosed V) : Tendsto (fun r => u (cthickening r V)) (𝓝 0) (𝓝 (u V)) := by
  have t := (ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_cthickening_of_isClosed (μ := u.law) ⟨1, one_pos, by simp⟩ c)
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_sub_nhds_zero_iff.2 t).congr fun r => ?_)
  rw [dist_comm, dist_of_le (u.mono isClosed_cthickening.measurableSet (self_subset_cthickening V)), u.rk_eq c.measurableSet,
    u.rk_eq isClosed_cthickening.measurableSet]; rfl

theorem exists_cells (μ : Measure T) [SFinite μ] (c : IsClosed V) :
    ∃ W : ℕ → Set T, (∀ n, W n ∈ Label.cells μ) ∧ (∀ n, V ⊆ W n) ∧ ∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V := by
  obtain ⟨r, z, h⟩ := exists_null_frontiers_thickening μ V
  refine ⟨fun n => thickening (r n) V, fun n => ⟨isOpen_thickening.measurableSet, (h n).2⟩, fun n => self_subset_thickening (h n).1 V, fun t => ?_⟩
  by_cases m : t ∈ V
  · exact .of_forall fun n => iff_of_true (self_subset_thickening (h n).1 V m) m
  · exact (z.eventually (eventually_notMem_thickening_of_infEDist_pos (c.closure_eq.symm ▸ m))).mono fun n k => iff_of_false k m

theorem in_of_closed {P : Class L} (c : P.Closed) (h : ∀ V, IsClosed V → P (u V)) : u.In P := by
  have k V (m : V ∈ Label.cells u.law) : P (u V) := by
    rw [eq_of_le_of_rk_le (u.mono isClosed_closure.measurableSet (subset_closure (s := V)))]; exact h _ isClosed_closure
    simp [u.rk_eq m.1, u.rk_eq isClosed_closure.measurableSet, Measure.real, measure_closure_of_null_frontier m.2]
  exact u.in_of_generators (Label.generate_cells u.law) c fun V m => ⟨k V m, k _ ((Label.isSetAlgebra_cells _).compl_mem m)⟩

theorem exists_rounding (T : Type*) [MeasurableSpace T] [MetricSpace T] [BorelSpace T] [CompactSpace T] [Nonempty T] {η : ℝ} (h : 0 < η) :
    ∃ f : SimpleFunc T T, ∀ t, dist (f t) t ≤ η := by
  let d := TopologicalSpace.denseSeq T
  obtain ⟨s, k⟩ := isCompact_univ.elim_finite_subcover (fun n => ball (d n) η) (fun _ => isOpen_ball) fun t _ =>
    mem_iUnion.2 ((TopologicalSpace.denseRange_denseSeq T).exists_dist_lt t h)
  refine ⟨SimpleFunc.nearestPt d (s.sup id), fun t => ?_⟩
  obtain ⟨n, m, l⟩ := mem_iUnion₂.1 (k (mem_univ t))
  have := SimpleFunc.edist_nearestPt_le d t (Finset.le_sup (f := id) m)
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
  exact this.trans (mem_ball'.1 l).le

structure Agrees (e : Set T → L.Sub Unit) (u : Label L T) : Prop where
  unions : Unions e
  top : e univ = ⊤
  le {V : Set T} : IsClosed V → e V ≤ u V

namespace Agrees

theorem of_cells (h : Unions e) (k : ∀ V ∈ Label.cells u.law, u V = e V) : Agrees e u := by
  refine ⟨h, by simp [← k univ ⟨.univ, by simp⟩], fun {V} c => ?_⟩
  obtain ⟨W, m, l, t⟩ := exists_cells u.law c
  exact ge_of_tendsto' (u.tendsto (fun n => (m n).1) c.measurableSet t) fun n => k _ (m n) ▸ h.mono c.measurableSet (m n).1 (l n)

theorem le_closure (h : Agrees e u) (m : MeasurableSet V) : e V ≤ u (closure V) :=
  (h.unions.mono m isClosed_closure.measurableSet subset_closure).trans (h.le isClosed_closure)

theorem cell (h : Agrees e u) (m : V ∈ Label.cells u.law) : e V = u V := by
  have k V (m : V ∈ Label.cells u.law) : e V ≤ u V := by
    rw [eq_of_le_of_rk_le (u.mono isClosed_closure.measurableSet (subset_closure (s := V)))]; exact h.le_closure m.1
    simp [u.rk_eq m.1, u.rk_eq isClosed_closure.measurableSet, Measure.real, measure_closure_of_null_frontier m.2]
  have t := h.unions m.1 m.1.compl
  rw [union_compl_self, h.top] at t
  refine eq_of_le_of_inf_le_of_le_sup (z := u Vᶜ) (k V m) (by simp [(u.isCompl m.1).inf_eq_bot]) (le_top.trans ?_)
  exact t ▸ sup_le_sup_left (k _ ((Label.isSetAlgebra_cells _).compl_mem m)) _

theorem ge (h : Agrees e u) (o : IsOpen V) : u V ≤ e V := by
  obtain ⟨W, m, l, t⟩ := exists_cells u.law o.isClosed_compl
  have := u.tendsto_compl (fun n => (m n).1) o.measurableSet.compl t
  rw [compl_compl] at this
  exact le_of_tendsto' this fun n => h.cell ((Label.isSetAlgebra_cells _).compl_mem (m n)) ▸
    h.unions.mono (m n).1.compl o.measurableSet (compl_subset_comm.1 (l n))

theorem unique (h : Agrees e u) (h' : Agrees e u') : u = u' := by
  have k V (m : V ∈ Label.cells (u.law + u'.law)) : u V = u' V := by
    have := add_eq_zero.1 (show u.law _ + u'.law _ = 0 from m.2)
    rw [← h.cell ⟨m.1, this.1⟩, h'.cell ⟨m.1, this.2⟩]
  exact Label.ext_of_generators (Label.generate_cells _) fun V m => ⟨k V m, k _ ((Label.isSetAlgebra_cells _).compl_mem m)⟩

theorem map (h : Agrees e u) {f : T → U} (c : Continuous f) : Agrees (fun V => e (f ⁻¹' V)) (u.map f c.measurable) :=
  ⟨h.unions.comap c.measurable, h.top, fun k => by simpa [k.measurableSet] using h.le (k.preimage c)⟩

variable [Complete L] [CompactSpace T] [CompactSpace U]

protected theorem «exists» (h : Unions e) (top : e univ = ⊤) (d : ∀ V, MeasurableSet V → e V ⊓ e Vᶜ = ⊥) : ∃ u : Label L T, Agrees e u := by
  classical
  have bot : e ∅ = ⊥ := by simpa [top] using d ∅ .empty
  have : Nonempty T := by
    by_contra! n; rw [univ_eq_empty_iff.2 n, bot] at top; simpa [rk_bot] using congrArg rk top
  have add {V V'} (m : MeasurableSet V) (m' : MeasurableSet V') (k : Disjoint V V') : rk (e (V ∪ V')) = rk (e V) + rk (e V') := by
    rw [← rk_sup_add_inf, le_bot_iff.1 ((inf_le_inf_left _ (h.mono m' m.compl k.subset_compl_left)).trans (d V m).le), h m m', rk_bot, add_zero]
  have law (f : SimpleFunc T T) : ∃ μ : ProbabilityMeasure T, ∀ V, (μ : Measure T) V = .ofReal (rk (e (f ⁻¹' V))) := by
    have k V (s : Finset T) : (∑ t ∈ s, ENNReal.ofReal (rk (e (f ⁻¹' {t}))) • Measure.dirac t) V = .ofReal (rk (e (f ⁻¹' (s ∩ V)))) := by
      induction s using Finset.induction with
      | empty => simp [bot, rk_bot]
      | insert t s n ih =>
        rw [Finset.sum_insert n, Measure.add_apply, ih, Finset.coe_insert]
        by_cases m : t ∈ V
        · rw [insert_inter_of_mem m, insert_eq, preimage_union, add (f.measurableSet_preimage _) (f.measurableSet_preimage _)
            (.preimage _ (by simp [n])), ENNReal.ofReal_add] <;> simp [m]
        · simp [insert_inter_of_notMem m, m]
    replace k V := k V f.range
    simp only [SimpleFunc.coe_range, preimage_range_inter] at k
    exact ⟨⟨_, ⟨(k univ).trans (by simp [top])⟩⟩, k⟩
  choose f near using fun n : ℕ => exists_rounding T (Nat.one_div_pos_of_nat (n := n))
  choose ν hν using fun n => law (f n)
  obtain ⟨μ, -, t⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map ν) (by simp)
  have le {V} (m : MeasurableSet V) : rk (e V) ≤ (μ : Measure T).real (closure V) := by
    refine (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 (ge_of_tendsto (x := 𝓝[>] 0)
      ((tendsto_measure_cthickening ⟨1, one_pos, by simp⟩).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun r p => ?_))
    refine le_trans (le_limsup_of_frequently_le' (Eventually.frequently ?_)) (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (μs := ν) (L := (Ultrafilter.of atTop).1) t isClosed_cthickening)
    filter_upwards [Ultrafilter.of_le _ (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (mem_Ioi.1 p))] with n l
    rw [hν]; gcongr
    exact h.mono m ((f n).measurableSet_preimage _) fun t x => mem_cthickening_of_dist_le _ t _ _ x ((near n t).trans l)
  obtain ⟨u, q, k⟩ := Label.exists_of_algebra (μ : Measure T) (Label.isSetAlgebra_cells (μ : Measure T)) (Label.generate_cells _) e
    (fun _ a _ b => h a.1 b.1) fun V m => by
      have a := le m.1; have b := le m.1.compl; have c := add m.1 m.1.compl disjoint_compl_right
      rw [Measure.real, measure_closure_of_null_frontier (by simpa using m.2), ← Measure.real] at a b
      rw [probReal_compl_eq_one_sub m.1] at b
      simp only [union_compl_self, top, rk_top, Nat.card_unique, Nat.cast_one] at c; linarith
  exact ⟨u, .of_cells h (q ▸ k)⟩

theorem exists_joint {e : Set (T × U) → L.Sub Unit} {v : Label L U} (h : Unions e) (top : e univ = ⊤)
    (a : ∀ V, IsClosed V → e (Prod.fst ⁻¹' V) ≤ u V) (b : ∀ V, IsClosed V → e (Prod.snd ⁻¹' V) ≤ v V) :
    ∃ w : Label L (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v ∧ Agrees e w := by
  have A : Agrees _ u := ⟨h.comap measurable_fst, top, a _⟩
  have B : Agrees _ v := ⟨h.comap measurable_snd, top, b _⟩
  have box {V W} (m : MeasurableSet V) (m' : MeasurableSet W) : e (V ×ˢ W) ≤ e (Prod.snd ⁻¹' W) ⊓ e (Prod.fst ⁻¹' V) :=
    le_inf (h.mono (m.prod m') (measurable_snd m') fun _ => And.right) (h.mono (m.prod m') (measurable_fst m) fun _ => And.left)
  have pow (X : L.Sub Unit) : X.pow Unit = X := by ext; simp
  have inv W (w : W ∈ Label.cells v.law) : u.Inv (v W) := fun V m => by
    refine measurable_induction (P := fun V => u.Cuts V (v W)) (Label.generate_cells u.law) (fun V m => (Label.cuts_iff m.1).2 ?_)
      ((Label.cuts_iff .empty).2 (by simp)) (fun _ _ c => c.compl) (fun _ _ m m' => .union m m') (fun X V x m t c => (Label.cuts_iff m).2 ?_) m
    · rw [pow, pow, ← A.cell m, ← A.cell ((Label.isSetAlgebra_cells _).compl_mem m), ← B.cell w]
      refine le_trans ?_ (sup_le_sup (box m.1 w.1) (box m.1.compl w.1))
      rw [← h (m.1.prod w.1) (m.1.compl.prod w.1), ← union_prod, union_compl_self, univ_prod]
    · simp only [Label.cuts_iff (x _), pow] at c ⊢
      exact ge_of_tendsto' ((tendsto_const_nhds.inf_nhds (u.tendsto x m t)).sup_nhds (tendsto_const_nhds.inf_nhds (u.tendsto_compl x m t))) c
  have c : u.Commute v := v.in_of_generators (Label.generate_cells v.law) u.closed_inv fun V m =>
    ⟨inv V m, inv _ ((Label.isSetAlgebra_cells _).compl_mem m)⟩
  obtain ⟨w, rfl, rfl⟩ := c.exists_joint
  refine ⟨w, rfl, rfl, h, top, fun {C} c => ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_cthickening w c).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun r p => ?_)⟩
  suffices ∃ W, MeasurableSet W ∧ C ⊆ W ∧ e W ≤ w (cthickening r C) from let ⟨W, m, l, k⟩ := this; (h.mono c.measurableSet m l).trans k
  refine c.isCompact.induction_on (p := fun D => ∃ W, MeasurableSet W ∧ D ⊆ W ∧ e W ≤ w (cthickening r C))
    ⟨∅, .empty, le_rfl, (a ∅ isClosed_empty).trans (by simp)⟩ (fun _ _ l ⟨W, m, s, k⟩ => ⟨W, m, l.trans s, k⟩)
    (fun _ _ ⟨W, m, s, k⟩ ⟨W', m', s', k'⟩ => ⟨_, m.union m', union_subset_union s s', h m m' ▸ sup_le k k'⟩) fun x m =>
    ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x p), _, measurableSet_closedBall, le_rfl, ?_⟩
  refine le_trans ?_ (w.mono isClosed_cthickening.measurableSet (closedBall_subset_cthickening m r))
  rw [← closedBall_prod_same]
  refine (box measurableSet_closedBall measurableSet_closedBall).trans ((inf_le_inf (b _ isClosed_closedBall) (a _ isClosed_closedBall)).trans ?_)
  rw [Label.map_apply _ measurableSet_closedBall, Label.map_apply _ measurableSet_closedBall, inf_comm,
    ← w.inter (measurable_fst measurableSet_closedBall) (measurable_snd measurableSet_closedBall)]; rfl

end Agrees
end GaussianFoundations.Nullstellensatz
