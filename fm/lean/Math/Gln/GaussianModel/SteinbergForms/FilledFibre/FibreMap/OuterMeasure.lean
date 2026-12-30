import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Defs

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {G : Type} [Group G] {ρ f g : Y.Pt → ℝ} {ε δ τ : ℝ}

def ranks : Submodule ℝ (Y.Pt → ℝ) := .span ℝ ((fun a y => (a y).rank) '' (Y.ring : Set (Y.Pt → Bop K)))

variable {Y}

omit [SteinbergRankThree.Datum] in
@[simp] theorem rank_perm (g : Equiv.Perm Site) (c : Bop K) : (g • c).rank = c.rank := by
  exact (congrArg rk (by simp [Lin.Map.range, Lin.Map.image])).trans ((perm g).rk_eq (Bop.val c).range)

theorem exists_copy {a} (h : a ∈ Y.ring) {β : Type*} [Countable β] {b : β → Y.Pt → Bop K} (k : ∀ j, b j ∈ Y.ring) :
    ∃ g : Equiv.Perm Site, ∀ j y, (a y * g • b j y).rank = (a y).rank * (b j y).rank := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun _ : Unit => h
  obtain ⟨g, p⟩ := Y.exists_off_family c k
  exact ⟨g, fun j y => ((o () y).rank_mul (p j y) disjoint_compl_right).trans (by simp)⟩

theorem rank_mem {a} (h : a ∈ Y.ring) : (fun y => (a y).rank) ∈ ranks Y := Submodule.subset_span ⟨a, h, rfl⟩

theorem const_mem (c : ℝ) : (fun _ => c) ∈ ranks Y := by simpa [Pi.smul_def] using (ranks Y).smul_mem c (rank_mem Y.ring.one_mem)

theorem mul_mem (h : f ∈ ranks Y) (k : g ∈ ranks Y) : f * g ∈ ranks Y := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_le.2 ?_) : ranks Y * ranks Y ≤ ranks Y) (Submodule.mul_mem_mul h k)
  rintro _ ⟨_, ⟨a, h, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩
  obtain ⟨g, e⟩ := exists_copy h fun _ : Unit => k
  simpa [e ()] using! rank_mem (Y.ring.mul_mem h (k.imp fun _ => Y.perm_mem g))

theorem bdd (h : ρ ∈ ranks Y) : Bdd ρ := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, -, rfl⟩ := h; fun_prop
  | zero => exact .const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (Bdd.const c).mul a

theorem move_mem (T : Y.Toric G) (g) (h : ρ ∈ ranks Y) : ρ ∘ T.move g ∈ ranks Y :=
  (Submodule.span_le (p := (ranks Y).comap (.funLeft ℝ ℝ (T.move g)))).2 (by rintro _ ⟨a, ⟨_, m⟩, rfl⟩; exact rank_mem ⟨_, T.move_mem g m⟩) h

theorem mean_eq {v w : Weight Y.Pt} (e : ∀ a ∈ Y.ring, v (fun y => (a y).rank) = w fun y => (a y).rank) (h : ρ ∈ ranks Y) : v ρ = w ρ :=
  LinearMap.eqOn_span (f := v.1) (g := w.1) (Set.forall_mem_image.2 e) h

variable (Y) in
def outer : OuterMeasure Y.Pt := .ofFunction (fun S => ⨅ ρ : {ρ // ρ ∈ ranks Y ∧ 0 ≤ ρ ∧ ∀ᶠ y in Y.large, y ∈ S → 1 ≤ ρ y}, .ofReal (Y.gauss.mean ρ.1)) <|
  nonpos_iff_eq_zero.1 (iInf_le_of_le ⟨fun _ => 0, const_mem 0, le_rfl, by simp⟩ (by simp))

theorem outer_le (h : ρ ∈ ranks Y) (p : ∀ y, 0 ≤ ρ y) (t : 0 < τ) : outer Y {y | τ ≤ ρ y} ≤ .ofReal (Y.gauss.mean ρ / τ) :=
  (OuterMeasure.ofFunction_le _).trans (iInf_le_of_le ⟨fun y => ρ y / τ, mul_mem h (const_mem τ⁻¹), fun y => div_nonneg (p y) t.le,
    .of_forall fun _ => (one_le_div t).2⟩ (by simp))

theorem ae_le_large : ae (outer Y) ≤ Y.large := fun _ m => nonpos_iff_eq_zero.1 <|
  (OuterMeasure.ofFunction_le _).trans (iInf_le_of_le ⟨fun _ => 0, const_mem 0, le_rfl, eventually_of_mem m fun _ a b => (b a).elim⟩ (by simp))

structure Typical (w : Weight Y.Pt) : Prop where
  mean_eq {ρ : Y.Pt → ℝ} : ρ ∈ ranks Y → w ρ = Y.gauss.mean ρ
  le {ρ : ℕ → Y.Pt → ℝ} {c} : (∀ k, ρ k ∈ ranks Y ∧ 0 ≤ ρ k) → (∀ N, ∑ k ∈ .range N, w (ρ k) ≤ c) → w.prob {y | ∃ k, 1 ≤ ρ k y} ≤ c
  large : w.ae ≤ Y.large

def IsLoeb (T : Y.Toric G) : Prop := ∀ b r, Typical (T.vertex b r).mean

namespace Typical
variable {w : Weight Y.Pt} (h : Typical w)
include h

theorem isMean : w.IsMean := ⟨(h.mean_eq (const_mem 1)).trans (by simp)⟩

protected theorem move (T : Y.Toric G) (g) : Typical (w.map (T.move g)) where
  mean_eq m := (h.mean_eq (move_mem T g m)).trans (Map.mean_eq (v := Y.gauss.mean.map (T.move g)) (fun _ ⟨_, m⟩ => T.rank_move m g) m)
  le m := h.le fun k => ⟨move_mem T g (m k).1, fun y => (m k).2 (T.move g y)⟩
  large := (w.ae_map _).trans_le ((T.tendsto_move g).mono_left h.large)

theorem prob_le {S} (p : 0 ≤ ε) (l : outer Y S ≤ .ofReal ε) : w.prob S ≤ ε := le_of_forall_gt_imp_ge_of_dense fun c lt => by
  obtain ⟨d, εd, dc⟩ := exists_between lt
  replace l := l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 εd)
  simp only [outer, OuterMeasure.ofFunction_apply, iInf_lt_iff] at l
  obtain ⟨t, sub, l⟩ := l
  obtain ⟨η, η0, sum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.ofReal_pos.2 (sub_pos.2 dc)).ne' ℕ
  choose ρ le using fun k => iInf_lt_iff.1 (ENNReal.lt_add_right ((ENNReal.le_tsum k).trans_lt l).ne_top (η0 k).ne')
  refine (w.prob_mono_ae (((eventually_countable_forall.2 fun k => (ρ k).2.2.2).filter_mono h.large).mono fun y l m => (Set.mem_iUnion.1 (sub m)).imp l)).trans
    (h.le (fun k => ⟨(ρ k).2.1, (ρ k).2.2.1⟩) fun N => ?_)
  simp only [h.mean_eq (ρ _).2.1]
  rw [← ENNReal.ofReal_le_ofReal_iff (p.trans lt.le), ENNReal.ofReal_sum_of_nonneg fun k _ => Y.gauss.mean.nonneg (ρ k).2.2.1 (bdd (ρ k).2.1)]
  refine (ENNReal.sum_le_tsum _).trans ((ENNReal.tsum_le_tsum fun k => (le k).le).trans ?_)
  grw [ENNReal.tsum_add, l, sum, ← ENNReal.ofReal_add (p.trans εd.le) (sub_nonneg.2 dc.le), add_sub_cancel]

theorem ae_le : w.ae ≤ ae (outer Y) := fun _ m => w.ae_iff.2 ((h.prob_le le_rfl ((mem_ae_iff.1 m).trans_le zero_le)).antisymm (w.prob_nonneg _))

end Typical

theorem IsLoeb.gauss {T : Y.Toric G} (h : IsLoeb T) : Typical Y.gauss.mean := T.vertex_zero ▸ h 1 0

structure Small (ε : ℝ) (f : Y.Pt → ℝ) : Prop where
  nonneg : 0 ≤ ε
  le : outer Y {y | ε < f y} ≤ .ofReal ε

namespace Small

theorem of_le (p : 0 ≤ ε) (h : ∀ y, f y ≤ ε) : Small ε f := ⟨p, by simp [(h _).not_gt]⟩

theorem mono_ae (h : Small ε f) (l : ∀ᶠ y in ae (outer Y), g y ≤ f y) : Small ε g :=
  ⟨h.1, (measure_mono_ae (l.mono fun _ l m => lt_of_lt_of_le m l)).trans h.2⟩

theorem mono (h : Small ε f) (l : ∀ y, g y ≤ f y) : Small ε g := h.mono_ae (.of_forall l)

theorem weaken (h : Small ε f) (l : ε ≤ δ) : Small δ f := ⟨h.1.trans l, (measure_mono fun _ => l.trans_lt).trans (h.2.trans (by gcongr))⟩

theorem add (h : Small ε f) (k : Small δ g) : Small (ε + δ) fun y => f y + g y := ⟨add_nonneg h.1 k.1, by
  grw [ENNReal.ofReal_add h.1 k.1, ← h.2, ← k.2, ← measure_union_le]
  exact measure_mono fun y (m : ε + δ < f y + g y) => (lt_or_lt_of_add_lt_add m :)⟩

theorem halves {e : Y.Pt → ℝ} (h : Small (ε / 2) f) (k : Small (ε / 2) g) (l : ∀ y, e y ≤ f y + g y) : Small ε e := add_halves ε ▸ (h.add k).mono l

theorem of_mean (h : ρ ∈ ranks Y) (p : ∀ y, 0 ≤ ρ y) (e : 0 < ε) (l : Y.gauss.mean ρ ≤ ε * ε) : Small ε ρ :=
  ⟨e.le, (measure_mono fun _ m => le_of_lt (α := ℝ) m).trans ((outer_le h p e).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 l)))⟩

theorem prob_le {w} (h : Small ε f) (t : Typical w) : w.prob {y | ε < f y} ≤ ε := t.prob_le h.1 h.2

theorem mean_le {w C} (h : Small ε f) (t : Typical w) (p : 0 ≤ C) (l : ∀ y, f y ≤ C) (b : Bdd f := by fun_prop) : w f ≤ (1 + C) * ε := by
  have := t.isMean
  have := w.le_add_prob (f := f) (g := fun _ => ε) (c := C) {y | ε < f y} (fun y => le_of_not_gt (b := ε) (a := f y)) fun y _ => le_add_of_nonneg_of_le h.1 (l y)
  simp at this; nlinarith [h.prob_le t]

theorem ae (h : ∀ ε > 0, Small ε f) : ∀ᶠ y in ae (outer Y), f y ≤ 0 := by
  have this {c : ℝ} (p : 0 < c) : ∀ᶠ y in MeasureTheory.ae (outer Y), f y ≤ c := nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε e _ =>
    (measure_mono fun y m => (min_le_left c ε).trans_lt (not_le.1 m)).trans ((h _ (lt_min p e)).2.trans (by simp))
  exact (ae_all_iff.2 fun k => this (Nat.one_div_pos_of_nat (n := k))).mono fun _ => ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_limit {X : Type*} [MetricSpace X] [CompleteSpace X] {A : ℕ → Y.Pt → X} (h : ∀ k, Small ((1 / 2) ^ k) fun y => dist (A k y) (A (k + 1) y)) :
    ∃ B : Y.Pt → X, ∀ k, Small (2 * (1 / 2) ^ k) fun y => dist (A k y) (B y) := by
  refine ⟨fun y => @limUnder _ _ _ ⟨A 0 y⟩ atTop (A · y), fun k => ⟨by positivity, ?_⟩⟩
  refine (measure_mono (t := ⋃ j, {y | (1 / 2) ^ (j + k) < dist (A (j + k) y) (A (j + k + 1) y)}) fun y m => by_contra fun o => ?_).trans
    ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => (h _).2).trans ?_))
  · have d (j) : dist (A (j + k) y) (A (j + 1 + k) y) ≤ (1 / 2) ^ k * (1 / 2) ^ j := by
      rw [← pow_add, add_comm k, add_right_comm]; exact not_lt.1 fun l => o (Set.mem_iUnion.2 ⟨j, l⟩)
    obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun j => A (j + k) y) _ _ one_half_lt_one d)
    have := dist_le_of_le_geometric_of_tendsto₀ _ _ one_half_lt_one d t
    rw [zero_add, ← ((tendsto_add_atTop_iff_nat (f := (A · y)) k).1 t).limUnder_eq] at this
    exact (this.trans_eq (by ring)).not_gt m
  · simp only [pow_add]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_right _), tsum_mul_right, tsum_geometric_two]

end SteinbergForms.Filling.Map.Small
