import Gln.GaussianModel.Foundations.Lines.Graph.Summands

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines.Grading
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L κ : Type} [CompleteLattice L] [Legs Λ L] {S : Set Λ} {Z : L}
  {E : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {s t u : Set E}

structure Boxes (S : Set Λ) (μ : Measure E) (box : κ → Set E) (e : κ → L) : Prop where
  lies (k : κ) : Lies S (e k)
  measurable (k : κ) : MeasurableSet (box k)
  bounded (k : κ) : Bornology.IsBounded (box k)
  rank_eq (k : κ) : rank S (e k) = μ (box k)
  top : ⨆ k, e k = ⊤
  large {s : Set E} : IsCompact s → ∃ k, s ⊆ box k
  small {p : E} {u : Set E} : u ∈ 𝓝 p → ∃ k, box k ∈ 𝓝 p ∧ box k ⊆ u
  diff (k l : κ) : ∃ a b, Disjoint (box a) (box b) ∧ box a ∪ box b ⊆ box k \ box l ∧ e k ≤ e a ⊔ e b ⊔ e l

namespace Boxes
variable {μ : Measure E} [IsLocallyFiniteMeasure μ] {box : κ → Set E} {e : κ → L} (h : Boxes S μ box e)

variable (box e) in
abbrev inner (u : Set E) : L := ⨆ k : {k // box k ⊆ u}, e k

theorem le_inner {k} (l : box k ⊆ u) : e k ≤ inner box e u := le_iSup_of_le ⟨k, l⟩ le_rfl
theorem inner_mono (l : s ⊆ u) : inner box e s ≤ inner box e u := iSup_le fun k => le_inner (k.2.trans l)

variable (S μ box e) in
def Covers (Z : L) (t : Set E) : Prop := Lies S Z ∧ MeasurableSet t ∧ ∀ k, excess S (e k) Z ≤ μ (box k \ t)

include h

theorem covers_empty (hZ : Lies S Z) : Covers S μ box e Z ∅ :=
  ⟨hZ, .empty, fun k => by simpa [← h.rank_eq] using excess_le_rank S _ Z (h.lies k)⟩

theorem covers_sup (c : Covers S μ box e Z t) (l : κ) : Covers S μ box e (Z ⊔ e l) (t ∪ box l) := by
  have he := h.lies
  obtain ⟨hZ, ht, c⟩ := c
  refine ⟨by legs, ht.union (h.measurable l), fun k => ?_⟩
  obtain ⟨a, b, d, m, n⟩ := h.diff k l
  refine ((excess_mono S n le_rfl).trans (excess_sup_sup_le S (e a ⊔ e b) Z (e l))).trans ((excess_sup_le S (e a) (e b) Z).trans ?_)
  grw [c a, c b, ← measure_union (d.mono sdiff_subset sdiff_subset) ((h.measurable b).diff ht)]
  exact measure_mono fun x _ => by have := @m x; grind

theorem excess_inner (c : Covers S μ box e Z t) (u : Set E) : excess S (inner box e u) Z ≤ μ (u \ t) := by
  classical
  have he := h.lies
  rw [inner, iSup_eq_iSup_finset, excess_iSup_left S (Monotone.directed_le fun (_ _ : Finset _) l => biSup_mono fun _ m => Finset.mem_of_subset l m) (by legs) c.1]
  refine iSup_le fun a => ?_
  induction a using Finset.induction generalizing Z t with
  | empty => simp [excess_of_le S bot_le lies_bot c.1]
  | insert k a _ ih =>
    have hZ := c.1
    rw [Finset.iSup_insert]
    grw [excess_triangle S _ (e k ⊔ Z) Z, excess_sup_self S, c.2.2, excess_sup_le S _ _ _, excess_of_le S le_sup_left, zero_add, sup_comm,
      ih (h.covers_sup c k), ← measure_union (by grind) ((h.measurable k).diff c.2.1)]
    exact measure_mono (by have := k.2; grind)

theorem covers_open (hZ : Lies S Z) (o : IsOpen u) (l : ∀ p ∈ u, ∃ v ∈ 𝓝 p, inner box e v ≤ Z) : Covers S μ box e Z u := by
  refine ⟨hZ, o.measurableSet, fun k => ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_⟩
  obtain ⟨s, m, c, n⟩ := ((h.measurable k).inter o.measurableSet).exists_isCompact_sdiff_lt (μ := μ)
    ((h.bounded k).subset inter_subset_left).measure_lt_top.ne (coe_ne_zero.2 p.ne')
  have : ∀ t, Covers S μ box e Z t → ∃ t', Covers S μ box e Z t' ∧ t ∪ s ⊆ t' := by
    refine c.induction_on (p := fun s => ∀ t, Covers S μ box e Z t → ∃ t', Covers S μ box e Z t' ∧ t ∪ s ⊆ t')
      (fun t c => ⟨t, c, by simp⟩) (fun a b l k t c => (k t c).imp fun _ => And.imp_right (by grind)) (fun a b k l t c => ?_) fun x hx => ?_
    · obtain ⟨t, c, _⟩ := k t c
      exact (l t c).imp fun _ => And.imp_right (by grind)
    obtain ⟨v, a, b⟩ := l x (m hx).2
    obtain ⟨k, a, d⟩ := h.small a
    exact ⟨_, mem_nhdsWithin_of_mem_nhds a, fun t c => ⟨_, sup_of_le_left ((le_inner d).trans b) ▸ h.covers_sup c k, le_rfl⟩⟩
  obtain ⟨t, c, l⟩ := this _ (h.covers_empty hZ)
  grw [c.2.2, ← n, ← measure_union_le]
  exact measure_mono (by grind)

theorem exists_grading : ∃ G : Grading L S E, G.μ = μ ∧ ∀ k, G (box k) = e k := by
  have he := h.lies
  obtain ⟨P, hP⟩ : ∃ P : Set E → L, ∀ s, P s = ⨅ u : {u // IsOpen u ∧ s ⊆ u}, inner box e u := ⟨_, fun _ => rfl⟩
  have lies s : Lies S (P s) := by rw [hP]; legs
  have le {s u} (o : IsOpen u) (l : s ⊆ u) : P s ≤ inner box e u := hP s ▸ iInf_le_of_le ⟨u, o, l⟩ le_rfl
  have cov s : Covers S μ box e (P s) (toMeasurable μ s) := by
    refine ⟨lies s, measurableSet_toMeasurable _ _, fun k => ?_⟩
    rw [hP, excess_iInf_right S (Y := fun u : {u // IsOpen u ∧ s ⊆ u} => inner box e u) fun u v =>
      ⟨⟨u.1 ∩ v.1, u.2.1.inter v.2.1, subset_inter u.2.2 v.2.2⟩, inner_mono inter_subset_left, inner_mono inter_subset_right⟩]
    refine iSup_le fun ⟨u, o, l⟩ => ((h.covers_open (by legs) o fun p m => ⟨u, o.mem_nhds m, le_rfl⟩).2.2 k).trans ?_
    refine measure_mono_ae (EventuallySubset.diff (.of_forall fun _ => id) (ae_le_set.2 ?_))
    rw [Set.sdiff_eq, Measure.measure_toMeasurable_inter_of_sFinite o.measurableSet.compl, show s ∩ uᶜ = ∅ by grind, measure_empty]
  have low {k s} (l : box k ⊆ s) : e k ≤ P s :=
    (excess_eq_zero S).1 (by simpa [sdiff_eq_empty.2 (l.trans (subset_toMeasurable μ s))] using (cov s).2.2 k)
  have rk s : rank S (P s) = μ s := by
    apply le_antisymm
    · rw [s.measure_eq_iInf_isOpen μ]
      exact le_iInf₂ fun u l => le_iInf fun o =>
        (rank_mono S (le o l)).trans (by simpa using h.excess_inner (h.covers_empty lies_bot) u)
    rw [← measure_toMeasurable, (measurableSet_toMeasurable μ s).measure_eq_iSup_isCompact]
    refine iSup₂_le fun t l => iSup_le fun c => ?_
    obtain ⟨k, m⟩ := h.large c
    refine (measure_mono (subset_inter m l)).trans (ENNReal.le_of_add_le_add_right
      ((h.bounded k).subset (sdiff_subset (t := toMeasurable μ s)) |>.measure_lt_top (μ := μ)).ne ?_)
    rw [measure_inter_add_sdiff _ (measurableSet_toMeasurable μ s), ← h.rank_eq, ← excess_add_rank_inf S (e k) (P s), add_comm]
    exact add_le_add (rank_mono S inf_le_right) ((cov s).2.2 k)
  refine ⟨⟨P, μ, ‹_›, fun s t l => hP t ▸ le_iInf fun u => le u.2.1 (l.trans u.2.2), lies, rk,
    top_unique (h.top ▸ iSup_le fun _ => low (subset_univ _)), fun s => le_of_excess_le S fun ε p => ?_⟩, rfl, fun k =>
    (eq_of_rank_le S (low le_rfl) (by rw [rk, h.rank_eq]) ⟨he k, h.rank_eq k ▸ (h.bounded k).measure_lt_top.ne⟩).symm⟩
  obtain ⟨δ, q, l⟩ := ENNReal.exists_pos_sum_of_countable' (ofReal_pos.2 p).ne' ℕ
  choose u a o b using fun n => exists_open_sdiff_lt μ (measurableSet_toMeasurable μ (s n)) (q n).ne'
  have c : Covers S μ box e (⨆ n, inner box e (u n)) (⋃ n, u n) := h.covers_open (by legs) (isOpen_iUnion o) fun p m =>
    (mem_iUnion.1 m).elim fun n m => ⟨u n, (o n).mem_nhds m, le_iSup (fun n => inner box e (u n)) n⟩
  have : P (⋃ n, s n) ≤ ⨆ n, inner box e (u n) :=
    (le (isOpen_iUnion o) (iUnion_mono fun n => (subset_toMeasurable μ _).trans (a n))).trans
      ((excess_eq_zero S).1 (by simpa using h.excess_inner c (⋃ n, u n)))
  exact (excess_mono S this le_rfl).trans ((excess_iSup_le S _ _).trans
    ((ENNReal.tsum_le_tsum fun n => ((excess_mono S le_rfl (le_iSup (fun n => P (s n)) n)).trans
      (h.excess_inner (cov _) _)).trans (b n).le).trans l.le))

end Boxes
end GaussianFoundations.Lines.Grading
