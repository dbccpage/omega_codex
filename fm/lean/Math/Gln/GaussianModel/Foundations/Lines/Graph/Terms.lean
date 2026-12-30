import Gln.GaussianModel.Foundations.Lines.Graph.Boxes

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {S T U : Set Λ} {X Y Z V C K : L}
  {E F F' : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
  [MetricSpace F'] [ProperSpace F'] [MeasurableSpace F'] [BorelSpace F'] {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

namespace Grading
variable (G : Grading L S E) (H : Grading L T F) {s t : Set E}

theorem iInter [Countable ι] (s : ι → Set E) (hs : ∀ n, MeasurableSet (s n) := by borel) : G (⋂ n, s n) = ⨅ n, G (s n) := by
  refine (le_iInf fun n => G.mono (iInter_subset s n)).antisymm ?_
  have k {t} (ht : MeasurableSet t) : G.Splits t (⨅ n, G (s n)) := .iInf fun _ => G.splits_part t _
  refine (k (.iInter hs)).le.trans (sup_le inf_le_right ?_)
  rw [compl_iInter, Splits.inf_iUnion fun n => k (hs n).compl]
  exact iSup_le fun n => ((G.isCompl _ (hs n)).1.mono_left (iInf_le _ n)).le_bot.trans bot_le

def terms (Y : L) : Set E := {p | ∀ u, IsOpen u → p ∈ u → ¬Y ≤ G uᶜ}

theorem terms_eq (Y : L) : G.terms Y = (⋃₀ {u | IsOpen u ∧ Y ≤ G uᶜ})ᶜ := by ext; simp [terms]; grind
theorem isClosed_terms (Y : L) : IsClosed (G.terms Y) := G.terms_eq Y ▸ (isOpen_sUnion fun _ h => h.1).isClosed_compl
theorem le_terms (Y : L) : Y ≤ G (G.terms Y) := by
  obtain ⟨c, n, l, e⟩ := TopologicalSpace.isOpen_sUnion_countable {u | IsOpen u ∧ Y ≤ G uᶜ} fun _ h => h.1
  have := n.to_subtype
  rw [terms_eq, ← e, sUnion_eq_iUnion, compl_iUnion, G.iInter _ fun u : c => (l u.2).1.measurableSet.compl]
  exact le_iInf fun u => (l u.2).2
theorem le_of_terms (h : G.terms Y ⊆ s) : Y ≤ G s := (G.le_terms Y).trans (G.mono h)
theorem terms_subset_iff (h : IsClosed s) : G.terms Y ⊆ s ↔ Y ≤ G s :=
  ⟨G.le_of_terms, fun l _ m => by_contra fun n => m sᶜ h.isOpen_compl n (by simpa)⟩
theorem terms_subset_closure (h : Y ≤ G s) : G.terms Y ⊆ closure s :=
  (G.terms_subset_iff isClosed_closure).2 (h.trans (G.mono subset_closure))
theorem terms_nonempty : (G.terms Y).Nonempty ↔ Y ≠ ⊥ := by
  rw [nonempty_iff_ne_empty, Ne, ← subset_empty_iff, G.terms_subset_iff isClosed_empty, G.empty, le_bot_iff]
@[gcongr] theorem terms_mono (h : Y ≤ Z) : G.terms Y ⊆ G.terms Z := fun _ k u o m l => k u o m (h.trans l)
theorem terms_sup (Y Z : L) : G.terms (Y ⊔ Z) = G.terms Y ∪ G.terms Z :=
  ((G.terms_subset_iff ((G.isClosed_terms Y).union (G.isClosed_terms Z))).2
    (G.union _ _ ▸ sup_le_sup (G.le_terms Y) (G.le_terms Z))).antisymm (union_subset (G.terms_mono le_sup_left) (G.terms_mono le_sup_right))
theorem terms_span_subset (T : Set Λ) (K Y : L) (d : Disjoint S T := by legs) : G.terms (span T K Y) ⊆ G.terms Y :=
  (G.terms_subset_iff (G.isClosed_terms Y)).2 (span_le (le_sup_of_le_left (G.le_terms Y)))
theorem terms_span (T : Set Λ) (Y : L) (d : Disjoint S T := by legs) : G.terms (span T ⊥ Y) = G.terms Y :=
  (G.terms_span_subset T ⊥ Y d).antisymm (G.terms_mono (le_span T Y))

structure Maps (f : E → F) (H : Grading L T F) : Prop where
  continuous : Continuous f
  preimage ⦃s : Set F⦄ : MeasurableSet s → G (f ⁻¹' s) = H s

theorem maps_of_nhds {f : E → F} (c : Continuous f) (h : ∀ p, ∀ u ∈ 𝓝 (f p), ∃ v ∈ 𝓝 p, G v ≤ H u) : G.Maps f H := by
  have k s : G (f ⁻¹' s) ≤ H s := by
    rw [H.eq_iInf_open s]
    exact le_iInf₂ fun u l => le_iInf fun o => G.le_of_nhds fun p m =>
      (h p u (o.mem_nhds (l m))).imp fun _ => And.imp_left mem_nhdsWithin_of_mem_nhds
  exact ⟨c, fun s hs => (k s).antisymm (by
    have := sup_inf_assoc_of_le (G (f ⁻¹' s)ᶜ) (k s)
    rw [(G.isCompl _ (c.measurable hs)).sup_eq_top, ((H.isCompl s).1.symm.mono_left (k sᶜ)).eq_bot (a := G (f ⁻¹' s)ᶜ)] at this
    simpa using this.le)⟩

theorem exists_prod (d : Disjoint S T) : ∃ P : Grading L (S ∪ T) (E × F), P.μ = G.μ.prod H.μ ∧ P.Maps Prod.fst G ∧ P.Maps Prod.snd H := by
  have b : Boxes (κ := {a : Set E // MeasurableSet a ∧ Bornology.IsBounded a} × {b : Set F // MeasurableSet b ∧ Bornology.IsBounded b})
      (S ∪ T) (G.μ.prod H.μ) (fun k => k.1.1 ×ˢ k.2.1) fun k => G k.1 ⊓ H k.2 := by
    refine ⟨fun _ => by legs, fun k => k.1.2.1.prod k.2.2.1, fun k => k.1.2.2.prod k.2.2.2, fun k => ?_, ?_, fun {s} c => ?_,
      fun {p u} m => ?_, fun ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨a', ha'⟩, b', hb'⟩ => ?_⟩
    · rw [rank_mul S T d rfl, G.rank_eq, H.rank_eq, Measure.prod_prod]
    · rw [eq_top_iff, ← inf_idem ⊤]
      nth_rw 1 [← G.univ]
      rw [← H.univ, ← iUnion_compactCovering, ← iUnion_compactCovering, G.iUnion, Exact.iSup_inf S, H.iUnion]
      refine iSup_le fun m => (Exact.inf_iSup T).trans_le (iSup_le fun n => ?_)
      have a := isCompact_compactCovering E m
      have b := isCompact_compactCovering F n
      exact le_iSup_of_le (⟨_, a.measurableSet, a.isBounded⟩, ⟨_, b.measurableSet, b.isBounded⟩) le_rfl
    · have a := c.image continuous_fst
      have b := c.image continuous_snd
      exact ⟨(⟨_, a.measurableSet, a.isBounded⟩, ⟨_, b.measurableSet, b.isBounded⟩), subset_prod⟩
    · obtain ⟨ε, q, l⟩ := Metric.mem_nhds_iff.1 m
      refine ⟨(⟨Metric.ball p.1 ε, measurableSet_ball, Metric.isBounded_ball⟩, ⟨Metric.ball p.2 ε, measurableSet_ball, Metric.isBounded_ball⟩), ?_⟩
      simpa only [ball_prod_same] using ⟨Metric.ball_mem_nhds p q, l⟩
    · refine ⟨(⟨a \ a', ha.1.diff ha'.1, ha.2.subset sdiff_subset⟩, ⟨b, hb⟩),
        (⟨a ∩ a', ha.1.inter ha'.1, ha.2.subset inter_subset_left⟩, ⟨b \ b', hb.1.diff hb'.1, hb.2.subset sdiff_subset⟩),
        by grind, by grind, ?_⟩
      dsimp only
      nth_rw 1 [← sdiff_union_inter a a']
      rw [G.union, Exact.sup_inf S, sup_assoc]
      refine sup_le_sup_left ?_ _
      nth_rw 1 [← sdiff_union_inter b b']
      rw [H.union, Exact.sup_inf' T]
      exact sup_le_sup_left (inf_le_inf (G.mono inter_subset_right) (H.mono inter_subset_right)) _
  obtain ⟨P, e, h⟩ := b.exists_grading
  have k (p : E × F) ε : P (Metric.ball p ε) = G (Metric.ball p.1 ε) ⊓ H (Metric.ball p.2 ε) := ball_prod_same p.1 p.2 ε ▸
    h (⟨_, measurableSet_ball, Metric.isBounded_ball⟩, ⟨_, measurableSet_ball, Metric.isBounded_ball⟩)
  refine ⟨P, e, P.maps_of_nhds G continuous_fst fun p u m => ?_, P.maps_of_nhds H continuous_snd fun p u m => ?_⟩ <;>
    obtain ⟨ε, q, l⟩ := Metric.mem_nhds_iff.1 m <;> refine ⟨_, Metric.ball_mem_nhds p q, (k p ε).trans_le ?_⟩
  exacts [inf_le_of_left_le (G.mono l), inf_le_of_right_le (H.mono l)]

def prod (d : Disjoint S T := by legs) : Grading L (S ∪ T) (E × F) := (G.exists_prod H d).choose

section
variable {G H} {d : Disjoint S T}
theorem prod_μ : (G.prod H d).μ = G.μ.prod H.μ := (G.exists_prod H d).choose_spec.1
theorem maps_fst : (G.prod H d).Maps Prod.fst G := (G.exists_prod H d).choose_spec.2.1
theorem maps_snd : (G.prod H d).Maps Prod.snd H := (G.exists_prod H d).choose_spec.2.2
theorem maps_id : G.Maps id G := ⟨continuous_id, fun _ _ => rfl⟩
theorem prod_prod (s : Set E) (t : Set F) (hs : MeasurableSet s := by borel) (ht : MeasurableSet t := by borel) :
    G.prod H d (s ×ˢ t) = G s ⊓ H t := by
  rw [Set.prod_eq, Grading.inter _ _ _ (measurable_snd ht), maps_fst.2 hs, maps_snd.2 ht]
theorem prod_open {s : Set (E × F)} (h : IsOpen s) :
    G.prod H d s = ⨆ (a) (b) (_ : IsOpen a) (_ : IsOpen b) (_ : a ×ˢ b ⊆ s), G a ⊓ H b := by
  refine le_antisymm (le_of_nhds _ fun p m => ?_) (iSup₂_le fun a b => iSup₂_le fun _ _ => iSup_le fun l =>
    (prod_prod a b).ge.trans ((G.prod H d).mono l))
  obtain ⟨a, b, o, o', m, m', l⟩ := isOpen_prod_iff.1 h p.1 p.2 m
  exact ⟨a ×ˢ b, mem_nhdsWithin_of_mem_nhds ((o.prod o').mem_nhds ⟨m, m'⟩),
    le_iSup₂_of_le a b (le_iSup₂_of_le o o' (le_iSup_of_le l (prod_prod a b).le))⟩
theorem terms_prod (U : Set Λ) (l : S ⊆ U := by legs) (m : Disjoint U T := by legs) (hY : Lies U Y := by legs)
    (hZ : Lies Uᶜ Z := by legs) : (G.prod H d).terms (Y ⊓ Z) = G.terms Y ×ˢ H.terms Z := by
  have a := G.isClosed_terms Y
  have b := H.isClosed_terms Z
  refine ((terms_subset_iff _ (a.prod b)).2 ((inf_le_inf (G.le_terms Y) (H.le_terms Z)).trans (prod_prod _ _).ge)).antisymm
    fun p h u o k n => ?_
  obtain ⟨a, b, o, o', k, k', e⟩ := isOpen_prod_iff.1 o p.1 p.2 k
  have := n.trans ((G.prod H d).mono (show uᶜ ⊆ Prod.fst ⁻¹' aᶜ ∪ Prod.snd ⁻¹' bᶜ from fun p h => not_and_or.1 fun k => h (e k)))
  rw [Grading.union, maps_fst.2 o.measurableSet.compl, maps_snd.2 o'.measurableSet.compl, Exact.inf_le_sup_iff U] at this
  exact this.elim (h.1 a o k) (h.2 b o' k')
end

namespace Maps
variable {G H} {H' : Grading L U F'} {f : E → F}
theorem eq (h : G.Maps f H) (s : Set F) (hs : MeasurableSet s := by borel) : H s = G (f ⁻¹' s) := (h.preimage hs).symm
theorem trans {g : F → F'} (h : G.Maps f H) (k : H.Maps g H') : G.Maps (fun p => g (f p)) H' :=
  ⟨k.1.comp h.1, fun _ hs => (h.2 (k.1.measurable hs)).trans (k.2 hs)⟩
theorem prod {g : E → F'} (h : G.Maps f H) (k : G.Maps g H') (d : Disjoint T U := by legs) :
    G.Maps (fun p => (f p, g p)) (H.prod H' d) :=
  G.maps_of_nhds _ (h.1.prodMk k.1) fun p u m => by
    obtain ⟨a, b, o, m, o', m', l⟩ := mem_nhds_prod_iff'.1 m
    refine ⟨_, ((o.preimage h.1).inter (o'.preimage k.1)).mem_nhds ⟨m, m'⟩, le_trans ?_ (Grading.mono _ l)⟩
    rw [prod_prod a b, h.eq a, k.eq b, G.inter _ _ (o'.preimage k.1).measurableSet]
theorem respects {g : F → α} (h : G.Maps f H) (k : H.Respects g Y) : G.Respects (fun p => g (f p)) Y := fun s hs =>
  ⟨h.1.measurable (k hs).1, by simpa only [← h.2 (k hs).1, ← h.2 (k hs).1.compl] using! (k hs).le⟩
theorem respects_of_lies (h : G.Maps f H) (Y : L) (hY : Lies Tᶜ Y := by legs) : G.Respects f Y :=
  h.respects (H.respects_of_lies id Y measurable_id hY)
theorem terms (h : G.Maps f H) (Y : L) : H.terms Y = closure (f '' G.terms Y) := by
  have k {s} (c : IsClosed s) : H.terms Y ⊆ s ↔ closure (f '' G.terms Y) ⊆ s := by
    rw [c.closure_subset_iff, image_subset_iff, H.terms_subset_iff c, G.terms_subset_iff (c.preimage h.1), h.eq s]
  exact ((k isClosed_closure).2 le_rfl).antisymm ((k (H.isClosed_terms Y)).1 le_rfl)
end Maps

end Grading
end GaussianFoundations.Lines
