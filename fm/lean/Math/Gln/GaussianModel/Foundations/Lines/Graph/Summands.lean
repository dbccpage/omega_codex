import Gln.GaussianModel.Foundations.Lines.Calculus.Main

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {S T U : Set Λ} {X Y Z V C K : L}
  {E F F' : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
  [MetricSpace F'] [ProperSpace F'] [MeasurableSpace F'] [BorelSpace F'] {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

macro "borel_step" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible first
    | apply MeasurableSet.compl | apply MeasurableSet.inter | apply MeasurableSet.union | apply MeasurableSet.diff
    | apply MeasurableSet.prod | apply MeasurableSet.preimage | apply MeasurableSet.iUnion | apply MeasurableSet.iInter
    | apply measurableSet_Ico | apply measurableSet_Ioo | apply measurableSet_Icc | apply measurableSet_Ioc
    | apply measurableSet_Iio | apply measurableSet_Iic | apply measurableSet_Ici | apply measurableSet_Ioi
    | apply MeasurableSet.univ | apply measurableSet_closure | apply measurableSet_interior
    | exact IsOpen.measurableSet ‹_› | exact IsClosed.measurableSet ‹_›
  | ((with_reducible show Measurable _); fun_prop)
  | (refine measurableSet_setOfPred.2 ?_; (try simp only [Set.mem_Ico, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioc]); fun_prop)
  | measurability)

macro "borel" : tactic => `(tactic| focus ((repeat' (intros; borel_step)); done))

variable (L S E) in
structure Grading where
  part : Set E → L
  μ : Measure E
  finite : IsLocallyFiniteMeasure μ
  monotone : Monotone part
  lies (s : Set E) : Lies S (part s)
  rank_eq (s) : rank S (part s) = μ s
  univ : part univ = ⊤
  subadditive (s : ℕ → Set E) : part (⋃ n, s n) ≤ ⨆ n, part (s n)

attribute [instance] Grading.finite
attribute [simp] Grading.univ
attribute [coe] Grading.part
instance : CoeFun (Grading L S E) fun _ => Set E → L := ⟨Grading.part⟩
macro_rules | `(tactic| lies_atom) => `(tactic| apply Grading.lies)

theorem exists_open_sdiff_lt (μ : Measure E) [IsLocallyFiniteMeasure μ] {s : Set E} (hs : MeasurableSet s) {ε : ℝ≥0∞} (p : ε ≠ 0) :
    ∃ u, s ⊆ u ∧ IsOpen u ∧ μ (u \ s) < ε := by
  obtain ⟨δ, q, l⟩ := ENNReal.exists_pos_sum_of_countable' p ℕ
  choose u a o _ b using fun n => (hs.inter (measurableSet_spanningSets μ n)).exists_isOpen_sdiff_lt (μ := μ)
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne (q n).ne'
  refine ⟨⋃ n, u n, fun x m => mem_iUnion.2 ⟨_, a _ ⟨m, mem_spanningSetsIndex μ x⟩⟩, isOpen_iUnion o, lt_of_le_of_lt ?_ l⟩
  rw [iUnion_sdiff]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => (measure_mono (by grind)).trans (b n).le)

namespace Grading
variable (G : Grading L S E) {s t : Set E}

@[gcongr] theorem mono (h : s ⊆ t) : G s ≤ G t := G.monotone h
theorem eq_bot_iff : G s = ⊥ ↔ G.μ s = 0 := by rw [← G.rank_eq, rank_eq_zero S]
@[simp] theorem empty : G ∅ = ⊥ := G.eq_bot_iff.2 measure_empty
theorem iUnion [Countable ι] (s : ι → Set E) : G (⋃ n, s n) = ⨆ n, G (s n) := by
  cases isEmpty_or_nonempty ι
  · simp [iSup_of_empty]
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iUnion_comp, ← hf.iSup_comp]
  exact (G.subadditive _).antisymm (iSup_le fun n => G.mono (subset_iUnion (s ∘ f) n))
theorem union (s t : Set E) : G (s ∪ t) = G s ⊔ G t := by rw [union_eq_iUnion, G.iUnion, iSup_bool_eq]; rfl
theorem mono_ae (h : s ≤ᵐ[G.μ] t) : G s ≤ G t := by
  have := G.mono (show s ⊆ t ∪ s \ t by grind)
  rwa [G.union, G.eq_bot_iff.2 (ae_le_set.1 h), sup_bot_eq] at this
theorem congr_ae (h : s =ᵐ[G.μ] t) : G s = G t := (G.mono_ae h.le).antisymm (G.mono_ae h.symm.le)
theorem finRank (h : Bornology.IsBounded s) : FinRank S (G s) := ⟨G.lies s, G.rank_eq s ▸ h.measure_lt_top.ne⟩

theorem iSup_spanning (s : Set E) : ⨆ n, G (s ∩ spanningSets G.μ n) = G s := by
  rw [← G.iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ]
theorem finRank_spanning (s : Set E) (n) : FinRank S (G (s ∩ spanningSets G.μ n)) :=
  ⟨G.lies _, G.rank_eq _ ▸ ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)).ne⟩

theorem disjoint (h : Disjoint s t) (ht : MeasurableSet t := by borel) : Disjoint (G s) (G t) := by
  have k s (Y : L) (h : ∀ n, Disjoint (G (s ∩ spanningSets G.μ n)) Y) : Disjoint Y (G s) := by
    rw [disjoint_iff, ← G.iSup_spanning, inf_iSup_directed _
      (Monotone.directed_le fun _ _ l => G.mono (inter_subset_inter_right s (monotone_spanningSets _ l)))]
    exact iSup_eq_bot.2 fun n => (h n).symm.eq_bot
  refine k _ _ fun n => k _ _ fun m => ?_
  have e := rank_sup_add_rank_inf S (G (s ∩ spanningSets G.μ m)) (G (t ∩ spanningSets G.μ n))
  rw [← G.union, G.rank_eq, measure_union (h.mono inter_subset_left inter_subset_left) (ht.inter (measurableSet_spanningSets _ _)),
    ← G.rank_eq, ← G.rank_eq] at e
  exact disjoint_iff.2 ((rank_eq_zero S).1 ((ENNReal.add_right_inj
    (add_ne_top.2 ⟨(G.finRank_spanning s m).2, (G.finRank_spanning t n).2⟩)).1 (e.trans (add_zero _).symm)))
theorem isCompl (s : Set E) (hs : MeasurableSet s := by borel) : IsCompl (G s) (G sᶜ) :=
  ⟨G.disjoint disjoint_compl_right, codisjoint_iff.2 (by simp [← G.union])⟩
theorem inter (s t : Set E) (ht : MeasurableSet t := by borel) : G (s ∩ t) = G s ⊓ G t := by
  conv_rhs => rw [← inter_union_sdiff s t, G.union, sup_inf_assoc_of_le _ (G.mono inter_subset_right),
    (G.disjoint disjoint_sdiff_left ht).eq_bot, sup_bot_eq]
theorem excess_eq (s t : Set E) (ht : MeasurableSet t := by borel) : excess S (G s) (G t) = G.μ (s \ t) := by
  rw [← excess_sup_self S, ← G.union, ← sdiff_union_self, G.union, excess_sup_self S,
    excess_of_disjoint S (G.disjoint disjoint_sdiff_left ht), G.rank_eq]
theorem le_of_nhds (h : ∀ p ∈ s, ∃ u ∈ 𝓝[s] p, G u ≤ Z) : G s ≤ Z := by
  choose! u a b using h
  obtain ⟨c, l, n, m⟩ := TopologicalSpace.countable_cover_nhdsWithin a
  have := n.to_subtype
  rw [biUnion_eq_iUnion] at m
  exact (G.mono m).trans ((G.iUnion _).trans_le (iSup_le fun p => b _ (l p.2)))
theorem hull (s : Set E) : G s = G (toMeasurable G.μ s) := by
  rw [← G.iSup_spanning s, ← G.iSup_spanning (toMeasurable _ s)]
  refine iSup_congr fun n => eq_of_rank_le S (G.mono (inter_subset_inter_left _ (subset_toMeasurable _ _))) ?_ (G.finRank_spanning _ _)
  rw [G.rank_eq, G.rank_eq, Measure.measure_toMeasurable_inter_of_sFinite (measurableSet_spanningSets _ _)]
theorem eq_iInf_open (s : Set E) : G s = ⨅ (u) (_ : s ⊆ u) (_ : IsOpen u), G u := by
  refine le_antisymm (le_iInf₂ fun u l => le_iInf fun _ => G.mono l) (le_of_excess_le S fun ε p => ?_)
  obtain ⟨u, l, o, m⟩ := exists_open_sdiff_lt G.μ (measurableSet_toMeasurable G.μ s) (ofReal_pos.2 p).ne'
  rw [← G.excess_eq _ _ (measurableSet_toMeasurable _ _), ← G.hull] at m
  exact (excess_mono S (iInf₂_le_of_le u ((subset_toMeasurable _ _).trans l) (iInf_le _ o)) le_rfl).trans m.le
theorem eq_iSup_compact (s : Set E) (hs : MeasurableSet s := by borel) : G s = ⨆ (k) (_ : k ⊆ s) (_ : IsCompact k), G k := by
  refine le_antisymm (le_of_excess_le S fun ε p => ?_) (iSup₂_le fun u l => iSup_le fun _ => G.mono l)
  obtain ⟨u, l, o, m⟩ := exists_open_sdiff_lt G.μ hs.compl (ofReal_pos.2 p).ne'
  rw [show u \ sᶜ = s \ uᶜ by grind, ← G.excess_eq s uᶜ] at m
  refine le_trans (excess_mono S le_rfl ?_) m.le
  rw [← inter_univ uᶜ, ← iUnion_compactCovering, inter_iUnion, G.iUnion]
  exact iSup_le fun n => le_iSup₂_of_le (uᶜ ∩ compactCovering E n) (by grind)
    (le_iSup_of_le ((isCompact_compactCovering E n).inter_left o.isClosed_compl) le_rfl)

structure Splits (s : Set E) (Y : L) : Prop where
  measurable : MeasurableSet s
  le : Y ≤ Y ⊓ G s ⊔ Y ⊓ G sᶜ

def Respects (f : E → α) (Y : L) : Prop := ∀ ⦃s⦄, MeasurableSet s → G.Splits (f ⁻¹' s) Y

theorem splits_part (s t : Set E) (hs : MeasurableSet s := by borel) : G.Splits s (G t) :=
  ⟨hs, by rw [← G.inter t s, ← G.inter t sᶜ, ← G.union, inter_union_compl]⟩
theorem splits_of_le (l : Y ≤ G s) (hs : MeasurableSet s := by borel) : G.Splits s Y := ⟨hs, le_sup_of_le_left (le_inf le_rfl l)⟩
theorem splits_of_lies (s : Set E) (Y : L) (hs : MeasurableSet s := by borel) (hY : Lies Sᶜ Y := by legs) : G.Splits s Y :=
  ⟨hs, (proj_le_self_iff (G.isCompl s)).1 (Exact.proj_le S (G.isCompl s).1 le_rfl)⟩
theorem splits_bot (s : Set E) (hs : MeasurableSet s := by borel) : G.Splits s ⊥ := ⟨hs, bot_le⟩
theorem splits_top (s : Set E) (hs : MeasurableSet s := by borel) : G.Splits s ⊤ := G.univ ▸ G.splits_part s _
theorem respects_part (f : E → α) (t : Set E) (hf : Measurable f := by fun_prop) : G.Respects f (G t) :=
  fun _ h => G.splits_part _ _ (hf h)
theorem respects_of_lies (f : E → α) (Y : L) (hf : Measurable f := by fun_prop) (hY : Lies Sᶜ Y := by legs) : G.Respects f Y :=
  fun _ h => G.splits_of_lies _ _ (hf h) hY

namespace Splits
variable {G}
theorem compl (h : G.Splits s Y) : G.Splits sᶜ Y := ⟨h.1.compl, by rw [compl_compl, sup_comm]; exact h.le⟩
theorem eq (h : G.Splits s Y) : Y ⊓ G s ⊔ Y ⊓ G sᶜ = Y := le_antisymm (by simp) h.le
theorem proj_le (h : G.Splits s Y) (l : Z ≤ Y) : proj (G s) (G sᶜ) Z ≤ Y :=
  (proj_mono l).trans ((proj_le_self_iff (G.isCompl s h.1)).2 h.le)
theorem proj_eq (h : G.Splits s Y) : proj (G s) (G sᶜ) Y = Y ⊓ G s := proj_eq_inf (h.proj_le le_rfl)
theorem of_proj (hs : MeasurableSet s) (h : proj (G s) (G sᶜ) Y ≤ Y) : G.Splits s Y := ⟨hs, (proj_le_self_iff (G.isCompl s)).1 h⟩
theorem sup (h : G.Splits s Y) (k : G.Splits s Z) : G.Splits s (Y ⊔ Z) :=
  of_proj h.1 ((proj_sup (G.isCompl s h.1)).trans_le (sup_le_sup (h.proj_le le_rfl) (k.proj_le le_rfl)))
theorem inf (h : G.Splits s Y) (k : G.Splits s Z) : G.Splits s (Y ⊓ Z) :=
  of_proj h.1 (le_inf (h.proj_le inf_le_left) (k.proj_le inf_le_right))
theorem iSup {Y : ι → L} (h : ∀ n, G.Splits s (Y n)) (hs : MeasurableSet s := by borel) : G.Splits s (⨆ n, Y n) :=
  of_proj hs ((proj_iSup (G.isCompl s) _).trans_le (iSup_mono fun n => (h n).proj_le le_rfl))
theorem iInf {Y : ι → L} (h : ∀ n, G.Splits s (Y n)) (hs : MeasurableSet s := by borel) : G.Splits s (⨅ n, Y n) :=
  of_proj hs (le_iInf fun n => (h n).proj_le (iInf_le _ n))
theorem inter (h : G.Splits s Y) (k : G.Splits t Y) : G.Splits (s ∩ t) Y := by
  refine ⟨h.1.inter k.1, h.le.trans (sup_le ((k.inf (G.splits_part t s k.1)).le.trans (sup_le_sup ?_ ?_)) (le_sup_of_le_right ?_))⟩
  · rw [G.inter s t k.1, inf_assoc]
  · exact inf_le_inf inf_le_left (G.mono (by grind))
  · exact inf_le_inf_left _ (G.mono (by grind))
theorem union (h : G.Splits s Y) (k : G.Splits t Y) : G.Splits (s ∪ t) Y := by simpa [compl_inter] using (h.compl.inter k.compl).compl
theorem proj_mem₂ (h : G.Splits s Y) {x : ElementGroup L} (m : x ∈ Y) : pr (G.isCompl s h.measurable) x ∈ Y :=
  mem_of_le (h.proj_le le_rfl) (projection_mem_proj _ m)
theorem proj_comm_of_splits (h : G.Splits s C) (k : G.Splits s K) (c : IsCompl C K) (x : ElementGroup L) :
    pr c (pr (G.isCompl s h.measurable) x) = pr (G.isCompl s h.measurable) (pr c x) :=
  (proj_eq_iff₂ c).2 ⟨h.proj_mem₂ (Lines.proj_mem₂ c x), by rw [← map_sub]; exact k.proj_mem₂ (sub_proj_mem₂ c x)⟩
theorem sup_inf (h : G.Splits s Y) (k : G.Splits s Z) : (Y ⊔ Z) ⊓ G s = Y ⊓ G s ⊔ Z ⊓ G s := by
  rw [← (h.sup k).proj_eq, proj_sup (G.isCompl s h.1), h.proj_eq, k.proj_eq]
theorem iSup_inf {Y : ι → L} (h : ∀ n, G.Splits s (Y n)) : (⨆ n, Y n) ⊓ G s = ⨆ n, Y n ⊓ G s := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨n⟩⟩
  · simp [iSup_of_empty]
  rw [← (Splits.iSup h (h n).1).proj_eq, proj_iSup (G.isCompl s (h n).1)]
  exact iSup_congr fun n => (h n).proj_eq
theorem inf_mixed (h : G.Splits s Y) (k : G.Splits s Z) : Y ⊓ (G s ⊔ Z) = Y ⊓ G s ⊔ Y ⊓ Z := by
  refine ((h.inf ((G.splits_part s s h.1).sup k)).le.trans (sup_le_sup (inf_le_inf_right _ inf_le_left) ?_)).antisymm le_inf_sup
  have := k.compl.proj_le le_rfl
  rw [compl_compl, proj, sup_comm] at this
  exact inf_assoc Y _ _ ▸ inf_le_inf_left _ this
theorem inf_union (h : G.Splits s Y) (t : Set E) : Y ⊓ G (s ∪ t) = Y ⊓ G s ⊔ Y ⊓ G t := by
  rw [G.union, h.inf_mixed (G.splits_part s t h.1)]

theorem inf_iUnion_union [Countable ι] {s : ι → Set E} (h : ∀ n, G.Splits (s n) Y) (t : Set E) :
    Y ⊓ G ((⋃ n, s n) ∪ t) ≤ (⨆ n, Y ⊓ G (s n)) ⊔ Y ⊓ G t := by
  classical
  rw [iUnion_eq_iUnion_finset', iUnion_union, G.iUnion, inf_iSup_directed]
  · refine iSup_le fun a => ?_
    induction a using Finset.induction with
    | empty => simp
    | insert n a _ ih =>
      rw [Finset.set_biUnion_insert, union_assoc, (h _).inf_union]
      exact sup_le (le_sup_of_le_left (le_iSup_of_le n.down le_rfl)) ih
  · exact Monotone.directed_le fun a b l => G.mono (union_subset_union_left _ (biUnion_subset_biUnion_left l))
theorem inf_iUnion [Countable ι] {s : ι → Set E} (h : ∀ n, G.Splits (s n) Y) : Y ⊓ G (⋃ n, s n) = ⨆ n, Y ⊓ G (s n) :=
  le_antisymm (by simpa using inf_iUnion_union h ∅) (iSup_le fun n => inf_le_inf_left _ (G.mono (subset_iUnion s n)))
theorem iUnion [Countable ι] {s : ι → Set E} (h : ∀ n, G.Splits (s n) Y) : G.Splits (⋃ n, s n) Y :=
  ⟨.iUnion fun n => (h n).1, by simpa only [← inf_iUnion h, union_compl_self, G.univ, inf_top_eq] using inf_iUnion_union h (⋃ n, s n)ᶜ⟩
theorem le_part (h : G.Splits s V) (k : G.Splits s K) (d : Disjoint V K) (l : Y ≤ V) (m : Y ≤ G s ⊔ K) : Y ≤ G s :=
  (le_inf l m).trans (by simp [h.inf_mixed k, d.eq_bot])
theorem proj_le_part (h : G.Splits s C) (k : G.Splits s K) (d : Disjoint C K) (l : Y ≤ G s) : proj C K Y ≤ G s :=
  h.le_part k d inf_le_right (inf_le_left.trans (sup_le_sup_right l _))
theorem excess_union (h : G.Splits s Y) (k : G.Splits s Z) (U : Set Λ) (d : Disjoint s t) (l : S ⊆ U := by legs)
    (hY : Lies U Y := by legs) (hZ : Lies U Z := by legs) :
    excess U (Y ⊓ G (s ∪ t)) Z = excess U (Y ⊓ G s) Z + excess U (Y ⊓ G t) Z := by
  have e : Y ⊓ G s ⊓ (Y ⊓ G t ⊔ Z) = Y ⊓ G s ⊓ Z := by
    refine (le_inf inf_le_left (le_trans ?_ (k.proj_le le_rfl))).antisymm (inf_le_inf_left _ le_sup_right)
    rw [proj, inf_comm, sup_comm]
    exact inf_le_inf (sup_le_sup_left (inf_le_right.trans (G.mono d.subset_compl_left)) _) inf_le_right
  rw [h.inf_union, excess_split' U Z (le_sup_right : Y ⊓ G t ≤ Y ⊓ G s ⊔ _), ← excess_self_inf U (X := Y ⊓ G s) (Y := Z), ← e,
    excess_self_inf U, ← excess_sup_self U (X := Y ⊓ G s ⊔ _), sup_assoc, sup_left_idem, excess_sup_self U]
theorem excess_iUnion {ι : Type} [Countable ι] {s : ι → Set E} (h : ∀ n, G.Splits (s n) Y) (k : ∀ n, G.Splits (s n) Z) (U : Set Λ)
    (d : Pairwise fun m n => Disjoint (s m) (s n)) (l : S ⊆ U := by legs) (hY : Lies U Y := by legs) (hZ : Lies U Z := by legs) :
    excess U (Y ⊓ G (⋃ n, s n)) Z = ∑' n, excess U (Y ⊓ G (s n)) Z := by
  classical
  have m : Monotone fun a : Finset ι => G (⋃ n ∈ a, s n) := fun a b l => G.mono (biUnion_subset_biUnion_left l)
  rw [iUnion_eq_iUnion_finset, G.iUnion, inf_iSup_directed _ m.directed_le,
    excess_iSup_left U (Monotone.directed_le fun a b l => inf_le_inf_left Y (m l)), ENNReal.tsum_eq_iSup_sum]
  refine iSup_congr fun a => ?_
  beta_reduce
  induction a using Finset.induction with
  | empty => simpa using excess_of_le U (bot_le (a := Z))
  | insert n a o ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert o, ← ih]
    exact (h n).excess_union (k n) U (disjoint_iUnion₂_right.2 fun m hm => d (by grind)) l hY hZ
end Splits

@[reducible] def sigma (Y : L) : MeasurableSpace E := ⟨(G.Splits · Y), ⟨.empty, by simp⟩, fun _ => .compl, fun _ => .iUnion⟩

theorem respects_iff {f : E → ℝ} : G.Respects f Y ↔ ∀ t, G.Splits (f ⁻¹' Iio t) Y :=
  ⟨fun h _ => h measurableSet_Iio, fun h => measurable_of_Iio (mδ := G.sigma Y) h⟩

namespace Respects
variable {G} {f : E → α}
theorem splits (h : G.Respects f Y) (s : Set α) (hs : MeasurableSet s := by borel) : G.Splits (f ⁻¹' s) Y := h hs
theorem comp (h : G.Respects f Y) (g : α → β) (hg : Measurable g := by fun_prop) : G.Respects (fun p => g (f p)) Y :=
  fun _ hs => h (hg hs)
theorem prod {g : E → β} (h : G.Respects f Y) (k : G.Respects g Y) : G.Respects (fun p => (f p, g p)) Y :=
  Measurable.prodMk (m := G.sigma Y) h k
theorem sup (h : G.Respects f Y) (k : G.Respects f Z) : G.Respects f (Y ⊔ Z) := fun _ hs => (h hs).sup (k hs)
theorem inf (h : G.Respects f Y) (k : G.Respects f Z) : G.Respects f (Y ⊓ Z) := fun _ hs => (h hs).inf (k hs)
theorem iSup {Y : ι → L} (h : ∀ n, G.Respects f (Y n)) (hf : Measurable f := by fun_prop) : G.Respects f (⨆ n, Y n) :=
  fun _ hs => .iSup (h · hs) (hf hs)
theorem iInf {Y : ι → L} (h : ∀ n, G.Respects f (Y n)) (hf : Measurable f := by fun_prop) : G.Respects f (⨅ n, Y n) :=
  fun _ hs => .iInf (h · hs) (hf hs)
theorem span (h : G.Respects f Y) (T : Set Λ) (K : L) (d : Disjoint S T := by legs) (hK : Lies T K := by legs) :
    G.Respects f (span T K Y) := fun s hs => .of_proj (h hs).1 (by
  rw [← span_proj (G.isCompl _ (h hs).1) hK]
  exact span_mono le_rfl ((h hs).proj_le le_rfl))
end Respects

end Grading
end GaussianFoundations.Lines
