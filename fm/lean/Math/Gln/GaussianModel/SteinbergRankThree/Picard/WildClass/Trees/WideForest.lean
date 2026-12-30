import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.StepProfileDiagonal
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.ForestWidths

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset Filter
open scoped FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]

namespace TestTree

structure Roomy (𝒯 : TestTree K) : Prop where
  curve : 2 * logCostWidthConstant * 𝒯.τ ≤ 𝒯.W.w
  frame : 2 * logCostWidthConstant * (1 + 𝒯.τ) ≤ 𝒯.C

namespace Star.Tree

variable {𝒯 : TestTree K} {X : 𝒯.Star ι} (T : X.Tree κ) {S : Set Gt}

abbrev parent : ι ⊕ κ → Option (ι ⊕ κ) := Sum.elim (fun _ => none) fun j => some (.inl (T.up j))

abbrev profile : ι ⊕ κ → Gt → ℝ := Sum.elim X.α fun j => 𝒯.profile (T.S j)

abbrev bound (_ : X.Tree κ) : ι ⊕ κ → ℝ := Sum.elim (X.peak · + 1) fun _ => 𝒯.τ

theorem bound_pos : ∀ e, 0 < T.bound e
  | .inl i => add_pos_of_nonneg_of_pos (((X.isEdge i).nonneg 1).trans (X.le i 1)) one_pos
  | .inr _ => 𝒯.τ_pos

theorem le_bound : ∀ e u, T.profile e u ≤ T.bound e
  | .inl i, u => (X.le i u).trans (lt_add_one _).le
  | .inr _, _ => Set.indicator_apply_le' (f := fun _ => 𝒯.τ) (fun _ => le_rfl) fun _ => 𝒯.τ_pos.le

theorem isLogEdge : ∀ e, IsLogEdge (T.profile e)
  | .inl i => X.isEdge i
  | .inr j => ⟨⟨Set.indicator_nonneg fun _ _ => 𝒯.τ_pos.le, measurable_const.indicator (T.measurable j),
    (Set.toFinite {0, 𝒯.τ}).subset (Set.range_subset_iff.2 fun u => Set.indicator_eq_zero_or_self (T.S j) (fun _ => 𝒯.τ) u),
    (T.bounded j).closure_of_subset (Set.support_indicator_subset.trans subset_closure)⟩, (T.sparse j).mono le_rfl Set.support_indicator_subset⟩

abbrev wild (j : κ) : Framing K := 𝒯.W.copy (𝒯.curve (T.copy j) 1).perm

theorem isCopy (j) : (𝒯.W.copy (T.copy j)).IsCopy 1 (T.wild j) :=
  𝒯.W.isCopy_copy fun s m => ((𝒯.curve (T.copy j) 1).perm_apply 𝒯.countable ⟨s, 𝒯.subset m⟩).symm

@[reducible] def framings : DisjointFramings K (Option (ι ⊕ κ)) := ⟨Option.elim' X.root (Sum.elim X.leaf T.wild), by
  have h (j) : (T.wild j).source.sites ⊆ T.copy j '' 𝒯.B := ((T.isCopy j).sites.trans (Set.image_id _)).subset.trans (Set.image_mono 𝒯.subset)
  rintro (_ | i | j) (_ | i' | j') n
  exacts [(n rfl).elim, X.root_apart _, (T.root_apart _).mono_right (h _), (X.root_apart _).symm, X.apart (by simpa using n),
    (T.leaf_apart ..).mono_right (h _), (T.root_apart _).symm.mono_left (h _), (T.leaf_apart ..).symm.mono_left (h _),
    (T.apart (by simpa using n)).mono (h j) (h j')]⟩

variable [Fintype κ]

@[reducible] def woods : ThickGraphForest σ (Option (ι ⊕ κ)) (ι ⊕ κ) where
  parent := T.parent
  child := some
  ψ := T.profile
  top := ∏ e, (blowUp (T.parent e) (some e) (support (T.profile e))).weight (T.bound e)
  isEdge := T.isLogEdge
  parts _ _ n e := (n (Option.some.inj e)).elim
  acyclic := ⟨Option.elim' 0 (Sum.elim 1 2), by simp⟩
  tropical := prod_mem fun _ _ => Submonoid.subset_closure ⟨_, _, rfl⟩
  close := prod_induction _ (∃ C, Close C · 1) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa using a.mul b⟩) ⟨1, Akin.refl _ _ one_pos⟩
    fun e _ => (T.isLogEdge e).close_blowUp _ _ (T.bound_pos e)

variable [DecidableEq ι] [DecidableEq κ]

theorem load_le (h : 𝒯.Roomy) (a) : 2 * logCostWidthConstant * ∑ e, atEnds (T.parent e) (some e) (T.bound e) a ≤ (T.framings a).w := by
  have p := 𝒯.τ_pos
  have b (i) : 0 < X.peak i + 1 := T.bound_pos (.inl i)
  rcases a with _ | i | j
  · have := sum_nonneg (s := univ) fun i _ => (b i).le
    refine le_trans ?_ X.wide
    grw [← h.frame, mul_assoc _ (1 + _)]
    refine mul_le_mul_of_nonneg_left (le_trans (b := ∑ i, (X.peak i + 1)) (by simp) (by nlinarith)) (by positivity)
  · have := b i
    refine le_trans ?_ (T.wide i)
    grw [← h.frame, mul_assoc _ (1 + _)]
    refine mul_le_mul_of_nonneg_left (le_trans (b := X.peak i + 1 + Nat.card {j // T.up j = i} * 𝒯.τ) ?_ ?_) (by positivity)
    · simp [Pi.single_apply, ← sum_filter, Fintype.card_subtype, eq_comm]
    · nlinarith [(Nat.card {j // T.up j = i}).cast_nonneg (α := ℝ)]
  · simpa [Pi.single_apply] using h.curve

omit [Datum] in
private theorem atEnds_mul {A : Type} [DecidableEq A] (a b c : A) (s t : ℝ) : atEnds a b (s * t) c = s * atEnds a b t c := by simp [Pi.single_apply, mul_add]

theorem roomy (h : 𝒯.Roomy) : T.woods.Roomy fun a => (T.framings a).w := fun Z m => by
  rw [← prod_mul_distrib]
  refine ⟨_, fun a => ?_, .prod fun e _ => (T.isLogEdge e).needs_part (T.le_bound e) (m e) ..⟩
  simp only [Finset.sum_apply, atEnds_mul, ← mul_sum]
  linarith [T.load_le h a, (T.framings a).pos]

theorem atEnds_lt (h : 𝒯.Roomy) (e a) : atEnds (T.parent e) (some e) (graphCostWidth * (3 * T.bound e)) a < (T.framings a).w := by
  have n (e) : 0 ≤ atEnds (T.parent e) (some e) (T.bound e) a := atEnds_nonneg _ _ (T.bound_pos e).le a
  have l := T.load_le h a
  grw [← single_le_sum (fun e _ => n e) (mem_univ e), logCostWidthConstant] at l
  rw [atEnds_mul, atEnds_mul]
  push_cast at l; linarith [n e, (T.framings a).pos]

theorem mul_bound_lt_framings_w_for_cost (h : 𝒯.Roomy) (e) {a} (m : a = T.parent e ∨ a = some e) : graphCostWidth * T.bound e < (T.framings a).w := by
  have p := mul_nonneg graphCostWidth.cast_nonneg (T.bound_pos e).le
  have l := T.atEnds_lt h e a
  simp only [Pi.add_apply, Pi.single_apply] at l
  grind

theorem space_eq : T.framings.source.space = T.top := by
  rw [DisjointFramings.space_eq, iInf_option, iInf_sum, top, inf_univ_eq_iInf]
  change X.root.source.space ⊓ ((⨅ i, (X.leaf i).source.space) ⊓ ⨅ j, (T.wild j).source.space) = _
  simp [X.root_top, X.leaf_top, (T.isCopy _).space, (𝒯.W.isCopy (T.copy _)).space]

def segment (e : ι ⊕ κ) (S : Set Gt) : K.Sub Unit := T.framings.source.sub (T.framings.ideal (graphWeight (T.parent e) (some e) (S.indicator (T.profile e))))

theorem sub_logWeight (e) (m : MeasurableSet S) :
    T.framings.source.sub (T.framings.ideal (logWeight (hsMap (T.parent e)) (hsMap (some e)) (S.indicator (T.profile e)))) = T.segment e S :=
  congrArg _ (((T.isLogEdge e).indicator m).T_eq ..)

variable (h : 𝒯.Roomy)
include h

theorem segment_eq (e) (m : MeasurableSet S) : T.segment e S = edge (T.framings (T.parent e)) (T.framings (some e)) (S.indicator (T.profile e)) ⊓ T.top := by
  rw [inf_comm, ← space_eq]
  exact sub_ideal _ (by cases e <;> simp) ((T.isLogEdge e).indicator m).isEdge
    (fun u => Set.indicator_apply_le' (fun _ => T.le_bound e u) fun _ => (T.bound_pos e).le) (T.mul_bound_lt_framings_w_for_cost h e (.inl rfl)) (T.mul_bound_lt_framings_w_for_cost h e (.inr rfl))

theorem segment_inl (i) : T.segment (.inl i) .univ = edge X.root (X.leaf i) (X.α i) ⊓ T.top := by rw [T.segment_eq h _ .univ, Set.indicator_univ]; rfl

theorem segment_inr (j) (m : MeasurableSet S) : T.segment (.inr j) S = T.curveEdgePart j (T.S j ∩ S) ⊓ T.top := by
  rw [T.segment_eq h _ m]
  exact congrArg (· ⊓ _) ((edge_of_copy ((X.leaf _).isCopy_self fun _ _ => rfl) (T.isCopy j) _).trans
    (by simp [curveEdgePart, TestTree.profile, Set.indicator_indicator, Set.inter_comm]))

theorem coprime (e) (m : MeasurableSet S) : T.top ≤ T.segment e S ⊔ T.segment e Sᶜ := by
  rw [← space_eq, ← T.woods.test_top, ThickGraphForest.test_single, segment, segment, ← Label.Source.sub_sup _ (by exact inf_le_left)]
  exact Label.Source.sub_mono _ ((T.isLogEdge e).coprime (T.le_bound e) (T.bound_pos e) m _ (T.atEnds_lt h e))

abbrev cut (𝒮 : Finset {S : Set Gt // MeasurableSet S}) := T.woods.split (Option.some_injective _) (fun u (S : 𝒮) => u ∈ S.1.1)
  fun _ => measurable_pi_iff.2 (fun S : 𝒮 => S.1.2.mem) (.singleton _)

variable {T} in
theorem Poly.eventually {P} (p : T.Poly P) : ∀ᶠ 𝒮 in atTop, ∃ 𝔉, (T.cut 𝒮).test T.framings 𝔉 = P := by
  classical
  have k (e) {S} (m : MeasurableSet S) : ∀ᶠ 𝒮 in atTop, ∃ 𝔉, (T.cut 𝒮).test T.framings 𝔉 = T.segment e S := by
    filter_upwards [eventually_ge_atTop {⟨S, m⟩}] with 𝒮 l
    use {{e} ×ˢ ({c | c ⟨_, singleton_subset_iff.1 l⟩} : Finset (𝒮 → Prop))}
    rw [ThickGraphForest.test_single, prod_product, prod_singleton, ← T.sub_logWeight e m]
    simp [ThickGraphForest.edge, (T.isLogEdge e).prod_parts]
  induction p with
  | top => exact .of_forall fun _ => ⟨_, (ThickGraphForest.test_top ..).trans T.space_eq⟩
  | bot => exact .of_forall fun _ => ⟨_, ThickGraphForest.test_empty ..⟩
  | edge i => exact T.segment_inl h i ▸ k _ .univ
  | twig j m s => simpa only [T.segment_inr h j m, Set.inter_eq_right.2 s] using k (.inr j) m
  | inf _ _ p q => filter_upwards [p, q] with _ ⟨_, p⟩ ⟨_, q⟩ using ⟨_, (((T.roomy h).split _ _ _).test_sups ..).trans congr($p ⊓ $q)⟩
  | sup _ _ p q => filter_upwards [p, q] with _ ⟨_, p⟩ ⟨_, q⟩ using ⟨_, (ThickGraphForest.test_union ..).trans congr($p ⊔ $q)⟩

end Star.Tree

end TestTree

end SteinbergRankThree.Picard.Wild
