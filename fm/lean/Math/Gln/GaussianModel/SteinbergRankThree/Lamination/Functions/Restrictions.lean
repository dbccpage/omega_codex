import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.OperatorAction
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.WeightsMetrics

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}
  [TopologicalSpace H] [MeasureTheory.MeasureSpace H]

namespace Cuts

variable {L : Cuts K P H} {Z Z' : Set H} {ρ : σ → H → P → ℝ≥0} {A : σ → (P → Cl) → P → Cl} {f : σ → P → Cl}

variable (L) in
theorem off_cut (Z) : L.Off (L.cut Z) := .of_on (L.on_cut Z) L.disjoint

private theorem cut_bot : L.cut ∅ = 0 := by simpa using L.cut_union .empty .empty (by simp)

theorem only_apply (Z) (s : L.Fun) (z) : L.only Z s z = L.cut Z * s z := (L.off_cut Z).left_apply ..
theorem coe_only (Z) (s : L.Fun) : ⇑(L.only Z s) = fun z => L.cut Z * s z := funext (only_apply Z s)
@[simp] theorem only_empty : L.only ∅ = 0 := by simp [only, cut_bot]

theorem only_inter (m : MeasurableSet Z) (m' : MeasurableSet Z') : L.only (Z ∩ Z') = L.only Z * L.only Z' := by
  simp only [only, L.cut_inter m m', (L.off_cut _).left_mul (L.off_cut _)]

theorem only_only (m : MeasurableSet Z) (m' : MeasurableSet Z') (s) : L.only Z (L.only Z' s) = L.only (Z ∩ Z') s := by rw [only_inter m m']; rfl

theorem only_union (m : MeasurableSet Z) (m' : MeasurableSet Z') (d : Disjoint Z Z') : L.only (Z ∪ Z') = L.only Z + L.only Z' := by
  simp only [only, L.cut_union m m' d, (L.off_cut _).left_add (L.off_cut _)]

theorem only_biUnion {F : Finset α} {Z : α → Set H} (m : ∀ n ∈ F, MeasurableSet (Z n)) (d : (F : Set α).PairwiseDisjoint Z) :
    L.only (⋃ n ∈ F, Z n) = ∑ n ∈ F, L.only (Z n) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert n F k ih =>
    rw [Finset.forall_mem_insert] at m; rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem k] at d
    rw [Finset.set_biUnion_insert, only_union m.1 (F.measurableSet_biUnion m.2) (by simpa using d.2), ih m.2 d.1, Finset.sum_insert k]

theorem commute_only_app (Z) (h : IsOper A) : Commute (L.only Z) (L.app A) := (L.off_cut Z).commute_app h
theorem only_app (Z) (h : IsOper A) (s) : L.only Z (L.app A s) = L.app A (L.only Z s) := LinearMap.congr_fun (commute_only_app Z h).eq s
theorem only_mul (Z) (h : IsMult f) (s) : L.only Z (L.mul f s) = L.mul f (L.only Z s) := only_app Z h.isOper s

variable (L) in
structure Patch where
  set : Set H
  pt : H
  measurable : MeasurableSet set
  mem : pt ∈ set
  subset : set ⊆ L.window

variable (L) in
def fine : Filter L.Patch := ⨅ Y : {Y : Set H // MeasurableSet Y}, 𝓟 {Z | ∀ g ∈ Z.set, g ∈ Y.1 ↔ Z.pt ∈ Y.1}

theorem fine_mem (m : MeasurableSet Z) : ∀ᶠ Y in L.fine, ∀ g ∈ Y.set, g ∈ Z ↔ Y.pt ∈ Z := mem_iInf_of_mem ⟨Z, m⟩ (mem_principal_self _)

open Classical in
theorem fine_inter (m : MeasurableSet Z) : ∀ᶠ Y in L.fine, Y.set ∩ Z = if Y.pt ∈ Z then Y.set else ∅ := (fine_mem m).mono fun Y h => by grind

open Classical in
theorem fine_cut (m : MeasurableSet Z) : ∀ᶠ Y in L.fine, L.cut Z * L.cut Y.set = if Y.pt ∈ Z then L.cut Y.set else 0 := (fine_inter m).mono fun Y h => by
  rw [← L.cut_inter m Y.measurable, Set.inter_comm, h, apply_ite L.cut, cut_bot]

theorem fine_weight (w : IsWeight ρ) (R) : ∀ᶠ Z in L.fine, ∀ i, ∀ g ∈ Z.set, Set.EqOn (ρ i g) (ρ i Z.pt) (region P R) := by
  obtain ⟨S, m, h⟩ := w.step R _ L.bounded
  filter_upwards [S.eventually_all.2 fun Y k => fine_mem (m Y k)] with Z k i g m z r
  exact congr($(h g (subset_closure (Z.subset m)) _ (subset_closure (Z.subset Z.mem)) fun Y n => k Y n g m) i ⟨z, r⟩)

variable [OpensMeasurableSpace H]

private theorem cut_window' (m : MeasurableSet Z) : L.cut (Z ∩ L.window) = L.cut Z := by
  rw [L.cut_inter m L.isOpen_window.measurableSet, L.cut_window, ← L.cut_inter m .univ, Set.inter_univ]

theorem only_congr (m : MeasurableSet Z) (m' : MeasurableSet Z') (e : ∀ g ∈ L.window, g ∈ Z ↔ g ∈ Z') : L.only Z = L.only Z' := by
  rw [only, only, ← cut_window' m, ← cut_window' m']; congr 2; grind

private theorem set_induction {Q : Set H → Prop} (m : MeasurableSet Z) (e : Q ∅)
    (u : ∀ Y Y', MeasurableSet Y → MeasurableSet Y' → Disjoint Y Y' → Q Y → Q Y' → Q (Y ∪ Y')) (h : ∀ᶠ Y in L.fine, Y.set ⊆ Z → Q Y.set) : Q (Z ∩ L.window) := by
  obtain ⟨S, f, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  have w := L.isOpen_window.measurableSet
  induction S, f using Set.Finite.induction_on generalizing Z with
  | empty =>
    obtain k | ⟨g, k⟩ := (Z ∩ L.window).eq_empty_or_nonempty
    exacts [k ▸ e, @h ⟨_, g, m.inter w, k, Set.inter_subset_right⟩ (by simp) Set.inter_subset_left]
  | @insert Y S _ f ih =>
    have k {W} (n : MeasurableSet W) (c : ∀ g ∈ W, ∀ g' ∈ W, g ∈ Y.1 ↔ g' ∈ Y.1) : Q (Z ∩ W ∩ L.window) :=
      ih (m.inter n) (by filter_upwards [‹∀ᶠ _ in _, _›] with _ h l using h (l.trans Set.inter_subset_left)) fun X a l =>
        h (by rw [Set.biInter_insert]; exact ⟨fun g m => c _ (l m).2 _ (l X.mem).2, a⟩) (l.trans Set.inter_subset_left)
    simpa [← Set.union_inter_distrib_right] using u _ _ ((m.inter Y.2).inter w) ((m.inter Y.2.compl).inter w)
      (Set.disjoint_left.2 fun _ a b => b.1.2 a.1.2) (k Y.2 fun _ a _ => iff_of_true a) (k Y.2.compl fun _ a _ => iff_of_false a)

theorem fine_induction (Q : Bop K → Prop) (m : MeasurableSet Z) (zero : Q 0) (add : ∀ a b, Q a → Q b → Q (a + b))
    (h : ∀ᶠ Y in L.fine, Y.set ⊆ Z → Q (L.cut Y.set)) : Q (L.cut Z) :=
  cut_window' (L := L) m ▸ set_induction (Q := fun Z => Q (L.cut Z)) m (by rwa [cut_bot]) (fun _ _ m n d => L.cut_union m n d ▸ add _ _) h

theorem exists_patches {Q : L.Patch → Prop} (h : ∀ᶠ Z in L.fine, Q Z) : ∃ E : Finset L.Patch, ∀ᶠ Y in L.fine, ∃ Z ∈ E, Q Z ∧ Y.set ⊆ Z.set := by
  classical
  obtain ⟨E, k⟩ := set_induction (L := L) (Q := fun Y => ∃ E : Finset L.Patch, ∀ g ∈ Y, ∃ Z ∈ E, Q Z ∧ g ∈ Z.set) .univ (by simp)
    (fun _ _ _ _ _ ⟨E, a⟩ ⟨F, b⟩ => ⟨E ∪ F, fun g m => m.elim (fun m => (a g m).imp (by simp +contextual)) fun m => (b g m).imp (by simp +contextual)⟩)
    (h.mono fun Z h _ => ⟨{Z}, by simp +contextual [h]⟩)
  refine ⟨E, (E.eventually_all.2 fun Z _ => fine_mem Z.measurable).mono fun Y h => ?_⟩
  obtain ⟨Z, m, q, k⟩ := k _ ⟨trivial, Y.subset Y.mem⟩
  exact ⟨Z, m, q, fun g n => (h Z m g n).2 k⟩

theorem spanned_of_fine {β : Type} {Λ} {s : β → Bop K} (m : MeasurableSet Z) (h : ∀ᶠ Y in L.fine, Y.set ⊆ Z → Spanned L.chart Λ fun z => L.cut Y.set * s z) :
    Spanned L.chart Λ fun z => L.cut Z * s z :=
  fine_induction (fun a => Spanned L.chart Λ fun z => a * s z) m (by simp only [zero_mul]; exact .zero) (fun _ _ h k => by simp only [add_mul]; exact h.add k) h

theorem eq_zero_of_fine {s : L.Fun} (e : L.only .univ s = s) (h : ∀ᶠ Z in L.fine, L.only Z.set s = 0) : s = 0 := Jets.Fun.ext fun z => by
  rw [← e, only_apply]
  exact fine_induction (· * s z = 0) .univ (by simp) (by simp +contextual [add_mul]) (h.mono fun _ h _ => by rw [← only_apply, h]; rfl)

end Cuts

end SteinbergRankThree.Lam
