import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Data

noncomputable section
namespace SteinbergForms.Leaf
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory Set
open SteinbergRankThree (Bop AdicField ordOp)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n j k : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

namespace Labelled

abbrev LabelExponent (n : ℕ) := Matrix (Fin n) (Fin n) ℚ_[ℓ]

variable (n k) in
def box : AddSubgroup (LabelExponent n) where
  carrier := {c | ∀ i j, ‖c i j‖ ≤ ℓ ^ k}
  zero_mem' := by simp
  add_mem' a b i j := norm_add_le' (a i j) (b i j)
  neg_mem' := by simp

theorem mem_box {c : LabelExponent n} : c ∈ box n k ↔ ∀ i j, ‖c i j‖ ≤ ℓ ^ k := .rfl

theorem box_mono (l : j ≤ k) : box n j ≤ box n k := fun _ h i j => (h i j).trans (pow_le_pow_right₀ ell_gt.le l)

private theorem box_eq : (box n k : Set (LabelExponent n)) = (Metric.closedBall (0 : ℚ_[ℓ]) (ℓ ^ k)).matrix := by ext; simp [mem_box, Set.mem_matrix]

theorem isCompact_box : IsCompact (box n k : Set (LabelExponent n)) := box_eq ▸ (isCompact_closedBall ..).matrix

theorem isOpen_box : IsOpen (box n k : Set (LabelExponent n)) := box_eq ▸ (IsUltrametricDist.isOpen_closedBall _ (by simp)).matrix

theorem eventually_box (c : LabelExponent n) : ∀ᶠ k in atTop, c ∈ box n k := by simp only [mem_box, eventually_all, eventually_le_pow, implies_true]

theorem exists_box {C : Set (LabelExponent n)} (h : IsCompact C) : ∃ k, C ⊆ box n k :=
  h.elim_directed_cover _ (fun _ => isOpen_box) (fun c _ => mem_iUnion.2 (eventually_box c).exists) (Monotone.directed_le fun _ _ => box_mono)

theorem relIndex_box : (box n j).relIndex (box n (j + k)) = ℓ ^ (k * n ^ 2) := by
  let h : (Fin n → Fin n → ℤ_[ℓ]) →+ LabelExponent n := .mk' (fun x => .of fun a b => x a b / ℓ ^ (j + k)) fun _ _ => by ext; simp [add_div]
  let r := ((PadicInt.toZModPow (p := ℓ) k).toAddMonoidHom.compLeft (Fin n)).compLeft (Fin n)
  have p := ell_gt_zero
  have a : box n (j + k) = h.range := le_antisymm
    (fun c m => ⟨fun a b => ⟨c a b * ℓ ^ (j + k), by simpa [← div_eq_mul_inv, -Padic.norm_p_pow] using div_le_one_of_le₀ (m a b) (by positivity)⟩, by ext; simp [h]⟩)
    (by rintro _ ⟨x, rfl⟩ a b; simpa [h, -Padic.norm_p_pow] using mul_le_of_le_one_left (pow_pos p (j + k)).le (x a b).norm_le_one)
  have b : (box n j).comap h = r.ker := by
    ext x; simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, funext_iff]
    refine forall₂_congr fun a b => .trans ?_ (RingHom.mem_ker (f := PadicInt.toZModPow k))
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; simp [h, pow_add]; field_simp
  rw [a, ← AddSubgroup.index_comap, b, AddSubgroup.index_ker, r.range_eq_top.2 (ZMod.ringHom_surjective (PadicInt.toZModPow k)).comp_left.comp_left]
  simp [sq, pow_mul]

theorem tsum_measure_eq {α X : Type} [Countable α] [MeasurableSpace X] (μ : Measure X) {E : Set X} {A : α → Set X} (e : MeasurableSet E)
    (m : ∀ a, MeasurableSet (A a)) (z : k ≠ 0) (h : ∀ x ∈ E, Nat.card {a | x ∈ A a} = k) : ∑' a, μ (A a ∩ E) = k * μ E := by
  simp only [← Measure.restrict_apply (m _), ← lintegral_indicator_one (m _)]
  rw [← lintegral_tsum fun a => (measurable_one.indicator (m a)).aemeasurable, ← setLIntegral_const]
  refine setLIntegral_congr_fun e fun x i => (tsum_subtype {a | x ∈ A a} fun _ => (1 : ENNReal)).symm.trans ?_
  have := Nat.finite_of_card_ne_zero (h x i ▸ z)
  rw [ENNReal.tsum_one, ENat.card_eq_coe_natCard, h x i]; rfl

end Labelled

namespace Setting
open Labelled
variable (L : Setting K n Γ G)

@[simp] theorem exponent_one : L.expo 1 = 0 := by simpa using L.exponentMatrixMul 1 1

def monos (Λ : AddSubgroup (LabelExponent n)) : Subgroup L.Aff where
  carrier := {a | L.proj a = 1 ∧ L.expo a ∈ Λ}
  one_mem' := by simp
  mul_mem' a b := by simpa [a.1, b.1, L.exponentMatrixMul] using add_mem a.2 b.2
  inv_mem' {a} h := ⟨by simp [h.1], (add_mem_cancel_left h.2).1 <| by have := L.exponentMatrixMul a a⁻¹; simp [h.1] at this; simp [← this]⟩

def part (Z : Set G) : Bop K := L.label.cut (L.leaf ⁻¹' Z)

structure IsDomain (Λ : AddSubgroup (LabelExponent n)) (F : Set L.Space) : Prop where
  bounded : ∃ k, Λ ≤ box n k
  measurable : MeasurableSet F
  subset : F ⊆ L.domain
  unique (x) : L.leaf x ∈ L.window → ∃! a, a ∈ L.monos Λ ∧ a • x ∈ F

theorem isDomain_base : L.IsDomain L.base L.domain := ⟨⟨_, L.base_le⟩, L.measurable_domain, subset_rfl, L.unique⟩

variable {L} {A B F : Set L.Space} {Z Z' : Set G} {Λ : AddSubgroup (LabelExponent n)} {a b : L.Aff}

theorem expo_mul_of_proj_eq_one (h : L.proj a = 1) : L.expo (a * b) = L.expo a + L.expo b := by simp [L.exponentMatrixMul, h]
theorem leaf_eq (h : L.proj a = 1) (x) : L.leaf (a • x) = L.leaf x := by simp [L.leaf_smul, h]

theorem IsDomain.eq_one (h : L.IsDomain Λ F) (m : a ∈ L.monos Λ) {x} (i : x ∈ F) (j : a • x ∈ F) : a = 1 :=
  (h.unique x (L.leaf_mem _ (h.subset i))).unique ⟨m, j⟩ (by simpa)

variable (L k) in
theorem exists_isDomain : ∃ F, L.IsDomain (box n (k ⊔ L.level)) F := by
  obtain ⟨F, m, h⟩ : ∃ F : Set L.Space, MeasurableSet F ∧ ∀ x, ∃! a, a ∈ L.monos (box n (k ⊔ L.level)) ∧ a • x ∈ F := L.exists_domain _ isCompact_box isOpen_box
  have l : L.monos L.base ≤ L.monos (box n (k ⊔ L.level)) := fun _ => .imp_right fun h => box_mono le_sup_right (L.base_le _ h)
  refine ⟨L.domain ∩ ⋃ u : L.monos L.base, (u.1 • ·) ⁻¹' F, ⟨_, le_rfl⟩, L.measurable_domain.inter (.iUnion fun u => measurable_const_smul u.1 m),
    inter_subset_left, fun x w => existsUnique_of_exists_of_unique ?_ ?_⟩ <;> simp only [mem_inter_iff, mem_iUnion, mem_preimage, ← mul_smul]
  · obtain ⟨a, ⟨i, f⟩, -⟩ := h x
    obtain ⟨u, ⟨j, d⟩, -⟩ := L.isDomain_base.unique (a • x) (by rwa [leaf_eq i.1])
    exact ⟨u * a, mul_mem (l j) i, by rwa [mul_smul], ⟨_, inv_mem j⟩, by simpa⟩
  · rintro a b ⟨i, d, u, f⟩ ⟨j, e, v, g⟩
    obtain rfl := eq_inv_mul_of_mul_eq ((h x).unique ⟨mul_mem (l u.2) i, f⟩ ⟨mul_mem (l v.2) j, g⟩)
    rw [← mul_assoc, L.isDomain_base.eq_one (mul_mem (inv_mem u.2) v.2) e (by simpa only [mul_smul] using d), one_mul]

variable (L k) in
def dom : Set L.Space := (L.exists_isDomain k).choose

variable (L k) in
theorem isDomain_dom : L.IsDomain (box n (k ⊔ L.level)) (L.dom k) := (L.exists_isDomain k).choose_spec

theorem dom_congr (h : j ⊔ L.level = k ⊔ L.level) : L.dom j = L.dom k := by simp only [dom, h]

theorem measurable_dom : MeasurableSet (L.dom k) := (L.isDomain_dom k).measurable

theorem label_eq_zero (m : MeasurableSet A) (h : ∀ x ∈ L.domain, x ∉ A) : L.label.cut A = 0 := by
  simp [← Bop.rank_eq_zero, L.label.isCut.rank_eq m, Measure.real, ProbabilityTheory.cond_apply' m, (Set.disjoint_left.2 h).inter_eq]

theorem label_congr (a : MeasurableSet A) (b : MeasurableSet B) (h : ∀ x ∈ L.domain, x ∈ A ↔ x ∈ B) : L.label.cut A = L.label.cut B := by
  have e {A} (a : MeasurableSet A) : L.label.cut A = L.label.cut (A ∩ L.domain) := by
    have := L.label.isCut.union (a.diff L.measurable_domain) (a.inter L.measurable_domain) disjoint_sdiff_inter
    simpa [label_eq_zero (a.diff L.measurable_domain) fun _ h k => k.2 h] using this
  rw [e a, e b]; congr 1; grind

theorem label_domain : L.label.cut L.domain = 1 := (label_congr L.measurable_domain .univ (by simp)).trans L.label.isCut.univ

theorem label_mul_of_subset (a : MeasurableSet A) (b : MeasurableSet B) (h : B ⊆ A) : L.label.cut A * L.label.cut B = L.label.cut B := by
  rw [← L.label.isCut.inter a b, inter_eq_right.2 h]

theorem sum_label {α : Type} {T : Finset α} {A : α → Set L.Space} (m : ∀ a, MeasurableSet (A a)) (d : (T : Set α).PairwiseDisjoint A) :
    ∑ a ∈ T, L.label.cut (A a) = L.label.cut (⋃ a ∈ T, A a) := by
  classical
  induction T using Finset.induction with
  | empty => simp [label_eq_zero]
  | insert a T h ih =>
    rw [Finset.sum_insert h, ih (d.subset (by simp)), Finset.set_biUnion_insert, L.label.isCut.union (m a) (T.measurableSet_biUnion fun _ _ => m _)]
    exact disjoint_iUnion₂_right.2 fun b k => d (by simp) (by simp [k]) (by grind)

theorem move_eq_zero (h : ∀ x ∈ L.domain, a • x ∉ L.domain) : L.label.move a = 0 := by
  simpa [label_domain, label_eq_zero (L.measurable_domain.const_smul a) (by rintro _ k ⟨x, m, rfl⟩; exact h x m k)] using L.label.move_cut a L.measurable_domain

theorem move_mul_move (a b) : L.label.move a * L.label.move b = L.label.cut (a • L.domain) * L.label.move (a * b) := by
  rw [L.label.move_mul, L.label.move_cut _ (L.measurable_domain.const_smul _), ← mul_smul, mul_inv_cancel_right]

theorem smul_preimage (a : L.Aff) (Z : Set G) : a • L.leaf ⁻¹' Z = L.leaf ⁻¹' (L.toG (L.proj a) • Z) := by
  ext; simp [mem_smul_set_iff_inv_smul_mem, L.leaf_smul]

theorem move_part (m : MeasurableSet Z) (a) : L.label.move a * L.part Z = L.part (L.toG (L.proj a) • Z) * L.label.move a := by
  rw [part, L.label.move_cut a (L.measurable_leaf m), smul_preimage]; rfl

@[simp] theorem part_univ : L.part univ = 1 := L.label.isCut.univ
@[simp] theorem part_empty : L.part ∅ = 0 := by simp [part, label_eq_zero]

@[simp] theorem part_window : L.part L.window = 1 :=
  (label_congr (L.measurable_leaf L.measurable_window) .univ (by simpa using L.leaf_mem)).trans L.label.isCut.univ

theorem part_inter (a : MeasurableSet Z) (b : MeasurableSet Z') : L.part (Z ∩ Z') = L.part Z * L.part Z' :=
  L.label.isCut.inter (L.measurable_leaf a) (L.measurable_leaf b)

theorem part_union (a : MeasurableSet Z) (b : MeasurableSet Z') (d : Disjoint Z Z') : L.part (Z ∪ Z') = L.part Z + L.part Z' :=
  L.label.isCut.union (L.measurable_leaf a) (L.measurable_leaf b) (d.preimage _)

theorem IsDomain.exists_sum (h : L.IsDomain Λ F) (a : L.Aff) : ∃ T : Finset L.Aff, (∀ u ∈ T, u ∈ L.monos Λ) ∧
    ∑ u ∈ T, L.label.cut ((u * a)⁻¹ • F) = L.part ((L.toG (L.proj a))⁻¹ • L.window) := by
  obtain ⟨k, l⟩ := h.bounded
  have f : {u | u ∈ L.monos Λ ∧ ∃ x ∈ L.domain, (u * a) • x ∈ L.domain}.Finite :=
    ((L.finite (L.proj a) (isCompact_box.image (continuous_add_const (L.expo a)))).preimage (mul_left_injective a).injOn).subset
      fun u m => ⟨by simp [m.1.1], ⟨_, l m.1.2, (expo_mul_of_proj_eq_one m.1.1).symm⟩, m.2⟩
  have m (u : L.Aff) := h.measurable.const_smul (u * a)⁻¹
  have e {u} (i : u ∈ L.monos Λ) {x} (j : u • a • x ∈ F) : L.leaf (a • x) ∈ L.window := leaf_eq i.1 _ ▸ L.leaf_mem _ (h.subset j)
  refine ⟨f.toFinset, by simp +contextual, (sum_label m fun u i v j => ?_).trans <|
    label_congr (Finset.measurableSet_biUnion _ fun _ _ => m _) (L.measurable_leaf (L.measurable_smul L.measurable_window _)) fun x d => ?_⟩
  · simp only [Function.onFun, Set.disjoint_left, mem_inv_smul_set_iff, mul_smul]; rw [f.coe_toFinset] at i j
    exact fun n x p q => n ((h.unique _ (e i.1 p)).unique ⟨i.1, p⟩ ⟨j.1, q⟩)
  · simp only [mem_iUnion₂, f.mem_toFinset, mem_preimage, mem_inv_smul_set_iff, smul_eq_mul, ← L.leaf_smul]; simp only [mul_smul]
    exact ⟨fun ⟨u, i, p⟩ => e i.1 p, fun w => (h.unique _ w).exists.imp fun u p => ⟨⟨p.1, x, d, h.subset p.2⟩, p.2⟩⟩

variable (L) in
def cut (k : ℕ) (Z : Set G) : Bop K := L.label.cut (L.dom k ∩ L.leaf ⁻¹' Z)

theorem cut_univ : L.cut k univ = L.label.cut (L.dom k) := by simp [cut]
theorem on_cut : (L.cut k Z).On L.label.sites := L.label.on_cut _
theorem norm_cut : ‖L.cut k Z‖ ≤ 1 := L.label.norm_cut _
theorem commute_cut (a) : Commute (L.cut k Z) (ordOp K L.chart a) := on_cut.commute_ordOp _ L.disjoint a

theorem cut_inter (a : MeasurableSet Z) (b : MeasurableSet Z') : L.cut k (Z ∩ Z') = L.cut k Z * L.cut k Z' := by
  rw [cut, preimage_inter, inter_inter_distrib_left]; exact L.label.isCut.inter (measurable_dom.inter (L.measurable_leaf a)) (measurable_dom.inter (L.measurable_leaf b))

theorem cut_union (a : MeasurableSet Z) (b : MeasurableSet Z') (d : Disjoint Z Z') : L.cut k (Z ∪ Z') = L.cut k Z + L.cut k Z' := by
  rw [cut, preimage_union, inter_union_distrib_left]
  exact L.label.isCut.union (measurable_dom.inter (L.measurable_leaf a)) (measurable_dom.inter (L.measurable_leaf b)) ((d.preimage _).mono inter_subset_right inter_subset_right)

theorem cut_part (m : MeasurableSet Z) : L.cut k univ * L.part Z = L.cut k Z := cut_univ (L := L) ▸ (L.label.isCut.inter measurable_dom (L.measurable_leaf m)).symm

theorem part_cut (m : MeasurableSet Z) : L.part Z * L.cut k univ = L.cut k Z := by
  rw [cut_univ, cut, inter_comm]; exact (L.label.isCut.inter (L.measurable_leaf m) measurable_dom).symm

theorem cut_move_cut (m : a ∈ L.monos (box n k)) (z : a ≠ 1) : L.cut k univ * L.label.move a * L.cut k univ = 0 := by
  have d := measurable_dom (L := L) (k := k)
  rw [cut_univ, mul_assoc, L.label.move_cut _ d, ← mul_assoc, ← L.label.isCut.inter d (d.const_smul a), label_eq_zero (d.inter (d.const_smul a)), zero_mul]
  rintro _ - ⟨j, x, i, rfl⟩; exact z ((L.isDomain_dom k).eq_one ⟨m.1, box_mono le_sup_left m.2⟩ i j)

variable (L) in
theorem exists_exponent_sub_mem (o : IsOpen (Λ : Set (LabelExponent n))) (c) : ∃ a, L.proj a = 1 ∧ L.expo a - c ∈ Λ := by
  obtain ⟨_, ⟨a, h, rfl⟩, k⟩ := L.dense.exists_mem_open (o.preimage (continuous_sub_right c)) ⟨c, by simp⟩
  exact ⟨a, h, k⟩

theorem relIndex_ne_zero : L.base.relIndex (box n k) ≠ 0 :=
  have := isCompact_iff_compactSpace.1 (isCompact_box (n := n) (k := k))
  have := (L.base.addSubgroupOf (box n k)).quotient_finite_of_isOpen (L.isOpen_base.preimage continuous_subtype_val)
  AddSubgroup.index_ne_zero_of_finite

theorem IsDomain.volume_eq (h : L.IsDomain Λ F) (l : L.base ≤ Λ) (z : L.base.relIndex Λ ≠ 0) (m : MeasurableSet Z) :
    volume (L.domain ∩ L.leaf ⁻¹' Z) = L.base.relIndex Λ * volume (F ∩ L.leaf ⁻¹' Z) := by
  have m := L.measurable_leaf m
  rw [← tsum_measure_eq _ (h.measurable.inter m) (fun a : L.monos Λ => measurable_const_smul a.1 L.measurable_domain) z, ← one_mul (volume _), ← Nat.cast_one,
    ← tsum_measure_eq _ (L.measurable_domain.inter m) (fun a : L.monos Λ => measurable_const_smul a.1 h.measurable) one_ne_zero, ← (Equiv.inv _).tsum_eq]
  · congr! 2 with a; rw [← measure_preimage_smul volume a.1]; congr 1; ext; simp [leaf_eq a.2.1, and_left_comm]
  · intro x i
    obtain ⟨a, p, u⟩ := h.unique x (L.leaf_mem _ i.1)
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨⟨a, p.1⟩, p.2⟩, fun b => Subtype.ext (Subtype.ext (u _ ⟨b.1.2, b.2⟩))⟩
  · refine fun x i => Nat.card_eq_of_bijective (fun a => QuotientAddGroup.mk ⟨_, a.1.2.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨a, p⟩, d⟩ ⟨⟨b, q⟩, e⟩ r
      obtain ⟨u, rfl⟩ := mul_right_surjective a b
      have o : L.proj u = 1 := by simpa [p.1] using q.1
      have := L.isDomain_base.eq_one (a := u) ⟨o, by simpa [expo_mul_of_proj_eq_one o, AddSubgroup.mem_addSubgroupOf] using QuotientAddGroup.eq.1 r⟩ d (by rwa [← mul_smul])
      simp [this]
    · rintro ⟨c⟩
      obtain ⟨a, o, p⟩ := L.exists_exponent_sub_mem L.isOpen_base c
      obtain ⟨u, ⟨q, d⟩, -⟩ := L.unique (a • x) (leaf_eq o x ▸ L.leaf_mem _ (h.subset i.1))
      have r : L.expo (u * a) - c ∈ L.base := by rw [expo_mul_of_proj_eq_one q.1, add_sub_assoc]; exact add_mem q.2 p
      exact ⟨⟨⟨u * a, by simp [o, q.1], by simpa using add_mem (l r) c.2⟩, by simpa [mul_smul]⟩, QuotientAddGroup.eq_iff_sub_mem.2 r⟩

variable (L) in
def unit : ℝ := ℓ ^ (L.level * n ^ 2) / (L.base.relIndex (box n L.level) * volume.real L.window)

theorem volume_window_pos : 0 < volume.real L.window := have := L.haar
  ENNReal.toReal_pos (L.isOpen_window.measure_ne_zero _ L.nonempty_window) (measure_ne_top_of_subset subset_closure L.isCompact_window.measure_ne_top)

theorem unit_pos : 0 < L.unit := div_pos (pow_pos ell_gt_zero _) (mul_pos (mod_cast relIndex_ne_zero.bot_lt) volume_window_pos)

theorem rank_cut (m : MeasurableSet Z) (l : L.level ≤ k) : (L.cut k Z).rank = L.unit * volume.real (Z ∩ L.window) / ℓ ^ (k * n ^ 2) := by
  have h := sup_eq_left.2 l ▸ L.isDomain_dom k
  have b : L.base ≤ box n L.level := L.base_le
  have e := congr($(L.volume_leaf m).toReal)
  rw [ProbabilityTheory.cond_apply L.measurable_domain, ProbabilityTheory.cond_apply' m, h.volume_eq (b.trans (box_mono l)) relIndex_ne_zero m,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ b (box_mono l), inter_comm L.window] at e
  rw [cut, L.label.isCut.rank_eq (measurable_dom.inter (L.measurable_leaf m)), Measure.real, ProbabilityTheory.cond_apply L.measurable_domain,
    inter_eq_right.2 (inter_subset_left.trans h.subset), unit]
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  have := ell_gt_zero; have := L.volume_window_pos; have := relIndex_ne_zero (L := L) (k := L.level)
  simp only [relIndex_box, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv (volume L.window), ← measureReal_def] at e ⊢
  push_cast at e; rw [add_mul, pow_add]; field_simp at e ⊢; linarith

end Setting
end SteinbergForms.Leaf
