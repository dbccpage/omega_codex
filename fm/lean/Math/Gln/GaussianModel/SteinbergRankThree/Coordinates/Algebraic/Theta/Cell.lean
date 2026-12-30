import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.TaylorPolynomial
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type*}

def box (L : Cuts K AffineLeaf AffineTransversal) (S : Set AffineTransversal) (z : Hs) (η r : ℝ) : L.End := L.only S * L.app fun i => boxPoly (expo η i) (expo r i) z

def substitutionOp (L : Cuts K AffineLeaf AffineTransversal) (a : D) : L.End := L.app fun _ f y => f (slide (matL a) y)

def Avoids (L : Cuts K AffineLeaf AffineTransversal) (y : Bop K) : Prop := y.On (L.sites ∪ L.chart.sites)ᶜ

variable {L : Cuts K AffineLeaf AffineTransversal} {s : L.Fun} {S S' : Set AffineTransversal} {Z Z' : Set G} {z : Hs} {η η' r r' : ℝ} {A A' : Addr → ℝ} {y : Bop K}

@[simp] theorem substitutionOp_zero : substitutionOp L 0 = 1 := by simp [substitutionOp]

@[simp] theorem substitutionOp_substitutionOp (a b) (s : L.Fun) : substitutionOp L a (substitutionOp L b s) = substitutionOp L (a + b) s := by
  rw [← Module.End.mul_apply, substitutionOp, substitutionOp, ← Jets.app_comp (isOper_slide _) (isOper_slide _)]; simp [substitutionOp, add_comm]

theorem only_substitutionOp (S a) (s : L.Fun) : L.only S (substitutionOp L a s) = substitutionOp L a (L.only S s) := Cuts.only_app _ (isOper_slide _) _

theorem box_apply (s) : box L S z η r s = L.only S (L.app (fun i => boxPoly (expo η i) (expo r i) z) s) := rfl

theorem box_substitutionOp (a) (s : L.Fun) :
    box L S z η r (substitutionOp L a s) = L.only S (L.app (fun i f => boxPoly (expo η i) (expo r i) z fun y => f (slide (matL a) y)) s) := by
  rw [Jets.app_comp (isOper_boxPoly η r z) (isOper_slide _)]; rfl

theorem box_of_nonpos (h : η ≤ 0 ∨ r ≤ 0) : box L S z η r = 0 := by
  rw [box, show (fun i : σ => boxPoly (expo η i) (expo r i) z) = fun _ _ => 0 by ext; obtain h | h := h <;> simp [exponent_eq_zero_of_nonpos h], Jets.app_zero, mul_zero]

theorem only_box (m : MeasurableSet S) (m' : MeasurableSet S') (s) : L.only S (box L S' z η r s) = box L (S ∩ S') z η r s :=
  Cuts.only_only m m' _

theorem box_only (m : MeasurableSet S) (m' : MeasurableSet S') (s) : box L S z η r (L.only S' s) = box L (S ∩ S') z η r s := by
  rw [box_apply, ← Cuts.only_app _ (isOper_boxPoly ..)]; exact only_box m m' s

theorem box_box (m : MeasurableSet S) (m' : MeasurableSet S') (s) : box L S z η r (box L S' z η' r' s) = box L (S ∩ S') z (η ⊓ η') (r ⊓ r') s := by
  have k (a b : ℝ) : ∀ᶠ i : σ in σ.𝒰, expo (a ⊓ b) i = expo a i ⊓ expo b i := by
    obtain h | h := le_total a b <;> exact (scaledExponent_mono h).mono fun _ k => by simp [h, k]
  have o (η r) := isOper_boxPoly (σ := σ) η r z
  rw [box_apply s, box_only m m', box_apply, box_apply, ← Module.End.mul_apply (L.app _), ← Jets.app_comp (o ..) (o ..),
    Jets.app_congr ((o η r).comp (o η' r')) (o (η ⊓ η') (r ⊓ r'))]
  filter_upwards [k η η', k r r'] with i a b f h; rw [a, b, boxPoly_boxPoly h]

theorem box_eq_zero_of_le (h : box L S' z η' r' s = 0) (m : MeasurableSet S) (m' : MeasurableSet S') (l : S ∩ L.window ⊆ S') (e : η ≤ η') (k : r ≤ r') :
    box L S z η r s = 0 := by
  have := congrArg (box L S z η r) h
  rwa [box_box m m', map_zero, inf_eq_left.2 e, inf_eq_left.2 k, box, Cuts.only_congr (m.inter m') m fun _ w => and_iff_left_of_imp fun a => l ⟨a, w⟩] at this

theorem box_eq_zero_of_cover {F : Finset ι} {T : ι → Set AffineTransversal} (m : MeasurableSet S) (m' : ∀ k ∈ F, MeasurableSet (T k))
    (c : S ∩ L.window ⊆ ⋃ k ∈ F, T k) (h : ∀ k ∈ F, box L (T k) z η r s = 0) : box L S z η r s = 0 := by
  classical
  refine box_eq_zero_of_le ?_ m (F.measurableSet_biUnion m') c le_rfl le_rfl
  clear c
  induction F using Finset.induction with
  | empty => simp [box]
  | insert k F _ i =>
    rw [Finset.forall_mem_insert] at m' h
    have u := F.measurableSet_biUnion m'.2
    rw [Finset.set_biUnion_insert, ← Set.union_sdiff_self, box_apply, Cuts.only_union m'.1 (u.diff m'.1) Set.disjoint_sdiff_right]
    exact (congrArg₂ _ h.1 (box_eq_zero_of_le (i m'.2 h.2) (u.diff m'.1) u (fun _ a => a.1.1) le_rfl le_rfl)).trans (add_zero _)

variable (L) in
theorem exists_bdd_boxes {R} (h : z ∈ region Hs R) (η r₀ R') :
    ∃ C, ∀ r ≤ r₀, ∀ S (s : L.Fun) t, L.Bdd (R + 1) t s → L.Bdd R' (t + C) (box L S z η r s) := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has z
  refine (exists_boxPoly_le (σ := σ) h η r₀ R').imp fun C c r l S s t b => ?_
  have : L.Bdd R' (t + C) _ := Jets.In.bdd (𝕜 := 𝕜) <| ((b.lies_app fun _ => isOper_boxPoly η r z).apply ()).mono <| (c r l).mono fun i c =>
    Set.image_subset_iff.2 <| Set.image_subset_iff.2 fun f m =>
      ⟨(isLinear_boxPoly k ..).isFn (m.1.mono bot_le), fun y a => (c _ _ f m y a).trans (Lam.size_add ..).ge⟩
  simpa only [← Cuts.only_apply, add_zero, box_apply] using this.mul_left (L.off_cut S) (u := 0) (by simpa using L.norm_cut S)

variable (L) in
theorem exists_bdd_box {R} (h : z ∈ region Hs R) (η r R') : ∃ C, ∀ S (s : L.Fun) t, L.Bdd (R + 1) t s → L.Bdd R' (t + C) (box L S z η r s) :=
  (exists_bdd_boxes L h η r R').imp fun _ h => h r le_rfl

theorem mem_cell : s ∈ cell L Z z η A ↔ ∀ r, box L (Z ×ˢ {u | r ≤ A (-u)}) z η r s = 0 := Submodule.mem_iInf _

theorem measurableSet_above (m : MeasurableSet Z) (a : Measurable A) (r) : MeasurableSet (Z ×ˢ {u | r ≤ A (-u)}) :=
  m.prod (a.comp measurable_neg measurableSet_Ici)

theorem measurableSet_layer (m : MeasurableSet Z) (a : Measurable A) (r) : MeasurableSet (Z ×ˢ {u | A (-u) = r}) :=
  m.prod (a.comp measurable_neg (measurableSet_singleton r))

theorem mem_cell_iff (m : MeasurableSet Z) (a : Measurable A) : s ∈ cell L Z z η A ↔
    ∀ r > 0, ∀ S, MeasurableSet S → S ⊆ L.window → (∀ x ∈ S, x.1 ∈ Z ∧ r ≤ A (-x.2)) → box L S z η r s = 0 := by
  have k := measurableSet_above m a
  refine mem_cell.trans ⟨fun h r _ S u _ l => box_eq_zero_of_le (h r) u (k r) (fun x a => l x a.1) le_rfl le_rfl, fun h r => ?_⟩
  obtain p | p := le_or_gt r 0
  · rw [box_of_nonpos (.inr p)]; rfl
  have u := (k r).inter L.isOpen_window.measurableSet
  exact box_eq_zero_of_le (h r p _ u Set.inter_subset_right fun _ a => a.1) (k r) u le_rfl le_rfl le_rfl

theorem cell_of_nonpos (h : η ≤ 0) : cell L Z z η A = ⊤ := top_unique fun _ _ => by simp [mem_cell, box_of_nonpos (.inl h)]

theorem cell_anti (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Measurable A) (a' : Measurable A') (l : Z ⊆ Z') (e : η ≤ η')
    (k : ∀ u, A u ≤ max (A' u) 0) : cell L Z' z η' A' ≤ cell L Z z η A := fun _ h => (mem_cell_iff m a).2 fun r p _ u _ v =>
  box_eq_zero_of_le (mem_cell.1 h r) u (measurableSet_above m' a' r)
    (fun x i => ⟨l (v x i.1).1, (le_max_iff.1 ((v x i.1).2.trans (k _))).resolve_right p.not_ge⟩) e le_rfl

theorem full_cell : Lam.Full (cell L Z z η A) := .iInf fun _ => .ker _

theorem cell_iUnion [Finite ι] {Z : ι → Set G} (m : ∀ k, MeasurableSet (Z k)) (a : Measurable A) : cell L (⋃ k, Z k) z η A = ⨅ k, cell L (Z k) z η A := by
  have := Fintype.ofFinite ι
  exact le_antisymm (le_iInf fun k => cell_anti (m k) (.iUnion m) a a (Set.subset_iUnion ..) le_rfl (by simp)) fun s h => mem_cell.2 fun r =>
    box_eq_zero_of_cover (F := .univ) (measurableSet_above (.iUnion m) a r) (fun k _ => measurableSet_above (m k) a r) (by simp [Set.iUnion_prod_const])
      fun k _ => mem_cell.1 ((Submodule.mem_iInf _).1 h k) r

theorem cell_union (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Measurable A) : cell L (Z ∪ Z') z η A = cell L Z z η A ⊓ cell L Z' z η A := by
  rw [Set.union_eq_iUnion, cell_iUnion (by simp [m, m']) a, iInf_bool_eq]; rfl

theorem cell_sup (m : MeasurableSet Z) (a : Measurable A) (a' : Measurable A') : cell L Z z η (A ⊔ A') = cell L Z z η A ⊓ cell L Z z η A' :=
  le_antisymm (le_inf (cell_anti m m a (a.sup a') le_rfl le_rfl (by simp)) (cell_anti m m a' (a.sup a') le_rfl le_rfl (by simp))) fun s h =>
    mem_cell.2 fun r => box_eq_zero_of_cover (F := .univ) (T := fun b => Z ×ˢ {u | r ≤ cond b A A' (-u)}) (measurableSet_above m (a.sup a') r)
      (by simp [measurableSet_above, m, a, a']) (fun x ⟨⟨p, q⟩, _⟩ => by simpa [p, or_comm] using q)
      (by rintro ⟨⟩ _; exacts [mem_cell.1 h.2 r, mem_cell.1 h.1 r])

theorem only_mem_cell (h : s ∈ cell L Z z η A) (m : MeasurableSet Z) (a : Measurable A) (k : MeasurableSet S) : L.only S s ∈ cell L Z z η A :=
  mem_cell.2 fun r => by
    have u := measurableSet_above m a r
    rw [box_only u k, Set.inter_comm, ← only_box k u, mem_cell.1 h, map_zero]

theorem only_mem_cell_iff (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Measurable A) :
    L.only (Z' ×ˢ .univ) s ∈ cell L Z z η A ↔ s ∈ cell L (Z ∩ Z') z η A := by
  simp only [mem_cell, box_only (measurableSet_above m a _) (m'.prod .univ), Set.prod_inter_prod, Set.inter_univ]

theorem cell_eq_iInf (m : MeasurableSet Z) (a : Measurable A) {F : Finset ℝ} (h : ∀ u, 0 < A u → A u ∈ F) :
    cell L Z z η A = ⨅ r ∈ F, LinearMap.ker (box L (Z ×ˢ {u | A (-u) = r}) z η r) := by
  have k := measurableSet_layer m a
  refine le_antisymm (le_iInf₂ fun r _ s c => box_eq_zero_of_le (mem_cell.1 c r) (k r) (measurableSet_above m a r)
    (fun _ a => ⟨a.1.1, Eq.ge a.1.2⟩) le_rfl le_rfl) fun s c => (mem_cell_iff m a).2 fun r p S u _ l => ?_
  simp only [Submodule.mem_iInf] at c
  exact box_eq_zero_of_cover (F := {q ∈ F | r ≤ q}) u (fun q _ => k q)
    (fun x i => have ⟨a, b⟩ := l x i.1; Set.mem_biUnion (Finset.mem_filter.2 ⟨h _ (p.trans_le b), b⟩) ⟨a, rfl⟩)
    fun q i => have ⟨a, b⟩ := Finset.mem_filter.1 i; box_eq_zero_of_le (c q a) (k q) (k q) Set.inter_subset_left le_rfl b

theorem layer_inter_layer (n : r ≠ r') : Z ×ˢ {u | A (-u) = r} ∩ Z ×ˢ {u | A (-u) = r'} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => n (h.1.2.symm.trans h.2.2)

theorem cell_eq_ker (m : MeasurableSet Z) (a : Measurable A) {F : Finset ℝ} (h : ∀ u, 0 < A u → A u ∈ F) :
    cell L Z z η A = LinearMap.ker (∑ r ∈ F, box L (Z ×ˢ {u | A (-u) = r}) z η r) := by
  have k := measurableSet_layer m a
  ext s
  simp only [cell_eq_iInf m a h, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply]
  refine ⟨Finset.sum_eq_zero, fun e r i => ?_⟩
  have := congrArg (L.only (Z ×ˢ {u | A (-u) = r})) e
  simp only [map_sum, map_zero, only_box (k _) (k _)] at this
  rwa [Finset.sum_eq_single_of_mem r i fun _ _ n => by rw [layer_inter_layer n.symm]; simp [box], Set.inter_self] at this

namespace Avoids
variable (h : Avoids L y)
include h

theorem off : L.Off y := .of_on h (disjoint_compl_left.mono_right Set.subset_union_right)

theorem commute_cut (S) : Commute y (L.cut S) := Bop.On.commute h (L.on_cut S) (disjoint_compl_left.mono_right Set.subset_union_left)

theorem left_only (S) (s : L.Fun) : L.left y (L.only S s) = L.only S (L.left y s) := by
  ext1; simp only [h.off.left_apply, Cuts.only_apply, (h.commute_cut S).left_comm]

theorem left_box (s) : L.left y (box L S z η r s) = box L S z η r (L.left y s) :=
  (h.left_only ..).trans (congrArg _ (LinearMap.congr_fun (h.off.commute_app (isOper_boxPoly ..)) s))

theorem left_substitutionOp (a s) : L.left y (substitutionOp L a s) = substitutionOp L a (L.left y s) := LinearMap.congr_fun (h.off.commute_app (isOper_slide _)) s

theorem left_mem_cell (m : s ∈ cell L Z z η A) : L.left y s ∈ cell L Z z η A := mem_cell.2 fun r => by rw [← h.left_box, mem_cell.1 m, map_zero]

theorem valued_ker : valued L (Bop.val y).ker = LinearMap.ker (L.left y) := by
  ext s
  simp only [LinearMap.mem_ker, Jets.Fun.ext_iff, h.off.left_apply, Jets.coe_zero, Pi.zero_apply]
  exact forall_congr' fun z => by rw [← Bop.val_injective.eq_iff, DFunLike.ext_iff]; simp

theorem cell_sup_valued (e : y * y = y) : cell L Z z η A ⊔ valued L (Bop.val y).ker = (cell L Z z η A).comap (L.left y) := by
  rw [h.valued_ker]
  exact le_antisymm (sup_le (fun _ => h.left_mem_cell) (LinearMap.ker_le_comap _)) fun s m =>
    Submodule.mem_sup.2 ⟨_, m, s - L.left y s, by rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← h.off.left_mul h.off, e, sub_self], by simp⟩

end Avoids

theorem exists_avoids {Y : K.Sub Unit} (h : On (L.sites ∪ L.chart.sites)ᶜ Y) : ∃ y, Avoids L y ∧ y * y = y ∧ ‖y‖ ≤ 1 ∧ (Bop.val y).ker = Y := by
  obtain ⟨e, o, n, i, rfl⟩ := Bop.exists_proj_off (L.countable.union L.chart.sites.countable_toSet) h
  refine ⟨1 - e, Bop.On.one.sub o, IsIdempotentElem.one_sub i, ?_, SetLike.ext fun x => ?_⟩
  · rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max ..).trans (by simpa)
  suffices x = Bop.val e x ↔ ∃ u, Bop.val e u = x by simpa [sub_eq_zero]
  exact ⟨fun k => ⟨x, k.symm⟩, fun ⟨u, k⟩ => k ▸ congr(Bop.val $i.symm u)⟩

end SteinbergRankThree.Coordinates.Theta
