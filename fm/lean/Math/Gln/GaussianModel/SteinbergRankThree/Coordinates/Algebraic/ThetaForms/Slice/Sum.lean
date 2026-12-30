import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.SingleOrder

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

structure Shrunk (L : Cuts K Hs G) (M : Cuts K AffineLeaf AffineTransversal) (S : Set Site) (Z₀ : Set G) (E : ∀ i, Finset (L.Idx i)) where
  cut : Set AffineTransversal → Bop K
  on_cut (W) : (cut W).On (S ∪ M.chart.sites)ᶜ
  cut_mul {W W'} : MeasurableSet W → MeasurableSet W' → cut W * M.cut W' = M.cut (W ∩ W')
  base_mul (W) : L.cut Z₀ * M.cut W = M.cut W
  keep_mul (W) : L.keep E * M.cut W = M.cut W
  base_subset : L.sites ∪ L.chart.sites ⊆ S
  subset : S ⊆ M.sites

variable {L : Cuts K Hs G} {M : Cuts K AffineLeaf AffineTransversal} {S : Set Site} {Z₀ Z₁ : Set G} {E : ∀ i, Finset (L.Idx i)} {F : Finset ℝ} {W : ℝ → Set AffineTransversal}

private theorem left_only {x : Bop K} (o : M.Off x) {W W'} (e : x * M.cut W = M.cut W') (t) : M.left x (M.only W t) = M.only W' t :=
  Jets.Fun.ext fun y => by rw [o.left_apply, M.only_apply, M.only_apply, ← mul_assoc, e]

def sumSlice (X : ∀ r : F, Store L.toJets M.toJets E r) (W : ℝ → Set AffineTransversal) : M.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun := ∑ r, (X r).map ∘ₗ M.only (W r)

theorem sumSlice_apply (X : ∀ r : F, Store L.toJets M.toJets E r) (t) : sumSlice X W t = ∑ r, (X r).map (M.only (W r) t) := LinearMap.sum_apply ..

namespace Shrunk

section

variable (h : Shrunk L M S Z₀ E) (X : ∀ r : F, Store L.toJets M.toJets E r) (m : ∀ r, MeasurableSet (W r)) (d : Pairwise fun r s => Disjoint (W r) (W s))
include h

theorem disjoint : Disjoint L.sites M.chart.sites ∧ Disjoint (L.chart.sites : Set Site) M.chart.sites :=
  Set.disjoint_union_left.1 (M.disjoint.mono_left (h.base_subset.trans h.subset))

theorem apart : Disjoint (S ∪ M.chart.sites)ᶜ M.chart.sites ∧ Disjoint (S ∪ M.chart.sites)ᶜ L.chart.sites := by
  have := h.base_subset
  simp only [Set.disjoint_compl_left_iff_subset]; grind

include m d

theorem part (x : F → M.Fun) (r : F) : L.left (h.cut (W r)) (∑ r, (X r).map (M.only (W r) (x r))) = (X r).map (M.only (W r) (x r)) := by
  simp only [map_sum, ← Store.map_left _ (h.on_cut _) h.apart.1 h.apart.2, left_only (.of_on (h.on_cut _) h.apart.1) (h.cut_mul (m _) (m _))]
  rw [Fintype.sum_eq_single r fun s n => by simp [(d (Subtype.val_injective.ne n.symm)).inter_eq], Set.inter_self]

theorem left_sumSlice (t) : L.left (∑ r, M.keep (X r).C * h.cut (W r)) (sumSlice X W t) = sumSlice X W t := by
  have c := fun W => Jets.Off.of_on (J := L.toJets) (h.on_cut W) h.apart.2
  have o : L.Off (∑ r, M.keep (X r).C * h.cut (W r)) := fun q =>
    .sum_right _ _ _ fun r _ => (Jets.Off.of_on (M.on_keep _) h.disjoint.2.symm q).mul_right (c _ q)
  ext1 z
  rw [o.left_apply, Finset.sum_mul, sumSlice_apply]
  simp only [mul_assoc, ← (c _).left_apply, h.part X m d, Store.keep_map]; simp

theorem taylor_sumSlice (z η t) : L.app (fun i => taylorPoly (expo η i) z) (sumSlice X W t) = 0 ↔ ∀ r ∈ F, box M (W r) z η r t = 0 := by
  simp only [sumSlice_apply, map_sum, Store.taylor_map, ← M.only_app _ (isOper_boxPoly ..)]
  refine ⟨fun c r n => ?_, fun c => Finset.sum_eq_zero fun r _ => (congrArg _ (c r r.2)).trans (map_zero _)⟩
  have i := box_box (L := M) (z := z) (η := η) (η' := η) (r := r) (r' := r) (m r) (m r) t
  simp only [min_self, box, Module.End.mul_apply, ← M.only_app _ (isOper_boxPoly ..), M.only_only (m r) (m r), Set.inter_self] at i ⊢
  ext1 y
  have o : M.Off (L.keep E) := .of_on (L.on_keep E) h.disjoint.2
  have := (X ⟨r, n⟩).box_eq_zero ((h.part X m d _ _).symm.trans ((congrArg _ c).trans (map_zero _))) z η y
  rwa [← M.only_app _ (isOper_boxPoly ..), ← o.left_apply, left_only o (h.keep_mul _), i] at this

end

theorem exists_slice {M : Lam.Label K AffineLeaf Aff AffineTransversal} (h : Shrunk L M.toCuts S Z₀ E) (X : ∀ r : F, Store L.toJets M.toJets E r) (z : MeasurableSet Z₁)
    {B A A' : Addr → ℝ} (b : Measurable B) (a : Measurable A) (a' : Measurable A') (l : ∀ u, A' u ≤ B u ∧ B u ≤ max (A u) 0)
    (f : ∀ u, 0 < B u → B u ∈ F) {H w₀ : ℝ} (q : ∀ r ∈ F, r ≤ H) (p : 0 < H) (w : 0 < w₀)
    (k : L.unit * volume.real Z₀ * ∑ r : F, (h.cut (Z₁ ×ˢ {u | B (-u) = r}) * M.keep (X r).C).rank ≤ M.unit * volume.real Z₁ * mass A / density) :
    Nonempty (Slice L M S Z₀ Z₁ A A' w₀ (6 * (w₀ + H))) := by
  let W (r) : Set AffineTransversal := Z₁ ×ˢ {u | B (-u) = r}
  have m (r) : MeasurableSet (W r) := z.prod (b.comp measurable_neg (.singleton r))
  have d : Pairwise fun r s => Disjoint (W r) (W s) := fun r s n => Set.disjoint_left.2 fun _ a b => n (a.2.symm.trans b.2)
  have e {y η t} : L.app (fun i => taylorPoly (expo η i) y) (sumSlice X W t) = 0 ↔ t ∈ cell M.toCuts Z₁ y η B := by
    simp only [h.taylor_sumSlice X m d, cell_eq_iInf z b f, Submodule.mem_iInf, LinearMap.mem_ker, W]
  refine ⟨sumSlice X W, _, ?_, ?_, fun t => ?_, h.left_sumSlice X m d, fun {y} v t => ?_,
    fun c => e.2 (cell_anti z z b a le_rfl le_rfl (fun u => (l u).2) c),
    fun c => cell_anti z z a' b le_rfl le_rfl (fun u => le_max_of_le_left (l u).1) (e.1 c), fun {_ t} c => ?_⟩
  · exact .sum fun r _ => ((M.on_keep _).mono (M.disjoint.mono_left h.subset).subset_compl_left).mul ((h.on_cut _).mono (by simp))
  · have := L.unit_pos
    grw [Bop.rank_sum_le]; simpa only [((h.on_cut _).commute (M.on_keep _) h.apart.1).eq] using k
  · simp only [sumSlice_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Cuts.only, ← (X r).map_left (L.on_cut Z₀) h.disjoint.1 L.disjoint, left_only (.of_on (L.on_cut _) h.disjoint.1) (h.base_mul _)]
  · have o : y.On (S ∪ M.chart.sites)ᶜ := .mono v (by grw [h.subset])
    simp only [sumSlice_apply, map_sum, ← v.left_only, Store.map_left _ o h.apart.1 h.apart.2]
  rw [sumSlice_apply]
  refine sum_mem fun r _ => ?_
  obtain ⟨τ, u⟩ := exists_bdd_onBase c w p (q r r.2)
  have := (X r).app_map .id (M.only (W r) t)
  rw [Jets.app_id, Module.End.one_apply, ← M.only_app _ (isOper_onBase r .id)] at this
  refine this ▸ ⟨τ + 6 * (w₀ + H), fun R => (X r).bdd ?_⟩
  rw [show ⇑(M.only (W r) _) = _ from funext (M.only_apply _ _)]
  exact ((u _).mul_left (u := 0) (M.off_cut _) (by simpa using M.norm_cut _)).mono le_rfl (by push_cast; linarith)

end Shrunk
end SteinbergRankThree.Coordinates.Theta
