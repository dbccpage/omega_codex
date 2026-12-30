import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Pullback
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.EdgeIdealBounds
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Coordinates

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Filter Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq V] (S : TwoBlocks ι κ V) {ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0} {τ : σ → (κ → G) → (κ → Hs) → ℝ≥0}

theorem Lam.TwoBlocks.le_tensor₂ {L : V → Label K Hs Γ G} (d : Apart L) {t : (Label.pi L d).Fun} {s : (S.block d).Fun} {r : (S.swap.block d).Fun}
    (e : ∀ z, t z = r (z ∘ S.r) * s (z ∘ S.l)) (o : ∀ x, (r x).On (S.block d).allSitesᶜ) (c : ∀ Z, ((S.swap.block d).cut Z).On (S.block d).allSitesᶜ)
    (u : (Label.pi L d).only univ t = t) (w : IsWeight ρ) (v : IsWeight τ) (a : (S.swap.block d).Le r τ) (b : (S.block d).Le s ρ) :
    (Label.pi L d).Le t fun i g z => τ i (g ∘ S.r) (z ∘ S.r) * ρ i (g ∘ S.l) (z ∘ S.l) := by
  have only {Y Z} (m : MeasurableSet Y) (n : MeasurableSet Z) (z) : (Label.pi L d).only ((· ∘ S.r) ⁻¹' Z ∩ (· ∘ S.l) ⁻¹' Y) t z =
      (S.swap.block d).only Z r (z ∘ S.r) * (S.block d).only Y s (z ∘ S.l) := by
    simp only [Cuts.only_apply]
    rw [Cuts.cut_inter _ (S.swap.measurable_restrict n) (S.measurable_restrict m), S.cut_preimage d m, S.swap.cut_preimage d n]
    simp only [mul_assoc]
    rw [S.swap.cut_mul d u, ← mul_assoc _ _ (t z), ← (S.block d).cut_inter .univ m, univ_inter, e,
      (((S.block d).cut_on_allSites Y).commute (o _) disjoint_compl_right).left_comm]
  obtain ⟨𝕜, h, k⟩ := (a.eventually.and b.eventually).exists
  refine ⟨u, 𝕜, fun R Z ν m l => ?_⟩
  obtain ⟨n, Y, p, M, D, U, -, E⟩ := w.exists_partition R (S.block d).bounded subset_closure (S.block d).isOpen_window.measurableSet
  obtain ⟨n', Y', p', M', D', U', -, E'⟩ := v.exists_partition R (S.swap.block d).bounded subset_closure (S.swap.block d).isOpen_window.measurableSet
  have W := (Label.pi L d).isOpen_window.measurableSet
  have N (j : Fin n × Fin n') := (S.swap.measurable_restrict (M' j.2)).inter (S.measurable_restrict (M j.1))
  refine Cuts.in_of_partition _ m (fun j => (N j).inter W) (fun _ _ n => disjoint_left.2 fun _ a b =>
    n (Prod.ext (D.eq (not_disjoint_iff.2 ⟨_, a.1.2, b.1.2⟩)) (D'.eq (not_disjoint_iff.2 ⟨_, a.1.1, b.1.1⟩)))) ?_ fun j g ⟨z, y, u⟩ => ?_
  · refine (iUnion_inter ..).symm.trans (inter_eq_right.2 fun g w => ?_)
    obtain ⟨a, x⟩ := mem_iUnion.1 ((Set.ext_iff.1 U (g ∘ S.l)).2 fun _ _ => w _ trivial)
    obtain ⟨b, y⟩ := mem_iUnion.1 ((Set.ext_iff.1 U' (g ∘ S.r)).2 fun _ _ => w _ trivial)
    exact mem_iUnion.2 ⟨(a, b), y, x⟩
  rw [Cuts.only_congr ((N j).inter W) (N j) fun _ => and_iff_left, funext (only (M j.1) (M' j.2))]
  exact S.in_mul d.charts (h R _ (τ · (g ∘ S.r)) (M' j.2) (.of_forall fun i g' m z n => ((E' _ _ m.1 i n).trans (E' _ _ y.1 i n).symm).le))
    (k R _ (ρ · (g ∘ S.l)) (M j.1) (.of_forall fun i g' m z n => ((E _ _ m.1 i n).trans (E _ _ y.2 i n).symm).le))
    (fun x => ((c _).mul (o x)).mono (compl_subset_compl.2 subset_union_right)) (l.mono fun _ l => l g ⟨z, u⟩) |> fun h => by simp only [Cuts.only_apply]; exact h

namespace Picard

variable {R : Roots K V} (A : R.At)

theorem Roots.At.inf_le_ideal (w : IsWeight ρ) (v : IsWeight τ) (n : IsNef fun i g z => (A.comap S.r).framings.metric i g z * τ i g z) :
    (A.comap S.r).source.sub ((A.comap S.r).framings.ideal τ) ⊓ (A.comap S.l).source.sub ((A.comap S.l).framings.ideal ρ) ≤
      A.source.sub (A.framings.ideal fun i g z => τ i (g ∘ S.r) (z ∘ S.r) * ρ i (g ∘ S.l) (z ∘ S.l)) := by
  let T := (A.comap S.l).source; let U := (A.comap S.r).source
  have d : Disjoint U.sites T.sites := S.swap.disjoint A.framings.disjoint
  have sub := compl_subset_compl.2 (union_subset T.label_subset T.chart_subset)
  have l := (A.comap S.l).isMetric.1.mul w
  have all := A.isMetric.1.mul ((v.comp (continuous_pi fun a => continuous_apply (S.r a)) S.swap.measurable_restrict S.swap.isFn_restrict).mul
    (w.comp (continuous_pi fun a => continuous_apply (S.l a)) S.measurable_restrict S.isFn_restrict))
  obtain ⟨C⟩ := U.nonempty_coord n T.countable d
  refine ((C.on_b.image_eq (T.on_sub_T _) disjoint_compl_left).trans (congrArg (· ⊓ _) C.range_b)).ge.trans (Lin.Map.image_le_iff.2 (opSpan_le_iff.2 ?_))
  rintro _ ⟨s, ⟨-, m⟩, rfl⟩
  obtain ⟨m, c, b⟩ := (Label.mem_T l).1 m
  have k := Submodule.smul_mem _ (MulOpposite.op (C.b * T.code s)) A.source.sec_mem
  have comm {x : Bop K} (o : x.On T.sites) := (o.commute C.on_b disjoint_compl_right).left_comm
  rw [← Lin.Map.image_le_iff, ← Bop.range_mul]
  refine le_opSpan ⟨_, ⟨k, (Label.mem_T all).2 ⟨k, c, ?_⟩⟩, ?_⟩
  · refine (S.le_tensor₂ R.apart (r := C.vec) (fun z => ?_) (fun x => (((U.on_sec x).mono d.subset_compl_right).mul C.on_b).mono sub)
      (fun _ => (Cuts.on_cut ..).mono ((U.label_subset.trans d.subset_compl_right).trans sub)) ((Submodule.mem_iInf _).1 k 1).2
      ((IsMetric.size c).1.mul l) n.1 C.le_b b).trans fun i g z => le_of_eq ?_
    · change A.source.sec z * (C.b * T.code s) = U.sec _ * C.b * _
      rw [A.sec_split S.swap, mul_assoc, mul_assoc]
      exact congrArg _ ((comm (T.on_sec _) _).trans (congrArg _ (DFunLike.congr_fun (T.code_smul_sec m) _)))
    · simp only [A.metric_split S]; exact (mul_left_comm ..).trans (congrArg _ (mul_mul_mul_comm ..))
  · refine (map_smul ..).trans (?_ : A.source.proj * (C.b * T.code s) = _)
    rw [A.proj_split S.swap, mul_assoc]
    refine (congrArg _ ((comm T.on_proj _).trans (congrArg _ (T.proj_mul_code m)))).trans ((mul_assoc ..).symm.trans (congrArg (· * _) ?_))
    exact (map_smul U.code (MulOpposite.op C.b) U.sec).symm.trans C.code_vec

namespace Edge

variable {J : Type} [Fintype J]

omit [DecidableEq V] in
def ends (e : Edge V) : Bool ↪ V := ⟨(cond · e.a e.b), by rintro (_ | _) (_ | _) <;> simp [e.ne, e.ne.symm]⟩

def sub (e : Edge V) (t : ℝ) : K.Sub Unit :=
  (A.comap e.ends).source.sub ((A.comap e.ends).framings.ideal fun i g z => graphGap true false e.U g z ^ expo t i)

theorem isNef_weight (T : DisjointFramings K V) (e : J → Edge V) {t : J → ℝ} (p : 0 ≤ t) (w : ∀ a, graphCostWidth * ∑ j, t j ≤ (T a).w) :
    IsNef fun i g z => T.metric i g z * weight e t i g z := by
  have := Needs.prod (σ := σ) (F := .univ) fun j _ => needs_graphGap (e j).a (e j).b (e j).measurable (e j).bounded (e j).sparse (p j)
  simpa [weight, DisjointFramings.metric] using (this.mono (w := fun a => (T a).w) fun a => (w a).trans' <| by
    rw [Finset.sum_apply, Finset.mul_sum]; gcongr with j
    have := (e j).ne; have := mul_nonneg graphCostWidth.cast_nonneg (p j); simp only [Pi.add_apply, Pi.single_apply]; grind).isNef

theorem iInf_sub_le {e : J → Edge V} {t : J → ℝ} (d : Pairwise fun j k => ∀ b, (e j).ends b ∉ range (e k).ends) (p : 0 ≤ t)
    (w : ∀ a, graphCostWidth * ∑ j, t j ≤ A.w a) : A.source.space ⊓ ⨅ j, (e j).sub A (t j) ≤ A.source.sub (A.framings.ideal (weight e t)) := by
  rw [← Finset.inf_univ_eq_iInf]
  change _ ≤ A.source.sub (A.framings.ideal fun i g z => ∏ j, (e j).gap g z ^ expo (t j) i)
  refine Finset.cons_induction_on (motive := fun F : Finset J => A.source.space ⊓ (F.inf fun j => (e j).sub A (t j)) ≤
    A.source.sub (A.framings.ideal fun i g z => ∏ j ∈ F, (e j).gap g z ^ expo (t j) i)) _ ?_ fun k F n h => ?_
  · exact inf_le_left.trans ((Ideals.sec_one (T := A.framings)).ge.trans (Ideals.ideal_mono (by simp)))
  let S := TwoBlocks.of (e k).ends
  have o (j : F) := d (ne_of_mem_of_not_mem j.2 n)
  let f (j : F) : Edge {v // v ∉ range (e k).ends} := { e j with a := ⟨_, o j true⟩, b := ⟨_, o j false⟩, ne := fun h => (e j).ne (congrArg Subtype.val h) }
  have eq (i : σ) (g z) : ∏ j ∈ F, (e j).gap g z ^ expo (t j) i = weight f (t ·) i (g ∘ S.r) (z ∘ S.r) := (Finset.prod_coe_sort ..).symm
  simp only [Finset.prod_cons, Finset.inf_cons, eq, mul_comm _ (weight ..)] at h ⊢
  grw [inf_left_comm, h, A.sub_ideal_comap _ (isWeight_weight ..), inf_le_right (a := A.source.space), inf_comm]
  exact A.inf_le_ideal S ((isWeight_graphGap true false (e k).measurable (e k).bounded).power (.expo _)) (isWeight_weight ..)
    (isNef_weight _ _ (p ·) fun a => (w a).trans' (by rw [Finset.sum_coe_sort F t]; gcongr; exacts [fun j _ _ => p j, F.subset_univ]))

end Edge
end Picard
end SteinbergRankThree
