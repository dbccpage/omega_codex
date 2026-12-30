import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Subspaces.ExternalProducts
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.TorsionFreeQuotient

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Equiv Function Filter
open scoped Pointwise FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace ThickGraphForest

variable {A κ : Type} [Fintype A] [DecidableEq A] (D : ThickGraphForest σ A κ) (T : DisjointFramings K A) (𝔉 𝔊 : Finset (Finset κ))

theorem test_eq : D.test T 𝔉 = 𝔉.sup fun F => T.source.sub (T.ideal (D.mono F)) := by
  induction 𝔉 using Finset.cons_induction with
  | empty => exact T.source.sub_bot
  | cons F 𝔉 _ e => rw [Finset.sup_cons, ← e, test, sections, Finset.sup_cons]; exact T.source.sub_sup inf_le_left _

@[simp] theorem test_empty : D.test T ∅ = ⊥ := D.test_eq T ∅
theorem test_union [DecidableEq κ] : D.test T (𝔉 ∪ 𝔊) = D.test T 𝔉 ⊔ D.test T 𝔊 := by simp only [test_eq, Finset.sup_union]
theorem test_le : D.test T 𝔉 ≤ T.source.space := T.source.sub_le _
theorem on_test : On T.source.sites (D.test T 𝔉) := D.test_eq T 𝔉 ▸ (On _).finsetSup fun _ _ => T.on_sub_ideal _

theorem test_single (F) : D.test T {F} = T.source.sub (T.ideal (∏ e ∈ F, D.edge e)) := by
  obtain ⟨C, c⟩ := D.close
  have l {r s : Sheaf σ A} (h : Close C r s) (e) : T.ideal (r * e) ≤ T.ideal (s * e) := by
    rw [DisjointFramings.ideal, ← Label.span_lat, Submodule.span_le]
    have k := (Akin.refl T.metric 1 one_pos).mul (h.mul (Akin.refl e 1 one_pos))
    generalize 1 + (C + 1) = t at k
    refine fun x m => Label.mem_T_iff_dilate.2 ⟨-t, ?_⟩
    have := (Label.dilate_mem_lat (t := -t)).2 (Label.lat_close k m)
    rwa [← mul_assoc, ← bulk_add, neg_add_cancel, bulk_zero, one_mul] at this
  rw [test_eq, Finset.sup_singleton, mono, (l c _).antisymm (l c.symm _), one_mul]

@[simp] theorem test_top : D.test T {∅} = T.source.space := by
  rw [test_single, ← T.source.sub_sections]; congr 1
  simp only [DisjointFramings.ideal, Finset.prod_empty, Pi.one_apply, mul_one]
  exact Label.T_eq_sections (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _)

theorem test_edge (e) (l : ∀ u, graphCostWidth * D.ψ e u ≤ (T (D.parent e)).w ⊓ (T (D.child e)).w) :
    D.test T {{e}} = T.source.sub (T.label.graphKer (D.parent e) (D.child e) (D.ψ e)) := by
  obtain ⟨d, h⟩ := D.acyclic
  rw [test_single, Finset.prod_singleton, ← T.sub_ideal_graphWeight (ne_of_apply_ne d (h e).ne) (D.isEdge e).isEdge l]
  exact congrArg _ ((D.isEdge e).T_eq _ _ T.label _ T.metric)

variable {D T} in
theorem Wide.test_sups [DecidableEq κ] (h : D.Wide fun a => (T a).w) : D.test T (𝔉 ⊻ 𝔊) = D.test T 𝔉 ⊓ D.test T 𝔊 := by
  rw [test, ← h.sections_inf]; exact T.source.sub_inf ..

end ThickGraphForest

open scoped Classical

variable {T₀ : Framing K} {I J : Finset (Curve T₀.source.sites)} {S : Set Site}

def Curve.space (c : Curve T₀.source.sites) : K.Sub Unit := (T₀.copy c.perm).source.space

theorem Curve.space_smul (g : Perm Site) (c : Curve T₀.source.sites) : (g • c).space = GaussianFoundations.perm g c.space := (c.isCopy g).space

theorem Curve.space_self (s) : Curve.space (T₀ := T₀) ⟨.subtype _, s⟩ = T₀.source.space :=
  (T₀.isCopy _).space.trans (On.fixed T₀.source.on_space fun x m => Curve.perm_apply T₀.source.countable _ ⟨x, m⟩)

namespace Grove

variable (D : Grove T₀ I) (E : Grove T₀ J)

theorem space_eq : D.T.source.space = I.inf Curve.space := by
  have e (c : I) : (D.T (D.active c)).source.space = c.1.space := congrArg (·.source.space) (D.eq_copy c)
  refine le_antisymm (Finset.le_inf fun c m => (D.T.space_le _).trans_eq (e ⟨c, m⟩)) (D.T.space_eq ▸ le_iInf fun a => ?_)
  obtain ⟨c, rfl⟩ | n := em (a ∈ Set.range D.active)
  exacts [(Finset.inf_le c.2).trans (e c).ge, le_top.trans (D.full a n).ge]

theorem test_top : D.test {∅} = I.inf Curve.space := (D.woods.test_top _).trans D.space_eq

theorem test_copy (g : Perm Site) (h : g • I = J) (𝔉) : (D.copy g h).test 𝔉 = perm g (D.test 𝔉) := by
  simp only [ThickGraphForest.test_eq, Hom.map_finsetSup]; exact Finset.sup_congr rfl fun _ _ => DisjointFramings.sub_ideal_copy (D.isCopy g) _

theorem test_union (d : Disjoint D.sites E.sites) (𝔉 𝔊) : (D.union E d).test (.image₂ .disjSum 𝔉 𝔊) = D.test 𝔉 ⊓ E.test 𝔊 := by
  have h {α : Type} {S T} {X : K.Sub Unit} (s : Finset α) {Y} (d : Disjoint S T) (o : On S X) (k : ∀ a, On T (Y a)) : X ⊓ s.sup Y = s.sup (X ⊓ Y ·) :=
    isProduct_inf.flip.finsetSup fun a _ => On.indep o (k a) d
  rw [inf_comm, test, test, test, D.woods.test_eq, h _ d.symm (E.woods.on_test ..) fun _ => D.T.on_sub_ideal _, ThickGraphForest.test_eq, Finset.sup_image₂_left]
  refine Finset.sup_congr rfl fun F _ => ?_
  rw [inf_comm, ThickGraphForest.test_eq, h _ d (D.T.on_sub_ideal _) fun _ => E.T.on_sub_ideal _]
  refine Finset.sup_congr rfl fun G _ => ?_
  exact (congrArg (fun r => (D.T.sum E.T d).source.sub (DisjointFramings.ideal _ r)) (ThickGraphForest.mono_sum ..)).trans
    (D.T.sub_ideal_mul E.T (D.T.sum E.T d) (.refl _) (fun _ => rfl) (fun _ => rfl) (D.wide F) (E.wide G))

theorem exists_off (i : Curve.sites I ⊆ S) {A : Set Site} (c : A.Countable) :
    ∃ D' : Grove T₀ I, D'.sites ∩ A ⊆ D.sites ∩ S ∧ ∀ 𝔉, On S (D.test 𝔉) → ∃ 𝔊, D'.test 𝔊 = D.test 𝔉 := by
  obtain ⟨g, f, d⟩ := exists_copy (S := D.sites ∩ S) (T := D.sites \ S) (D.T.source.countable.mono fun _ m => m.1)
    (D.T.source.countable.mono fun _ m => m.1) c (Set.disjoint_left.2 fun _ m n => n.2 m.2)
  have e : g • I = I := (Finset.image_congr (g := id) fun c m => Curve.ext (x := g • c) (y := c) (DFunLike.ext _ _ fun b =>
    f _ ⟨D.curves_subset ⟨c, m, b, rfl⟩, i ⟨c, m, b, rfl⟩⟩) rfl).trans Finset.image_id
  refine ⟨D.copy g e, ?_, fun 𝔉 o => ⟨𝔉, (D.test_copy ..).trans (On.fixed (On.inter (D.woods.on_test ..) o) f)⟩⟩
  rw [sites_copy]; rintro _ ⟨⟨s, m, rfl⟩, a⟩
  have m : s ∈ D.sites ∩ S := ⟨m, by_contra fun n => d.ne_of_mem a ⟨s, ⟨m, n⟩, rfl⟩ rfl⟩
  rwa [f s m]

theorem exists_apart (i : Curve.sites I ⊆ S) (j : Curve.sites J ⊆ Sᶜ) : ∃ (D' : Grove T₀ I) (E' : Grove T₀ J), Disjoint D'.sites E'.sites ∧
    (∀ 𝔉, On S (D.test 𝔉) → ∃ 𝔊, D'.test 𝔊 = D.test 𝔉) ∧ ∀ 𝔉, On Sᶜ (E.test 𝔉) → ∃ 𝔊, E'.test 𝔊 = E.test 𝔉 :=
  let ⟨D', a, h⟩ := D.exists_off i E.T.source.countable
  let ⟨E', b, k⟩ := E.exists_off j D'.T.source.countable
  ⟨D', E', Set.disjoint_left.2 fun _ m n => (b ⟨n, m⟩).2 (a ⟨m, (b ⟨n, m⟩).1⟩).2, h, k⟩

end Grove
end SteinbergRankThree.Bundles
