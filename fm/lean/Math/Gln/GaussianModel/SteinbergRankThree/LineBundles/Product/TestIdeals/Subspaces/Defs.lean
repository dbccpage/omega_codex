import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Forest
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Composition
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter Equiv Function

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B : Type} [Fintype A] [Fintype B] {g p q : Perm Site}

theorem Needs.sum {v w} {r : Sheaf σ A} {s : Sheaf σ B} (h : Needs v r) (k : Needs w s) : Needs (Sum.elim v w) (r.along .inl * s.along .inr) := by
  let a := Map.power Hs Γ G (Sum.inl : A → A ⊕ B)
  let b := Map.power Hs Γ G (Sum.inr : B → A ⊕ B)
  refine ⟨Sum.forall.2 ⟨h.nonneg, k.nonneg⟩,
    (h.keeps.comap a.isFn a.leaf_smul a.base_smul).mul_right (k.keeps.comap b.isFn b.leaf_smul b.base_smul), ?_⟩
  convert (h.isNef.comp a.continuous a.measurable a.isFn).mul (k.isNef.comp b.continuous b.measurable b.isFn) using 4
  rw [piWeight, Fintype.prod_sum_type]; exact mul_mul_mul_comm ..

namespace Framing

variable (F : Framing K)

theorem allSites_le : F.label.allSites ⊆ F.source.sites := Set.union_subset F.source.label_subset F.source.chart_subset

theorem sites_nonempty : F.source.sites.Nonempty := by_contra fun n => by
  classical
  let a (i) : Matrix (F.label.Idx i) (F.label.Idx i) Cl := if Subsingleton (F.label.Idx i) then 0 else 1
  have e : ∀ᶠ i in σ.𝒰, 1 = a i := (σ.tendsto_N.eventually_gt_atTop 1).mono fun i l => .symm <| ite_eq_right fun (_ : Subsingleton (F.label.Idx i)) => by
    obtain ⟨u, h⟩ := F.label.exists_deg i (d := 0) (by simpa using σ.N_pos i)
    obtain ⟨v, k⟩ := F.label.exists_deg i (d := .single 0 1) (by simpa)
    simp [Subsingleton.elim u v, k] at h
  have z : F.label.chart.kernel a = F.label.chart.kernel fun _ => 0 := funext₃ fun i x y => by
    unfold Chart.kernel; split_ifs with h
    on_goal 2 => rfl
    obtain ⟨_, -, c, -⟩ := id h
    have : Subsingleton (F.label.Idx i) := ⟨fun _ _ => (F.label.chart.inj (c := c) (d := c) fun s m => (n ⟨s, F.source.chart_subset m⟩).elim).1⟩
    simp [a, this]
  have o : Ordinary a := .congr (by fun_prop) e
  have : ordOp K F.label.chart a = ordOp K F.label.chart fun _ => 0 := Bop.ext (by rw [val_ordOp, val_ordOp, ordMap, ordMap, ite_eq_left o, ite_eq_left (by fun_prop), z])
  simp [← ordOp_congr _ e, F.label.chart_one] at this

structure IsCopy (g : Perm Site) (F F' : Framing K) : Prop where
  label : Bundles.IsCopy .id g F.label F'.label
  w : F'.w = F.w
  sites : F'.source.sites = g '' F.source.sites
  sec (z) : F'.source.sec z = g • F.source.sec z
  space : F'.source.space = perm g F.source.space

theorem isCopy (g) : IsCopy g F (F.copy g) := ⟨.copy .., rfl, rfl, fun _ => rfl, F.source.space_copy g⟩

theorem isCopy_copy (e : ∀ s ∈ F.source.sites, g (p s) = q s) : IsCopy g (F.copy p) (F.copy q) where
  label := .copies _ fun s m => e s (F.allSites_le m)
  w := rfl
  sites := ((Set.image_image ..).trans (Set.image_congr e)).symm
  sec z := ((F.source.on_sec z).congr (g := g * p) e).symm.trans (mul_smul ..)
  space := by rw [(F.isCopy p).space, (F.isCopy q).space, ← perm_mul]; exact (On.congr F.source.on_space e).symm

end Framing

@[reducible] def DisjointFramings.sum [DecidableEq A] [DecidableEq B] (T : DisjointFramings K A) (U : DisjointFramings K B) (d : Disjoint T.source.sites U.source.sites) :
    DisjointFramings K (A ⊕ B) :=
  have h (a b) : Disjoint (T a).source.sites (U b).source.sites := Set.disjoint_iUnion_right.1 (Set.disjoint_iUnion_left.1 d a) b
  ⟨Sum.elim T U, fun
    | .inl _, .inl _, n => T.disjoint (ne_of_apply_ne Sum.inl n)
    | .inl _, .inr _, _ => h ..
    | .inr _, .inl _, _ => (h ..).symm
    | .inr _, .inr _, n => U.disjoint (ne_of_apply_ne Sum.inr n)⟩

end SteinbergRankThree.Lam

namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter Equiv Function
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B κ μ : Type} [Fintype A] [Fintype B]

namespace ThickGraphForest

variable (D : ThickGraphForest σ A κ) (E : ThickGraphForest σ B μ)

theorem tropical_along (e : A → B) : D.top.along e ∈ Submonoid.closure {θ | ∃ (μ : Line (B → Hs) (B → Γ) (B → G)) (t : ℝ), μ.weight t = θ} :=
  (Submonoid.closure_le (S := .comap (Map.power Hs Γ G e).weight (.closure _))).2
    (by rintro _ ⟨μ, t, rfl⟩; exact Submonoid.subset_closure ⟨(Map.power Hs Γ G e).line μ, t, rfl⟩) D.tropical

@[simps] def sum : ThickGraphForest σ (A ⊕ B) (κ ⊕ μ) where
  parent := Sum.map D.parent E.parent
  child := Sum.map D.child E.child
  ψ := Sum.elim D.ψ E.ψ
  top := D.top.along .inl * E.top.along .inr
  isEdge := Sum.forall.2 ⟨D.isEdge, E.isEdge⟩
  parts := by
    rintro (a | a) (b | b) <;> simp
    exacts [fun n => D.parts n, fun n => E.parts n]
  acyclic := let ⟨d, h⟩ := D.acyclic; let ⟨e, k⟩ := E.acyclic; ⟨Sum.elim d e, Sum.forall.2 ⟨h, k⟩⟩
  tropical := mul_mem (D.tropical_along _) (E.tropical_along _)
  close := let ⟨c, h⟩ := D.close; let ⟨d, k⟩ := E.close
    ⟨c + d, mul_one (1 : Sheaf σ (A ⊕ B)) ▸ Close.mul (Eventually.mono h fun _ h _ _ => h ..) (Eventually.mono k fun _ h _ _ => h ..)⟩

theorem mono_sum (F G) : (D.sum E).mono (.disjSum F G) = (D.mono F).along .inl * (E.mono G).along .inr := by
  funext i g z
  simp only [mono, Sheaf.along, Pi.mul_apply, Finset.prod_apply, Finset.prod_disjSum]; exact mul_mul_mul_comm ..

variable {D E} in
theorem Wide.sum {v w} (h : D.Wide v) (k : E.Wide w) : (D.sum E).Wide (Sum.elim v w) := fun F => by
  obtain ⟨v, a, h⟩ := h F.toLeft
  obtain ⟨w, b, k⟩ := k F.toRight
  rw [← F.toLeft_disjSum_toRight, mono_sum]; exact ⟨Sum.elim v w, Sum.forall.2 ⟨a, b⟩, h.sum k⟩

variable (σ A) in
def bare : ThickGraphForest σ A Empty :=
  ⟨nofun, nofun, nofun, 1, nofun, nofun, ⟨0, nofun⟩, one_mem _, 0, by simp [Close]⟩

@[simp] theorem mono_bare (F) : (bare σ A).mono F = 1 := by simp [mono, bare, F.eq_empty_of_isEmpty]

end ThickGraphForest

open scoped Classical

variable {T₀ : Framing K} {I J : Finset (Curve T₀.source.sites)}

theorem Curve.sites_copy (c : Curve T₀.source.sites) : (T₀.copy c.perm).source.sites = .range c.emb :=
  (Set.image_eq_range ..).trans (congrArg _ (funext (c.perm_apply T₀.source.countable)))

theorem Curve.isCopy (g : Perm Site) (c : Curve T₀.source.sites) : Framing.IsCopy g (T₀.copy c.perm) (T₀.copy (g • c).perm) :=
  T₀.isCopy_copy fun s m => (congrArg g (c.perm_apply T₀.source.countable ⟨s, m⟩)).trans ((g • c).perm_apply T₀.source.countable ⟨s, m⟩).symm

namespace Grove

@[reducible] def bare (h : Curve.Apart I) : Grove T₀ I where
  A := I
  κ := Empty
  woods := .bare σ I
  T := ⟨fun c => T₀.copy c.1.perm, fun c d n => by
    simpa only [Curve.sites_copy, Set.disjoint_range_iff] using fun a b e => n (Subtype.ext (h _ c.2 _ d.2 a b e))⟩
  wide _ := ⟨0, fun _ => T₀.pos, by simpa using Needs.one⟩
  active := .refl _
  eq_copy _ := rfl
  full a n := (n ⟨a, rfl⟩).elim

variable (D : Grove T₀ I) (E : Grove T₀ J)

abbrev sites : Set Site := D.T.source.sites

theorem sites_subset (a) : (D.T a).source.sites ⊆ D.sites := Set.subset_iUnion (fun a => (D.T a).source.sites) a

theorem emb_mem (c : I) (b) : c.1.emb b ∈ (D.T (D.active c)).source.sites := by rw [D.eq_copy, Curve.sites_copy]; exact ⟨b, rfl⟩

theorem curves_subset : Curve.sites I ⊆ D.sites := fun _ ⟨c, m, b, e⟩ => e ▸ D.sites_subset _ (D.emb_mem ⟨c, m⟩ b)

include D in
theorem apart : Curve.Apart I := fun c m d n a b e => by_contra fun k =>
  (D.T.disjoint (D.active.injective.ne (ne_of_apply_ne Subtype.val k))).ne_of_mem (D.emb_mem ⟨c, m⟩ a) (D.emb_mem ⟨d, n⟩ b) e

section

variable (g : Perm Site) (h : g • I = J)

@[simps! apply_coe] def copyEquiv : I ≃ J := (MulAction.toPerm g).subtypeEquiv fun _ => by simp [← h]

def copyFrame : D.A → Framing K := extend D.active (fun c => T₀.copy (g • c.1).perm) fun a => (D.T a).copy g

theorem isCopy (a) : Framing.IsCopy g (D.T a) (D.copyFrame g a) := by
  by_cases m : ∃ c, D.active c = a
  · obtain ⟨c, rfl⟩ := m
    rw [copyFrame, D.active.injective.extend_apply, D.eq_copy]; exact c.1.isCopy g
  · rw [copyFrame, extend_apply' _ _ _ m]; exact (D.T a).isCopy g

@[reducible] def copy : Grove T₀ J where
  A := D.A
  κ := D.κ
  decA := D.decA
  decκ := D.decκ
  woods := D.woods
  T := ⟨D.copyFrame g, fun _ _ n => by
    simpa only [(D.isCopy g _).sites] using Set.disjoint_image_of_injective g.injective (D.T.disjoint n)⟩
  wide := by simpa only [(D.isCopy g _).w] using D.wide
  active := (copyEquiv g h).symm.toEmbedding.trans D.active
  eq_copy := (copyEquiv g h).surjective.forall.2 fun c => by simp [copyFrame, D.active.injective.extend_apply]
  full a n := (D.isCopy g a).space.trans <| by rw [D.full a fun ⟨c, e⟩ => n ⟨copyEquiv g h c, by simpa⟩]; simp

theorem active_copy (c) : (D.copy g h).active (copyEquiv g h c) = D.active c := by simp

theorem sites_copy : (D.copy g h).sites = g '' D.sites := (Set.iUnion_congr fun a => (D.isCopy g a).sites).trans Set.image_iUnion.symm

end

variable (d : Disjoint D.sites E.sites)

def unionEquiv : I ⊕ J ≃ ↥(I ∪ J) := Equiv.Finset.union I J <| Finset.disjoint_left.2 fun c m n =>
  let ⟨s, k⟩ := T₀.sites_nonempty
  d.ne_of_mem (D.curves_subset ⟨c, m, ⟨s, k⟩, rfl⟩) (E.curves_subset ⟨c, n, ⟨s, k⟩, rfl⟩) rfl

@[simp] theorem unionEquiv_inl (c) : (D.unionEquiv E d (.inl c)).1 = c := rfl
@[simp] theorem unionEquiv_inr (c) : (D.unionEquiv E d (.inr c)).1 = c := rfl

@[reducible] def union : Grove T₀ (I ∪ J) where
  A := D.A ⊕ E.A
  κ := D.κ ⊕ E.κ
  woods := D.woods.sum E.woods
  T := D.T.sum E.T d
  wide := by convert D.wide.sum E.wide with (_ | _) <;> rfl
  active := (D.unionEquiv E d).symm.toEmbedding.trans (D.active.sumMap E.active)
  eq_copy := (D.unionEquiv E d).surjective.forall.2 (by rintro (c | c) <;> simp [eq_copy])
  full
    | .inl a, n => D.full a fun ⟨c, e⟩ => n ⟨D.unionEquiv E d (.inl c), by simpa⟩
    | .inr a, n => E.full a fun ⟨c, e⟩ => n ⟨D.unionEquiv E d (.inr c), by simpa⟩

theorem active_union (c) : (D.union E d).active (D.unionEquiv E d c) = c.map D.active E.active := by simp

end Grove
end SteinbergRankThree.Bundles
