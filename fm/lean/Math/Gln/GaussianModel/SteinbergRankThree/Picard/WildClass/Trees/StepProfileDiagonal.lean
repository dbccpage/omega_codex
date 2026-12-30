import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Subspaces.Lemmas

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles MeasureTheory Function Filter Topology Cuts

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {F F' : Framing K}
  {ψ φ : Gt → ℝ}

section

variable (d : Disjoint F.source.sites F'.source.sites)

theorem edge_eq (ψ) : edge F F' ψ = (two d).source.sub ((two d).label.graphKer 0 1 ψ) := by rw [edge, dite_eq_left d]

theorem space_two : (two d).source.space = F.source.space ⊓ F'.source.space :=
  (two d).space_eq.trans (eq_of_forall_le_iff fun _ => le_iInf_iff.trans (Fin.forall_fin_two.trans le_inf_iff.symm))

include d in
theorem tendsto_edge (ψ : Profile 𝔾) : Tendsto (fun ε => edge F F' (inside ε ψ)) (𝓝[>] 0) (𝓝 (F.frame.D F'.frame ψ)) := by
  rw [← inf_eq_right.2 ((le_inf (F.frame.D_le_left F'.frame ψ) (F.frame.D_le_right ..)).trans (space_two d).ge)]
  simp only [edge_eq d]
  refine (two d).tendsto_sub_graphKer zero_ne_one ψ (eventually_nhdsWithin_of_forall fun ε p => ⟨ε, p, inside_le_lower p ψ⟩) fun δ q => ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos q)] with ε ⟨p, l⟩ u
  exact (Divisor.lower_le_lower le_rfl (by linarith) u).trans (lower_le_inside p ψ u)

end

theorem edge_of_copy {g} {U U' : Framing K} (a : F.IsCopy g U) (b : F'.IsCopy g U') (ψ) : edge U U' ψ = perm g (edge F F' ψ) := by
  have e : Disjoint U.source.sites U'.source.sites ↔ Disjoint F.source.sites F'.source.sites := by
    rw [a.sites, b.sites, Set.disjoint_image_iff g.injective]
  by_cases d : Disjoint F.source.sites F'.source.sites; swap
  · simp [edge, e, d]
  have h : ∀ k, (two d k).IsCopy g (two (e.2 d) k) := Fin.forall_fin_two.2 ⟨a, b⟩
  have c : IsCopy _ g (two d).label (two (e.2 d)).label := .power (.refl _) (two d).apart (two (e.2 d)).apart fun k => (h k).label
  rw [edge_eq d, edge_eq (e.2 d), ← (two d).source.sub_of_copy (two (e.2 d)).source c]
  · refine congrArg _ (c.equiv.sub_eq.2 fun x => ?_).symm
    simp only [mem_graphKer]
    refine forall₅_congr fun δ t Z m _ => ?_
    have k : c.equiv.conj ((two d).label.graphJets 0 1 Z δ t) = (two (e.2 d)).label.graphJets 0 1 Z δ t :=
      (map_mul ..).trans (congrArg₂ _ (c.conj_only m) (c.conj_app (isOper_graph ..) (isOper_graph ..) fun _ _ => rfl))
    rw [← k, c.equiv.conj_apply, EmbeddingLike.map_eq_zero_iff]
  · ext1 z; rw [c.equiv_apply, DisjointFramings.sec_eq_prod, DisjointFramings.sec_eq_prod, Bop.perm_prod]; exact Bop.prod_congr fun k _ => (h k).sec _
  · simp [space_two, a.space, b.space]

variable (F F')

theorem edge_le (ψ) : edge F F' ψ ≤ F.source.space ⊓ F'.source.space := by
  rw [edge]; split
  exacts [(Label.Source.sub_le ..).trans (space_two _).le, bot_le]

theorem edge_anti (l : ψ ≤ φ) : edge F F' φ ≤ edge F F' ψ := by
  rw [edge, edge]; split
  exacts [Label.Source.sub_mono _ (graphKer_anti l), le_rfl]

theorem edge_sup (a : Measurable ψ) (_ : Measurable φ) : edge F F' (ψ ⊔ φ) = edge F F' ψ ⊓ edge F F' φ := by
  refine le_antisymm (le_inf (edge_anti _ _ le_sup_left) (edge_anti _ _ le_sup_right)) ?_
  simp only [edge]; split; swap
  · simp
  rw [← Label.Source.sub_inf]
  refine Label.Source.sub_mono _ fun s h => mem_graphKer.2 fun δ t Z m l => ?_
  have n := measurableSet_le (measurable_const (a := t)) (a.comp (Lam.measurable_shift (0 : Fin 2) 1 δ))
  have x := mem_graphKer.1 h.1 δ t _ (m.inter n) fun _ k => k.2
  have y := mem_graphKer.1 h.2 δ t _ (m.diff n) fun g k => (le_sup_iff.1 (l g k.1)).resolve_left k.2
  rw [graphJets, ← Set.inter_union_sdiff Z, only_union (m.inter n) (m.diff n) Set.disjoint_sdiff_inter.symm, add_mul]
  exact congr($x + $y).trans (add_zero _)

theorem on_edge (ψ) : On (F.source.sites ∪ F'.source.sites) (edge F F' ψ) := (on_iff (F.source.countable.union F'.source.countable)).2 fun _ e =>
  (edge_of_copy (F.isCopy_self fun s m => e s (.inl m)) (F'.isCopy_self fun s m => e s (.inr m)) ψ).symm

theorem edge_copy (g ψ) : edge (F.copy g) (F'.copy g) ψ = perm g (edge F F' ψ) := edge_of_copy (F.isCopy g) (F'.isCopy g) ψ

theorem perm_edge {g a b a' b' : Equiv.Perm Site} (h : ∀ s ∈ F.source.sites, g (a s) = a' s) (k : ∀ s ∈ F'.source.sites, g (b s) = b' s) (ψ) :
    perm g (edge (F.copy a) (F'.copy b) ψ) = edge (F.copy a') (F'.copy b') ψ := (edge_of_copy (F.isCopy_copy h) (F'.isCopy_copy k) ψ).symm

@[simp] theorem edge_copy_one : edge (F.copy 1) F' = edge F F' :=
  funext fun ψ => by simpa using edge_of_copy (F.isCopy 1) (F'.isCopy_self fun _ _ => rfl) ψ

variable (T : DisjointFramings K ι)

theorem sub_ideal_one : T.source.sub (T.ideal 1) = T.source.space := by rw [← (ThickGraphForest.bare σ ι).test_top, ThickGraphForest.test_single, Finset.prod_empty]

theorem sub_ideal_along {A : Type} [Fintype A] [DecidableEq A] (U : DisjointFramings K A) {e : A → ι} (i : Injective e) (h : ∀ a, U a = T (e a))
    {r : Bundles.Sheaf σ A} (w : r.Wide fun a => (U a).w) : T.source.sub (T.ideal (r.along e)) = T.source.space ⊓ U.source.sub (U.ideal r) := by
  obtain ⟨B, _, _, u, rfl⟩ : ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (u : A ⊕ B ≃ ι), u ∘ .inl = e :=
    ⟨_, inferInstance, inferInstance, (Equiv.sumCongr (.ofInjective e i) (.refl {c // c ∉ Set.range e})).trans (.sumCompl (· ∈ Set.range e)), rfl⟩
  let V : DisjointFramings K B := ⟨fun b => T (u (.inr b)), fun _ _ k => T.disjoint (by simpa)⟩
  have k {r} (w) := U.sub_ideal_mul V T u h (fun _ => rfl) (r := r) w ⟨0, fun c => (V c).pos, .one⟩
  have o {A} (e : A → ι) : Bundles.Sheaf.along (σ := σ) 1 e = 1 := rfl
  have q := k ⟨0, fun c => (U c).pos, .one⟩
  replace k := k w
  simp only [o, mul_one, sub_ideal_one] at k q
  rw [k, q, inf_right_comm, inf_eq_right.2 (U.source.sub_le _)]

variable {a b : ι} {t : ℝ} (n : a ≠ b) (h : IsEdge ψ) (l : ∀ u, ψ u ≤ t) (x : graphCostWidth * t < (T a).w) (y : graphCostWidth * t < (T b).w)
include n h l x y

theorem sub_ideal : T.source.sub (T.ideal (graphWeight a b ψ)) = T.source.space ⊓ edge (T a) (T b) ψ := by
  rw [edge_eq (T.disjoint n), ← (two (T.disjoint n)).sub_ideal_graphWeight zero_ne_one h fun u => by grw [l]; exact le_inf x.le y.le,
    ← sub_ideal_along T (two (T.disjoint n)) (e := ![a, b]) (by simp [Injective, Fin.forall_fin_two, n, n.symm]) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      ⟨_, by exact Fin.forall_fin_two.2 ⟨by simpa, by simpa⟩, h.needs l 0 1⟩]
  exact congrArg _ (congrArg _ rfl)

theorem sub_graphKer : T.source.sub (T.label.graphKer a b ψ) = T.source.space ⊓ edge (T a) (T b) ψ :=
  (T.sub_ideal_graphWeight n h fun u => by grw [l]; exact le_inf x.le y.le).symm.trans (sub_ideal T n h l x y)

end SteinbergRankThree.Picard.Wild
