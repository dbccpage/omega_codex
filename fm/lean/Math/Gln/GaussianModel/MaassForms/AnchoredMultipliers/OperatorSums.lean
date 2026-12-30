import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Charts
import Gln.GaussianModel.MaassForms.HardSubspace.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset HardSubspace₂
open Laurent.Op (apply_mem mem_turn_graph)

variable {Ω : Lin} [Tensor Ω] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {Q : Partition Ω α} {θ : Laurent.Op Ω} {X : Ω.Sub ι}

theorem mem_turn_class (P : Class Ω) {Θ} (h : P Θ) (x : P X) : P (turn Θ X) := by unfold turn pack packAlong; in_class

theorem turn_of_indep (u : IsUnit θ) (i : Indep X θ.graph) : turn θ.graph X = X :=
  eq_of_le_of_rk_le (fun _ m => by obtain ⟨v, n, rfl⟩ := mem_turn_graph.1 m; exact apply_mem i n) ((Laurent.Op.turnEmb u).rk_eq X).ge

theorem apply_mem_iff (u : IsUnit θ) (i : Indep X θ.graph) {v : ι → Ω.M} : (fun k => θ (v k)) ∈ X ↔ v ∈ X :=
  (Laurent.Op.turn_eq_iff u).1 (turn_of_indep u i) v

theorem Gauge.turn_eq (h : Gauge Ω) (u : IsUnit θ) (c : h.Const θ.graph) (x : h.Dom X) : h (turn θ.graph X) = h X := by
  let R : Ω.Sub (ι ⊕ ι) := inter fun i : ι => θ.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i))
  have r x y : R.Rel x y ↔ (fun i => θ (x i)) = y := by
    rw [Lin.Sub.Rel, Lin.Sub.mem_inter, funext_iff]; simp only [mem_comap]; simp [mem_iff_rel]
  let f : Ω.Map ι ι := ⟨fun x i => θ (x i), R, r⟩
  have e : f.graph = R := rel_ext fun x y => Lin.Map.rel_graph.trans (r x y).symm
  rw [← h.image_eq (f := f) (by rw [Class.HasMap, e]; unfold R; in_class) (Laurent.Op.isUnit_iff_bijective.1 u).1.comp_left x]
  congr 1; ext; rw [mem_turn_graph, Lin.Map.mem_image]; rfl

theorem mixture_mem_mix {f : κ → Laurent.Op Ω} {g : κ → α → Laurent.Op Ω} (hf : ∀ k, IsMixture Q (g k) (f k)) (o : ∀ k a, Q.Off (g k a).graph)
    {Z Z' : α → Ω.Sub κ} (h : ∀ a z, (fun k => g k a (z k)) ∈ Z' a ↔ z ∈ Z a) (z : κ → Ω.M) : (fun k => f k (z k)) ∈ Q.mix Z' ↔ z ∈ Q.mix Z := by
  obtain ⟨y, m, rfl⟩ := Q.exists_sum z
  have e : (fun k => f k ((∑ a, y a) k)) = ∑ a, fun k => g k a (y a k) := by
    ext k; simp only [Finset.sum_apply, map_sum]; exact sum_congr rfl fun a _ => hf k a _ (mem_pow.1 (m a) k)
  rw [e, Q.sum_mem_mix m, Q.sum_mem_mix (y := fun a k => g k a (y a k)) fun a => mem_pow.2 fun k => apply_mem (o k a a).symm (mem_pow.1 (m a) k)]; simp only [h]

theorem exists_mixture (Q : Partition Ω α) {g : α → Laurent.Op Ω} (u : ∀ a, IsUnit (g a)) (o : ∀ a, Q.Off (g a).graph) :
    ∃ f, IsUnit f ∧ IsMixture Q g f ∧ f.graph = Q.mix fun a => (g a).graph := by
  have c : IsChart (Q.mix fun a => (g a).graph) := ⟨by simp [← Q.mix_map _ o], by
    simp [← Q.mix_comap, (Laurent.Op.isPacking_iff.1 (Laurent.Op.isPacking_graph.2 (u _))).2.2.2]⟩
  obtain ⟨f, u, e⟩ := Laurent.Op.exists_unit c.isPacking
  refine ⟨f, u, fun a x m => (Laurent.Op.rel_graph (v := x) (w := fun k => g a (x k))).1 ?_, e⟩
  rw [e]; refine Q.inf_le_mix _ a (mem_inf.2 ⟨Laurent.Op.rel_graph.2 rfl, mem_pow.2 ?_⟩)
  rintro (_ | _); exacts [m, apply_mem (o a a).symm m]

def unitsIn (P : Class Ω) : Submonoid (Laurent.Op Ω) where
  carrier := {f | IsUnit f ∧ P f.graph}
  one_mem' := ⟨isUnit_one, by simp [Laurent.Op.graph_one]⟩
  mul_mem' a b := ⟨a.1.mul b.1, by rw [Laurent.Op.graph_mul]; exact P.relComp a.2 b.2⟩

theorem exists_prod_eq_mul {M : Type} [Monoid M] {R : ℕ} {x : Fin R → M} (c : Pairwise fun i j => Commute (x i) (x j)) (i) :
    ∃ r, (List.ofFn x).prod = r * x i ∧ ∀ N : Submonoid M, (∀ j ≠ i, x j ∈ N) → r ∈ N := by
  refine ⟨(((List.finRange R).erase i).map x).prod, ?_, fun N h => N.list_prod_mem ?_⟩
  · rw [List.ofFn_eq_map, ((((List.perm_cons_erase (List.mem_finRange i)).trans (List.perm_append_singleton ..).symm)).map x).prod_eq']
    · simp
    · exact List.pairwise_map.2 ((List.nodup_finRange R).imp fun n => c n)
  · simpa [(List.nodup_finRange R).mem_erase_iff] using h

end Maass.Anchored
