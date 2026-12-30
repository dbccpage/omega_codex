import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Packing.Products
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Examples

namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Function Filter
variable {L : Lin} [World L] {ι α β : Type} [Finite ι] [Finite α] [Finite β] {S : Set Site} {R K : ℕ} {ε : ℝ} {A B A' B' : Fin R → Set Site}

theorem exists_rooms (V : Type) [Finite V] (c : S.Countable) :
    ∃ U : V → Set Site, (∀ v, ¬(U v).Countable) ∧ (∀ v, U v ⊆ Sᶜ) ∧ Pairwise fun v w => Disjoint (U v) (U w) := by
  obtain ⟨e⟩ : Cardinal.mk (V × Site) ≤ .mk Site := by
    rw [← Cardinal.mul_def]; exact Cardinal.mul_le_of_le (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) le_rfl
  refine ⟨fun v => Set.range (fun s => e (v, s)) \ S, fun v h => ?_, fun _ _ h => h.2, fun v w n => Set.disjoint_left.2 ?_⟩
  · exact Set.not_countable_univ (α := Site) (by simpa using (h.of_sdiff c).preimage (f := fun s => e (v, s)) fun _ => by simp)
  · rintro _ ⟨⟨s, rfl⟩, -⟩ ⟨⟨t, h⟩, -⟩; simp_all

theorem Simple.eventually {Z : Fin R → Fin R → L.Sub ι} (h : Simple K ε A B Z) : ∀ᶠ S in Site.large, Simple K ε (A · ∩ S) (B · ∩ S) Z := by
  obtain ⟨κ, _, f, X, Y, a, b, k, x, y, h⟩ := h
  filter_upwards [eventually_all.2 fun i => eventually_on (X i), eventually_all.2 fun i => eventually_on (Y i)] with S x' y'
  exact ⟨κ, ‹_›, f, X, Y, a, b, k, fun i => On.inter (x i) (x' i), fun i => On.inter (y i) (y' i), h⟩

theorem Simple.pack {Z : Fin R → Fin R → L.Sub (α × β)} (h : Simple K ε (A · ∩ S) (B · ∩ S) Z) (l : ∀ i, SubspacePacking L α (A' i))
    (r : ∀ j, SubspacePacking L β (B' j)) (d : ∀ i j, Disjoint (A' i) (B' j)) (new : ∀ i j, A' i ∪ B' j ⊆ Sᶜ) :
    Simple (K + (1 + Nat.card β)) ε (fun i => A i ∩ S ∪ A' i) (fun j => B j ∩ S ∪ B' j) fun i j => ((l i).prod (r j) (d i j)).pack (Z i j) := by
  obtain ⟨κ, _, f, X, Y, a, b, k, x, y, h⟩ := h
  let X' (i) : L.Sub (κ ⊕ Unit ⊕ β) := (X i).comap .fst ⊓
    (((l i).map.left β).comp (.ofMat (.pull fun p => .inr (.inr p.2) : Mat (κ ⊕ Unit ⊕ β) (Unit × β))) - Lin.Map.ofMat (f.comp .fst)).ker
  let Y' (j) := (Y j).prod (r j).map.graph
  refine ⟨_, inferInstance, Mat.fst.comp .snd, X', Y', a - b + b / Nat.card (α × β), b / Nat.card (α × β), by simpa [Nat.card_sum],
    fun i => (On _).inf ((On _).comap (On.inl (x i))) (On.inr ((((l i).on_map.left.comp (.ofMat _)).sub (.ofMat _)).preimage (On _).bot)),
    fun j => (On _).prod (On.inl (y j)) (On.inr (r j).on_map), fun i j => ?_⟩
  obtain ⟨near, ra, rb⟩ := h i j
  let P := (l i).prod (r j) (d i j)
  have mem (w y z) : Sum.elim w (Sum.elim y z) ∈ X' i ⊓ Y' j ↔ (r j).map y = z ∧ w ∈ X i ⊓ Y j ∧ f.app w = P.map y := by
    have : P.map y = fun p => (l i).map (fun _ => (r j).map y p.2) p.1 := by simp only [SubspacePacking.map_apply]; rfl
    simp [X', Y', Lin.Map.mem_graph, sub_eq_zero, this]; aesop
  generalize X' i ⊓ Y' j = W at mem
  have e : W.map (Mat.fst.comp .snd) = P.pack ((X i ⊓ Y j).map f) := by ext; simp [exists_sum_elim, mem, SubspacePacking.pack]
  have e' : W ⊓ ker (Mat.fst.comp .snd) = (X i ⊓ Y j ⊓ ker f).prod (.prod ⊥ ⊥) := by
    ext v
    obtain ⟨w, y, z, rfl⟩ : ∃ w y z, Sum.elim w (Sum.elim y z) = v := ⟨v ∘ .inl, (v ∘ .inr) ∘ .inl, (v ∘ .inr) ∘ .inr, by simp⟩
    simp only [Lin.Sub.mem_inf, mem, Lin.Sub.mem_prod]; simp; aesop
  have rp : rk (P.pack ((X i ⊓ Y j).map f)) = b / Nat.card (α × β) := by
    rw [eq_div_iff (one_pos.trans_le P.one_le).ne', mul_comm, ← rb]
    exact P.rk_pack (On.mono ((On S).map ((On S).inf (On.mono (x i) (by simp)) (On.mono (y j) (by simp)))) (Set.subset_compl_comm.1 (new i j)))
  have := rk_exact (Mat.fst.comp .snd) W
  rw [e, e', rk_prod, rk_prod, rk_bot, rk_bot] at this
  exact e ▸ ⟨(P.map.dist_preimage_le _ _).trans near, by linarith [rk_exact f (X i ⊓ Y j)], rp⟩

theorem sum_rk_cells {V : Type} [Fintype V] [DecidableEq V] {B : V → L.Sub Unit} (h : Pairwise fun a b => Indep (B a) (B b)) :
    ∑ r : Finset V, (rk (r.inf B) - rk (rᶜ.sup fun a => (insert a r).inf B)) = 1 := by
  refine .trans (sum_congr rfl fun r _ => ?_) ((Fintype.prod_add (fun a => rk (B a)) fun a => 1 - rk (B a)).symm.trans (by simp))
  have i (a) (m : a ∈ rᶜ) : Indep (B a) (r.inf B) := (Indep.finsetInf fun b k => h (ne_of_mem_of_not_mem k (mem_compl.1 m))).symm
  simp only [inf_insert]
  rw [← isProduct_inf.finsetSup i, (Indep.finsetSup i).rk_inf, rk_finsetInf_indep (h.set_pairwise _), rk_finsetSup_indep (h.set_pairwise _)]; ring

end GaussianFoundations.Points.Construction.Recording
