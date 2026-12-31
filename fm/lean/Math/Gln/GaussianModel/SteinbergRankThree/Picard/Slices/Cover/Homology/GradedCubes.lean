import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.FaceExactness
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.ShiftsAndQuotients

noncomputable section

namespace SteinbergRankThree.Picard.Homology
open GaussianFoundations Finset Picard.Graded Homology.Cube

variable {ι σ S : Type} [Fintype σ] [LinearOrder σ] [CommRing S] {sec : (ι → ℕ) → AddSubgroup S} {W a b e : ι → ℕ}
  (U : Graded sec W) (d : σ → ι → ℕ) (w : σ → S) {I J : Finset σ}

def cube (a : ι → ℕ) : Cube U.L σ where
  top I := U.top (a + ∑ c ∈ I, d c)
  bot I := U.bot (a + ∑ c ∈ I, d c)
  edge I c := U.act (a + ∑ c ∈ I.erase c, d c) (a + ∑ c ∈ I, d c) (w c)

def along (a b : ι → ℕ) (s : S) : U.L.Map (Finset σ × Unit) (Finset σ × Unit) :=
  .tuple fun I => (U.act (a + ∑ c ∈ I, d c) (b + ∑ c ∈ I, d c) s).comp (term I)

@[simp] theorem term_along (s x) : term I (along U d a b s x) = U.act (a + ∑ c ∈ I, d c) (b + ∑ c ∈ I, d c) s (term I x) := rfl

theorem along_last (s x) : along U d a b s (last x) = last (U.act (a + ∑ c, d c) (b + ∑ c, d c) s x) :=
  chain_ext fun I => by by_cases e : I = univ <;> simp [e]

variable {U d w}

theorem window (l : a + ∑ c, d c ≤ W) : a + ∑ c ∈ I, d c ≤ W := le_trans (add_le_add le_rfl (sum_le_sum_of_subset (subset_univ I))) l

theorem degree_edge {c} (m : c ∈ I) : a + ∑ c ∈ I.erase c, d c + d c = a + ∑ c ∈ I, d c := by rw [add_assoc, sum_erase_add _ _ m]

theorem degree_along {t} (q : a + e = b) : a + t + e = b + t := by rw [add_right_comm, q]

theorem defect_cube_le (g : (cube U d w a).Good) (l : a + ∑ c, d c ≤ W) {n} {f : Fin n ↪o σ} (q : ∀ c, d (f c) = e) {ε} (p : 0 ≤ ε)
    (x : U.Exact e (fun c => w (f c)) ε) : (cube U d w a).cx.defect ≤ 2 ^ Fintype.card σ * ε := defect_le_of_faces (f := f) g p fun H o => by
  have k A : a + ∑ c ∈ vertex f H A, d c = a + ∑ c ∈ H, d c + #A • e := by
    rw [vertex, sum_union (by simp [disjoint_right, o]), sum_image f.injective.injOn, add_assoc]; simp only [q, sum_const]
  have : ((cube U d w a).face f H).cx.D = U.koszul (a + ∑ c ∈ H, d c) e fun c => w (f c) := Lin.Map.ext fun y => chain_ext fun A => by
    have e i : (vertex f H A).erase (f i) = vertex f H (A.erase i) := by simp [vertex, erase_union_distrib, image_erase f.injective, o]
    simp only [cx, term_D, univ_inter, face, cube, e, k, koszul_apply]; rfl
  refine le_of_eq_of_le ?_ (x (a + ∑ c ∈ H, d c) (le_of_eq_of_le (by rw [k univ, card_fin]) (window (I := vertex f H univ) l)))
  rw [Cx.defect, Cx.cycles, Cx.bounds, this]
  simp only [cx, face, cube, k]; rfl

variable (h : ∀ c, w c ∈ sec (d c))
include h

theorem good_cube (l : a + ∑ c, d c ≤ W) : (cube U d w a).Good where
  top m := U.act_top (degree_edge m) (window l) (h _)
  bot m := U.act_bot (degree_edge m) (window l) (h _)
  comm {I i j x} p q n m := by
    simp only [cube]; rw [erase_right_comm (a := j)]
    exact act_comm (degree_edge (mem_erase.2 ⟨n.symm, q⟩)) (degree_edge p) (by rw [erase_right_comm, degree_edge (mem_erase.2 ⟨n, p⟩)]) (window l)
      (h _) (h _) m

theorem isHom_along (q : a + e = b) (l : b + ∑ c, d c ≤ W) {s} (k : s ∈ sec e) : (cube U d w a).cx.IsHom (cube U d w b).cx (along U d a b s) where
  top m := mem_top.2 fun I => U.act_top (degree_along q) (window l) k (mem_top.1 m I)
  bot m := mem_bot.2 fun I => U.act_bot (degree_along q) (window l) k (mem_bot.1 m I)
  comm m := chain_ext fun I => by
    simp only [term_along, cx, term_D, univ_inter, map_sum, map_zsmul]
    exact sum_congr rfl fun c i => congrArg _ (act_comm (degree_edge i) (degree_along q) (degree_along q) (window l) k (h c) (mem_top.1 m _))

theorem along_below (q : a + e = b) (l : b + ∑ c, d c ≤ W) {s r x} (k : s ∈ sec e) (m : x ∈ (cube U d w a).below r) :
    along U d a b s x ∈ (cube U d w b).below r := by
  rw [mem_below] at *; exact ⟨(isHom_along h q l k).top m.1, fun I i => by simp [m.2 I i]⟩

theorem span_cube [Fintype ι] (l : a + ∑ c, d c ≤ W) (s : J ⊆ I) : (cube U d w a).span J I = (U.multiples J h).obj (a + ∑ c ∈ I, d c) := by
  refine le_antisymm (sup_le (Finset.sup_le fun c m => Lin.Map.image_le_iff.2 fun x t => ?_) (Graded.Sub.bot_le ..)) fun x m => ?_
  · exact Lin.Map.mem_preimage.2 (act_mem_multiples m (degree_edge (s m)) (window l) t)
  refine multiples_induction m _ (fun _ m => bot_le_span (K := cube U d w a) m) fun c m b e x t => ?_
  obtain rfl := add_right_cancel (e.trans (degree_edge (s m)).symm)
  exact (le_sup_of_le_left (le_sup (f := fun c => ((cube U d w a).edge I c).image ((cube U d w a).top (I.erase c))) m) : _ ≤ (cube U d w a).span J I)
    (Lin.Map.mem_image.2 ⟨_, t, rfl⟩)

end SteinbergRankThree.Picard.Homology
