import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.MaximisingSubmodule
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Pairs
open GaussianFoundations.Galois (SitedFieldEmbedding)

namespace Pairs
variable {L : Lin} [Ranked L] {u e : Op L} {X : L.Sub Unit}

theorem rank_nullity (u : Op L) (X : L.Sub Unit) : rk (X ⊓ u.ker) + rk (img u X) = rk X := by
  have h {Z} (l : Z ≤ u.graph) : rk (Z.map .fst) = rk Z := rk_map_eq fun x m z => by
    have a := mem_graph.1 (l m); have b : x (.inl ()) = 0 := by simpa using congrFun z ()
    funext i; rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [← a, b]
  have := rk_exact .snd (u.graph ⊓ X.comap .fst)
  rw [← h (inf_le_left.trans inf_le_left), ← h inf_le_left, inf_right_comm, map_inf_comap, map_inf_comap, ← pre, pre_bot] at this
  simpa [inf_comm X, img] using this

theorem defect_eq_rk (u : Op L) : defect u = rk (u.range ⊓ u.ker) := by
  have := rank_nullity u u.range
  simp only [img_range, Op.rk_range, defect] at *; linarith

theorem split_of_keeps (h : Keeps u X) : Split u.range u.ker X := by
  unfold Split; linarith [rank_nullity u X, rk_mono (le_inf h (img_le_range (a := u)))]

theorem inf_le_img (i : e * e = e) : X ⊓ e.range ≤ img e X := fun v m => mem_img.2 ⟨v (), m.1, (Op.mem_range_idem i).1 m.2⟩

theorem Split.keeps (h : Split e.range e.ker X) (i : e * e = e) : Keeps e X :=
  (eq_of_le_of_rk_le (inf_le_img i) (by unfold Split at h; linarith [rank_nullity e X])).ge.trans inf_le_left

end Pairs

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {j : SitedFieldEmbedding k L} {W : Set Site} {X : L.Sub Unit}
  {Y : k.Sub Unit} {a : Op k}

theorem Dominates.keeps (h : Dominates j W X Y) (c : W.Countable) (l : Lies Wᶜ a) (x : Keeps (up j a) X) : Keeps a Y := by
  let B := lying (Op k) Wᶜ ⊓ (stabiliser X).comap (up j).toRingHom
  have idem {e} (m : e ∈ B) (i : e * e = e) : e ∈ stabiliser Y :=
    (h.meets.split (I := e.range) (K := e.ker) (Class.map _ (Op.lies_iff.1 m.1)) (Class.comap _ (Op.lies_iff.1 m.1))
      (by rw [← Op.range_map, ← Op.ker_map]; exact split_of_keeps m.2)).keeps i
  obtain ⟨S, cS, o⟩ := exists_on X
  obtain ⟨E, m, mul, sum⟩ : ∃ E : Bool → Bool → Op k, (∀ s t, E s t ∈ B) ∧ (∀ s t u v, E s t * E u v = if t = u then E s v else 0) ∧ ∑ s, E s s = 1 := by
    obtain ⟨E, mul, sum, -⟩ := exists_matrix_units (Op k) Bool
    obtain ⟨g, -, l⟩ := Lies.exists_copy (lying (Op k) (W ∪ S)ᶜ).one_mem (c.union cS) (Nominal.lies E)
    refine ⟨fun s t => g • E s t, fun s t => ⟨((l.apply s).apply t).mono (by simp), keeps_of_lies o ((up j).lies_iff.2 (((l.apply s).apply t).mono (by simp)))⟩,
      by simp [← smul_mul', mul], by rw [← Finset.smul_sum, sum, smul_one]⟩
  have mul' (s t u v z) : E s t * (E u v * z) = if t = u then E s v * z else 0 := by simp [← mul_assoc, mul]
  have off {b s t} (mb : b ∈ B) (n : t ≠ s) : E s s * b * E t t ∈ stabiliser Y :=
    (add_mem_cancel_left (idem (m s s) (by simp [mul]))).1 <| idem (add_mem (m s s) (mul_mem (mul_mem (m s s) mb) (m t t))) <| by
      simp [mul_add, add_mul, mul_assoc, mul, mul', n]
  have ma : a ∈ B := ⟨l, x⟩
  rw [← mem_stabiliser, show a = (∑ s, E s s) * a * ∑ s, E s s by rw [sum]; simp, Finset.sum_mul, Finset.sum_mul_sum]
  refine sum_mem fun s _ => sum_mem fun t _ => ?_
  obtain rfl | n := eq_or_ne t s
  · simpa only [mul_assoc, mul, mul', ite_true] using mul_mem (off (mul_mem ma (m t !t)) t.not_ne_self) (off (m (!t) t) t.not_ne_self.symm)
  · exact off ma n

end FormsAsCovers.Tuples
