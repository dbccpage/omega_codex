import Gln.GaussianModel.RankTwo.Foundations.Cuts.IteratedCuts
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Lin.Sub Equiv Finset
variable {K K' : Lin} [Tensor K] [Tensor K'] {α : Type*} {S T U : Set Site} {g : α → Perm Site} {s u : Finset α} {a : α} {J M R Y Z : K.Sub Unit}

theorem excess_inf_indep (y : Indep Y M := by sites) (r : Indep R M := by sites) : exc (Y ⊓ M) R = rk M * exc Y R := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, y.rk_inf, (y.inf_left r).rk_inf]; ring

theorem excess_inf_eq_sub (l : J ≤ M) (k : Y ⊓ R ⊓ M ≤ J) (y : Indep Y M := by sites) (r : Indep R M := by sites) :
    exc (Y ⊓ J) R = rk M * exc Y R - exc (Y ⊓ M) J := by
  have e : Y ⊓ J ⊓ R = Y ⊓ M ⊓ R := le_antisymm (by gcongr) (by rw [inf_right_comm] at k; exact le_inf (le_inf (by simp [inf_assoc]) k) inf_le_right)
  rw [← excess_inf_indep y r]; simp only [excess_eq_rank_sub_rank_inf₂, e, inf_assoc Y M J, inf_of_le_right l]; ring

theorem sub_le_excess_inf (J : K.Sub Unit) (y : Indep Y M := by sites) (r : Indep R M := by sites) : rk M * exc Y R - exc (Y ⊓ M) J ≤ exc (Y ⊓ J) R := by
  rw [← excess_inf_indep y r, ← excess_inf_right_of_le₂ (inf_le_left : Y ⊓ M ≤ Y) J]; linarith [excess_triangle₄ (Y ⊓ M) (Y ⊓ J) R]

theorem excess_sup_compl (c : IsCompl M Z) (l : J ≤ M) (m : Indep Y M := by sites) (z : Indep Y Z := by sites) : exc Y (J ⊔ Z) = exc (Y ⊓ M) J := by
  have e : Y = Y ⊓ M ⊔ Y ⊓ Z := by rw [← m.inf_sup z, c.sup_eq_top, inf_top_eq]
  have k : Y ⊓ Z ≤ J ⊔ Z := le_sup_of_le_right inf_le_right
  nth_rw 1 [e]
  rw [excess_sup_eq_add₅, excess_eq_zero₂.2 k, sup_of_le_left k, zero_add, ← excess_inf_right_of_le₂ (inf_le_right : Y ⊓ M ≤ M), inf_comm M, sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq]

theorem _root_.GaussianFoundations.Galois.Point.cut_le (x : Galois.Point K K') : x (cut g J s Y) ≤ cut g (x J) s (x Y) := x.toLax.cut_le fun _ => x.map_perm ..

@[simp] theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.map_cut (x : SitedFieldEmbedding K K') : x (cut g J s Y) = cut g (x J) s (x Y) := x.toHom.map_cut fun _ => x.map_perm ..

theorem on_cut (h : Copies S T g) (j : On (S ∪ T) J := by sites) (y : On U Y := by sites) (i : S ⊆ U := by sites)
    (k : ∀ a ∈ s, g a '' T ⊆ U := by sites) : On U (cut g J s Y) := supp_cut h j y i k

theorem excess_cut_source (h : Copies S T g) (m : On T M) (y : ∀ a ∈ s, On (g a '' T)ᶜ Y) (r : ∀ a ∈ s, On (g a '' T)ᶜ R) :
    exc (cut g M s Y) R = rk M ^ #s * exc Y R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    rw [forall_mem_insert] at y r
    have o : On (g a '' T)ᶜ (cut g M s Y) := on_cut h (On.inr m) y.1 (h.shared a).subset_compl_right fun b i =>
      (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right
    rw [cut_insert, Moves.act_eq_perm, excess_inf_indep (On.indep_compl (On.image m _) o).symm (On.indep_compl (On.image m _) r.1).symm, ih y.2 r.2,
      card_insert_of_notMem n, Emb.rk_eq]
    ring

namespace Spare
variable (h : Spare S T g) (m : On T M) (j : On (S ∪ T) J) (y : On S Y) (r : On S R)
include h j y

theorem off_cut (s : Finset α) : On Tᶜ (cut g J s Y) :=
  on_cut h.toCopies j (On.compl y h.disjoint.symm) h.disjoint.subset_compl_right fun a _ => (h.apart a).subset_compl_left

theorem off_cut_copy (n : a ∉ s) : On (g a '' T)ᶜ (cut g J s Y) :=
  on_cut h.toCopies j (On.compl y (h.shared a).symm) (h.shared a).subset_compl_right fun _ i => (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right

include m

theorem excess_cut_anti (l : J ≤ M) (i : u ⊆ s) (z : ∀ a, On (g a '' T)ᶜ Z) (r : ∀ a, On (g a '' T)ᶜ R) :
    exc (cut g J s Y ⊓ Z) R ≤ rk M ^ (#s - #u) * exc (cut g J u Y ⊓ Z) R := by
  classical
  rw [← card_sdiff_of_subset i, ← excess_cut_source h.toCopies m (fun a k => Class.inf _ (h.off_cut_copy j y (mem_sdiff.1 k).2) (z a)) fun a _ => r a, cut_inf]
  nth_rw 1 [← sdiff_union_of_subset i, cut_union]; gcongr

theorem rate_le (l : J ≤ M) (s : Finset α) : exc (cut g J s Y ⊓ M) J ≤ rk M ^ #s * exc (Y ⊓ M) J := by
  simpa using h.excess_cut_anti m j y l (empty_subset s) (Z := M) (R := J) (fun a => On.compl m (h.apart a).symm) fun a =>
    On.compl j ((h.shared a).union_left (h.apart a)).symm

include r

theorem excess_cut_insert [DecidableEq α] (l : J ≤ M) (k : Y ⊓ R ⊓ M ≤ J) (n : a ∉ s) :
    exc (cut g J (insert a s) Y) R = rk M * exc (cut g J s Y) R - exc (cut g J s Y ⊓ M) J := by
  have := h.off_cut j y s; have := h.disjoint
  nth_rw 1 [h.cut_insert j y n, ← On.fixed r (h.fix a)]
  rw [Moves.act_eq_perm, Emb.excess_hom_eq, excess_inf_eq_sub l (by grw [cut_le, k])]

theorem le_excess_cut_insert [DecidableEq α] (n : a ∉ s) : rk M * exc (cut g J s Y) R - exc (cut g J s Y ⊓ M) J ≤ exc (cut g J (insert a s) Y) R := by
  have := h.off_cut j y s; have := h.disjoint
  nth_rw 2 [← On.fixed r (h.fix a)]
  rw [h.cut_insert j y n, Moves.act_eq_perm, Emb.excess_hom_eq]; exact sub_le_excess_inf J

theorem le_excess_cut (l : J ≤ M) (p : 0 < rk M) (s : Finset α) : rk M ^ #s * (exc Y R - #s / rk M * exc (Y ⊓ M) J) ≤ exc (cut g J s Y) R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    grw [← h.le_excess_cut_insert m j y r n, ← ih, h.rate_le m j y l, card_insert_of_notMem n]
    apply le_of_eq; push_cast; field_simp; ring

omit h in
theorem excess_cut_range_eq_sub_sum {g : ℕ → Perm Site} (h : Spare S T g) (l : J ≤ M) (k : Y ⊓ R ⊓ M ≤ J) (p : 0 < rk M) (n : ℕ) :
    exc (cut g J (range n) Y) R / rk M ^ n = exc Y R - ∑ i ∈ range n, exc (cut g J (range i) Y ⊓ M) J / rk M ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← sub_sub, ← ih, range_add_one, h.excess_cut_insert m j y r l k (by simp)]; field_simp; ring

theorem newton_inequality_excess (l : J ≤ M) (p : 0 < rk M) (s : Finset α) :
    exc (cut g J s Y) R + #s / rk M * exc (cut g J s Y ⊓ M) (J ⊔ R) ≤ rk M ^ #s * exc Y R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    have b : exc (cut g J (insert a s) Y) R ≤ rk M * exc (cut g J s Y) R - exc (cut g J s Y ⊓ M) (J ⊔ R) := by
      have := h.off_cut j y s; have := h.disjoint
      nth_rw 1 [h.cut_insert j y n, ← On.fixed r (h.fix a)]
      rw [Moves.act_eq_perm, Emb.excess_hom_eq, ← excess_inf_indep, le_sub_comm, ← exc_sup_eq_sub_of_le (inf_le_inf_left _ l), sup_comm]; gcongr; exact inf_le_right
    grw [b, h.excess_cut_anti m j y l (subset_insert a s) (fun a => On.compl m (h.apart a).symm)
      (fun a => Class.sup _ (On.compl j ((h.shared a).union_left (h.apart a)).symm) (On.compl r (h.shared a).symm)), card_insert_of_notMem n,
      pow_succ' _ #s, mul_assoc, ← ih]
    apply le_of_eq; simp only [add_tsub_cancel_left]; push_cast; field_simp; ring

end Spare
end RankTwoForms
