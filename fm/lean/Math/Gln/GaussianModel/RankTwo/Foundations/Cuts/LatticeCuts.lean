import Gln.GaussianModel.RankTwo.Foundations.Cuts.IteratedCuts
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Finset
variable {K : Lin} [Tensor K] [ValuedField K] {α : Type*} {ι : Type} [Finite ι] {S T U : Set Site} {g : α → Perm Site} {s u : Finset α} {a : α} {t Θ : ℝ}

instance : Moves (Data.lin K) := ⟨move, Lies, Lies.mono, Lies.fixed, Lies.image⟩

@[simp] theorem Moves.act_eq_move (g) (X : K.Mod ι) : Moves.act g X = move g X := rfl

section
variable {J Y Z : K.Mod ι} {A N : K.Sub ι}

@[simp] theorem sub_cut : sub (cut g A s N) = cut g (sub A) s (sub N) := sub.map_cut fun _ => (move_sub ..).symm

@[simp] theorem span_cut : span (cut g J s Y) = cut g (span J) s (span Y) := span.map_cut fun _ => span_move ..

@[simp] theorem twist_cut : twist t (cut g J s Y) = cut g (twist t J) s (twist t Y) := (twist t).map_cut fun _ => (move_twist ..).symm

theorem lat_cut : lat (cut g A s N) = cut g (sub A) s (lat N) := by rw [lat, lat, sub_cut, cut_inf]

theorem cut_within (w : Y ≲ Z := by within) : cut g J s Y ≲ Z := by have : cut g J s Y ≤ Y := cut_le; within

theorem lead_cut_le (t : ℝ) : lead t (cut g J s Y) ≤ cut g (lead t J) s (lead t Y) := by
  rw [lead, twist_cut]; exact fib.cut_le fun _ => fib_move ..

theorem fib_cut_le : fib (cut g J s Y) ≤ cut g (fib J) s (fib Y) := by simpa using lead_cut_le (g := g) (J := J) (s := s) (Y := Y) 0

theorem lead_cut_generic (t : ℝ) (l : J ≤ sub A) : lead t (cut g J s Y) ≤ cut g (red A) s (lead t Y) := by grw [lead_cut_le, l, lead_sub]

theorem lead_cut_shallow (l : J ≤ sub A ⊔ ball Θ) (h : t < Θ) : lead t (cut g J s Y) ≤ cut g (red A) s (lead t Y) := by
  grw [lead_cut_le, lead_le_of_le_sup_ball l h, lead_sub]

theorem lies_cut (h : Copies S T g) (j : Lies (S ∪ T) J := by sites) (y : Lies U Y := by sites) (i : S ⊆ U := by sites)
    (k : ∀ a ∈ s, g a '' T ⊆ U := by sites) : Lies U (cut g J s Y) := supp_cut h j y i k

theorem Spare.lies_off (h : Spare S T g) (j : Lies (S ∪ T) J) (y : Lies S Y) (s : Finset α) : Lies Tᶜ (cut g J s Y) :=
  lies_cut h.toCopies j (Lies.compl y h.disjoint.symm) h.disjoint.subset_compl_right fun a _ => (h.apart a).subset_compl_left

theorem Spare.lies_off_copy (h : Spare S T g) (j : Lies (S ∪ T) J) (y : Lies S Y) (n : a ∉ s) : Lies (g a '' T)ᶜ (cut g J s Y) :=
  lies_cut h.toCopies j (Lies.compl y (h.shared a).symm) (h.shared a).subset_compl_right fun _ i => (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right

end

variable {M : K.Sub Unit} {J Y Z R : K.Mod Unit}

theorem len_inf_apart (y : ValuedField.Apart (sub M) Y := by sites) (r : ValuedField.Apart (sub M) R := by sites) (w : Y ≲ R := by within) :
    len (Y ⊓ sub M) R = rk M * len Y R := by
  rw [← len_inf_of_le (inf_le_right : Y ⊓ sub M ≤ _), inf_comm Y, inf_comm R, ← lat_mul y, ← lat_mul r, len_mul_right (lat M) Y R, fibreRank_lat]

theorem len_cut_source (h : Copies S T g) (m : On T M) (y : ∀ a ∈ s, Lies (g a '' T)ᶜ Y) (r : ∀ a ∈ s, Lies (g a '' T)ᶜ R) (w : Y ≲ R := by within) :
    len (cut g (sub M) s Y) R = rk M ^ #s * len Y R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    rw [forall_mem_insert] at y r
    have o : Lies (g a '' T)ᶜ (cut g (sub M) s Y) := lies_cut h (lies_sub.2 (On.inr m)) y.1 (h.shared a).subset_compl_right fun b i =>
      (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right
    have k := lies_sub.2 (On.image m (g a))
    rw [cut_insert, Moves.act_eq_move, move_sub, len_inf_apart ⟨_, k, o⟩ ⟨_, k, r.1⟩ (cut_within w), ih y.2 r.2, card_insert_of_notMem n, Emb.rk_eq]
    ring

namespace Spare
variable (h : Spare S T g) (m : On T M) (j : Lies (S ∪ T) J) (y : Lies S Y) (r : Lies S R) (l : J ≤ sub M)
include h m j y l

theorem len_cut_anti (i : u ⊆ s) (z : ∀ a, Lies (g a '' T)ᶜ Z) (r : ∀ a, Lies (g a '' T)ᶜ R) (w : Y ⊓ Z ≲ R := by within) :
    len (cut g J s Y ⊓ Z) R ≤ rk M ^ (#s - #u) * len (cut g J u Y ⊓ Z) R := by
  classical
  have v : cut g J u Y ⊓ Z ≲ R := by rw [← cut_inf]; exact cut_within w
  rw [← card_sdiff_of_subset i, ← len_cut_source h.toCopies m (fun a k => Class.inf _ (h.lies_off_copy j y (mem_sdiff.1 k).2) (z a)) (fun a _ => r a) v]
  refine len_mono_left ?_ _ (cut_within v)
  nth_rw 1 [cut_inf, ← sdiff_union_of_subset i, cut_union]; gcongr

theorem len_rate_le (s : Finset α) (w : Y ⊓ sub M ≲ J := by within) : len (cut g J s Y ⊓ sub M) J ≤ rk M ^ #s * len (Y ⊓ sub M) J := by
  simpa using h.len_cut_anti m j y l (empty_subset s) (fun a => lies_sub.2 (On.compl m (h.apart a).symm))
    (fun a => Lies.compl j ((h.shared a).union_left (h.apart a)).symm) w

include r

theorem len_cut_insert_eq [DecidableEq α] (n : a ∉ s) (w : Y ≲ R := by within) :
    len (cut g J (insert a s) Y) R = rk M * len (cut g J s Y) R - len (cut g J s Y ⊓ sub M) (cut g J s Y ⊓ J ⊔ R) := by
  have v : cut g J s Y ≲ R := cut_within w
  nth_rw 1 [h.cut_insert j y n, ← Lies.fixed r (h.fix a)]
  rw [Moves.act_eq_move, len_move, ← len_inf_apart ⟨T, lies_sub.2 m, h.lies_off j y s⟩ ⟨T, lies_sub.2 m, Lies.compl r h.disjoint.symm⟩ v,
    len_eq_of_le_left (inf_le_inf_left (cut g J s Y) l) R]
  ring

theorem len_cut_insert [DecidableEq α] (k : R ⊓ sub M ≤ J) (n : a ∉ s) (w : Y ≲ R := by within) :
    len (cut g J (insert a s) Y) R = rk M * len (cut g J s Y) R - len (cut g J s Y ⊓ sub M) J := by
  rw [h.len_cut_insert_eq m j y r l n w, len_congr_right (Z := J) (X := _ ⊓ sub M)]
  rw [inf_comm, sup_inf_assoc_of_le _ (inf_le_inf_left _ l), inf_assoc, inf_of_le_right l, sup_eq_left, inf_left_comm]; gcongr

theorem le_len_cut (k : R ⊓ sub M ≤ J) (p : 0 < rk M) (s : Finset α) (w : Y ≲ R := by within) :
    rk M ^ #s * (len Y R - #s / rk M * len (Y ⊓ sub M) J) ≤ len (cut g J s Y) R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    grw [h.len_cut_insert m j y r l k n w, ← ih, h.len_rate_le m j y l s (w.imp fun t i => by simp only [Hom.map_inf, twist_sub]; grw [i, k]), card_insert_of_notMem n]
    apply le_of_eq; push_cast; field_simp; ring

omit h in
theorem len_cut_range {g : ℕ → Perm Site} (h : Spare S T g) (k : R ⊓ sub M ≤ J) (p : 0 < rk M) (n : ℕ) (w : Y ≲ R := by within) :
    len (cut g J (range n) Y) R / rk M ^ n = len Y R - ∑ i ∈ range n, len (cut g J (range i) Y ⊓ sub M) J / rk M ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← _root_.sub_sub, ← ih, range_add_one, h.len_cut_insert m j y r l k (by simp) w]; field_simp; ring

theorem newton_len (p : 0 < rk M) (s : Finset α) (w : Y ≲ R := by within) :
    len (cut g J s Y) R + #s / rk M * len (cut g J s Y ⊓ sub M) (J ⊔ R) ≤ rk M ^ #s * len Y R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    have v : cut g J s Y ≲ R := cut_within w
    have b := len_mono_right (cut g J s Y ⊓ sub M) (sup_le_sup_right (inf_le_right : cut g J s Y ⊓ J ≤ J) R)
    grw [h.len_cut_insert_eq m j y r l n w, h.len_cut_anti m j y l (subset_insert a s) (fun a => lies_sub.2 (On.compl m (h.apart a).symm))
      (fun a => Class.sup _ (Lies.compl j ((h.shared a).union_left (h.apart a)).symm) (Lies.compl r (h.shared a).symm)), ← b, card_insert_of_notMem n,
      pow_succ' _ #s, mul_assoc, ← ih]
    apply le_of_eq; simp only [add_tsub_cancel_left]; push_cast; field_simp; ring

end Spare
end RankTwoForms
