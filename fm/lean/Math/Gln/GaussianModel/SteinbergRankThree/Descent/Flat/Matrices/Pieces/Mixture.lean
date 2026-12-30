import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.Subquotients
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

namespace SteinbergRankThree.Descent.Matrices.Pieces

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {K F : Lin} [Tensor K] [Tensor F] {α β κ : Type} [Finite α] [Fintype β] [Finite κ] {S H T P : Set Site} {a δ : ℝ}

theorem rk_copies_mix {Q : Partition F β} {X : β → F.Sub κ} {g : α → Perm Site} {Y} (q : Q.In (On S)) (l : S ⊆ H) (x : ∀ m, On Sᶜ (X m))
    (f : ∀ a, ∀ s ∈ H, g a s = s) (y : On Hᶜ Y) : rk (copies g (Q.mix X) ⊓ Y) = ∑ m, rk (Q m) * rk (copies g (X m) ⊓ Y) := by
  replace f a s (m : s ∈ S) := f a s (l m)
  rw [← Q.rk_mix_inf (X := fun m => copies g (X m)) (fun m => q.off ((On _).pi fun a => ?_)) (q.off (On.mono y (by simpa)))]
  · simp only [copies, Q.mix_pi, q.perm_mix (f _)]
  · simpa only [Set.image_compl_eq (g a).bijective, Site.image_of_fix (f a)] using On.image (x m) (g a)

theorem exists_mixture [Complete K] [IsRich K] {e : SitedFieldEmbedding K F} {w η : β → ℝ} {Z : β → K.Sub κ} {B : β → F.Sub κ} (w0 : ∀ m, 0 ≤ w m)
    (pos : 0 < ∑ m, w m) (s : S.Countable) (sub : S ⊆ H) (i : (H \ S).Infinite) (t : T.Countable) (apart : Disjoint H T) (sub' : P ⊆ T)
    (z : ∀ m, On (S ∪ T) (Z m)) (b : ∀ m, On (S ∪ T) (B m)) (alike : ∀ m, Alike e S (η m) (Z m) (B m)) (stable : ∀ m, Stable P a (η m) (Z m))
    (small : ∑ m, w m * η m ≤ (∑ m, w m) * δ) : ∃ (X : K.Sub κ) (C : F.Sub κ), On (H ∪ T) X ∧ On (H ∪ T) C ∧ Alike e H δ X C ∧ Stable P a δ X ∧
      ∀ ⦃α : Type⦄ [Finite α] ⦃g : α → Perm Site⦄ ⦃Y⦄, (∀ a, ∀ s ∈ H, g a s = s) → On Hᶜ Y →
        ∑ m, w m * rk (copies g (B m) ⊓ Y) = (∑ m, w m) * rk (copies g C ⊓ Y) := by
  obtain ⟨Q, r, q⟩ : ∃ Q : Partition K β, (∀ m, rk (Q m) = w m / ∑ m, w m) ∧ Q.In (On (H \ S)) := by
    obtain ⟨Q, R, r, -, c, d, q⟩ := (IsRich.out (k := K)).packings.exists_partition_on (fun m => div_nonneg (w0 m) pos.le)
      (by rw [← sum_div, div_self pos.ne']) s
    obtain ⟨g, -, l⟩ := exists_perm_into s c i d
    exact ⟨Q.image (perm g), by simpa, (q.copy g).subset l⟩
  have mean : ∑ m, rk (Q m) * η m ≤ δ := by simpa only [r, div_mul_eq_mul_div, ← sum_div, div_le_iff₀' pos]
  have d : Disjoint (H \ S) (S ∪ T) := Set.disjoint_sdiff_left.union_right (apart.mono_left Set.sdiff_subset)
  have z' m := On.compl (z m) d; have b' m := On.compl (b m) d
  have big : Q.In (On (H ∪ T)) := q.subset (Set.sdiff_subset.trans (by simp))
  refine ⟨Q.mix Z, (Q.image e.toEmb).mix B, big.mix fun m => On.mono (z m) (by gcongr), (big.emb e).mix fun m => On.mono (b m) (by gcongr),
    fun α _ g Y f y => ?_, (Stable.mix (t.mono sub') (q.subset (d.mono_right (sub'.trans (by simp))).subset_compl_right)
      (fun m => q.off (z' m)) stable).mono le_rfl mean, fun α _ g Y f y => ?_⟩
  · grw [rk_copies_mix q Set.sdiff_subset z' f y, rk_copies_mix (q.emb e) Set.sdiff_subset b' f (e.on y), ← sum_sub_distrib, abs_sum_le_sum_abs,
      ← mean, sum_mul]
    gcongr with m
    grw [Partition.image_apply, Emb.rk_eq, ← mul_sub, abs_mul, abs_of_nonneg (rk_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (alike m (fun a x k => f a x (sub k)) (On.mono y (by simpa))) (rk_nonneg _)
  · rw [rk_copies_mix (q.emb e) Set.sdiff_subset b' f y]
    simp only [Partition.image_apply, Emb.rk_eq, r, div_mul_eq_mul_div, ← sum_div, mul_div_cancel₀ _ pos.ne']

end SteinbergRankThree.Descent.Matrices.Pieces
