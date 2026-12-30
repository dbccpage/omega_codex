import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.HybridSuccessiveReplacement
import Gln.GaussianModel.MaassForms.RichFields.Mixture

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {F : Lin} [Tensor F] {α β κ : Type} [Fintype β] [Finite κ] {S P : Set Site} {M : β → F.Sub Unit} {H : β → Set Site} {w : ℝ}

theorem Under.move {G X : F.Sub κ} {M} {g : Perm Site} (h : Under S M G X) (s : S.Countable) (p : P.Countable) (d : Disjoint S P)
    (f : ∀ s ∈ P, g s = s) (m : On S M) (x : On (S ∪ P) X) : Under (S ∪ g '' S) (perm g M) G (perm g X) := fun Z z => by
  rw [inf_right_comm, ← Lax.map_pow, ← Hom.map_inf, rk_perm_inf s p d f (by sites) (by sites) (by sites), inf_right_comm, Emb.rk_eq]
  exact h (by sites)

theorem rk_means {G A : α → F.Sub κ} {X : α → β → F.Sub κ} {S : α → Set Site} (pos : 0 ≤ w)
    (mean : ∀ a Z, On (S a)ᶜ Z → rk (A a ⊓ Z) = ∑ k, w * rk (X a k ⊓ Z)) (step : ∀ a k, Under (S a ∪ H k) (M k) (G a) (X a k))
    (o : Pairwise fun a b => On (S a)ᶜ (A b) ∧ On (S a)ᶜ (G b) ∧ ∀ k, On (S a)ᶜ (X b k))
    (o' : Pairwise fun k l => On (H k)ᶜ (M l) ∧ ∀ a, On (H k)ᶜ (X a l)) (m : ∀ k, On (H k) (M k)) (m' : ∀ a k, On (S a)ᶜ (M k))
    (g : ∀ k a, On (H k)ᶜ (G a)) {c : ℝ} (c0 : 0 ≤ c) (s : Finset α) {u : Finset β} (big : c + w * #s ≤ w * #u) {Z}
    (z : ∀ a ∈ s, On (S a)ᶜ Z) (z' : ∀ k ∈ u, On (H k)ᶜ Z) : c ^ #s * (rk (u.inf M) * rk (s.inf G ⊓ Z)) ≤ rk (s.inf A ⊓ Z ⊓ (u.inf M).pow κ) := by
  classical
  induction s using Finset.cons_induction generalizing u Z with
  | empty =>
    have i : Indep (u.inf M) Z := (Apart Z).finsetInf fun k h => On.indep_compl (m k) (z' k h)
    simp [rk_inf_pow i.symm, mul_comm]
  | cons a s n ih =>
    rw [forall_mem_cons] at z
    rw [card_cons, Nat.cast_succ] at big
    have ne {b} (h : b ∈ s) := ne_of_mem_of_not_mem h n
    rw [inf_cons, inf_cons, inf_assoc (A a), inf_assoc (A a), card_cons, pow_succ', mul_assoc,
      mean _ _ (Class.inf _ (Class.inf _ (Class.finsetInf _ fun b h => (o (ne h).symm).1) z.1) (Class.pow _ (Class.finsetInf _ fun k _ => m' a k)))]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := u) fun _ => mul_nonneg pos (rk_nonneg _))
    refine (mul_le_mul_of_nonneg_right (show c ≤ #u * w by nlinarith [(#s).cast_nonneg (α := ℝ)])
      (mul_nonneg (by positivity) (mul_nonneg (rk_nonneg _) (rk_nonneg _)))).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun k h => mul_le_mul_of_nonneg_left ?_ pos
    have v := ih (u := u.erase k) (Z := X a k ⊓ Z ⊓ (M k).pow κ) (by rw [cast_card_erase_of_mem h]; linarith)
      (fun b h => Class.inf _ (Class.inf _ ((o (ne h)).2.2 k) (z.2 b h)) (Class.pow _ (m' b k))) fun l h =>
      have q := o' (ne_of_mem_erase h); Class.inf _ (Class.inf _ (q.2 a) (z' l (mem_of_mem_erase h))) (Class.pow _ q.1)
    have t := step a k (Z := s.inf G ⊓ Z) (Set.compl_union .. ▸
      Class.inf _ (Class.finsetInf _ fun b h => On.inter (o (ne h).symm).2.1 (g k b)) (On.inter z.1 (z' k h)))
    rw [← insert_erase h, inf_insert, (On.indep_compl (m k) (Class.finsetInf _ fun l h => (o' (ne_of_mem_erase h).symm).1)).rk_inf,
      mul_comm (rk (M k)), mul_assoc, inf_assoc]
    refine le_trans ?_ (v.trans_eq (by rw [pow_inf]; congr 1; ac_rfl))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (t.trans_eq (by congr 1; ac_rfl)) (rk_nonneg _)) (by positivity)

theorem finsetInf_ne_bot {β : Type} {M : β → F.Sub Unit} {H : β → Set Site} (apart : Pairwise fun k l => Disjoint (H k) (H l)) (m : ∀ k, On (H k) (M k))
    (ne : ∀ k, M k ≠ ⊥) (s : Finset β) : s.inf M ≠ ⊥ := by
  rw [Ne, ← rk_eq_zero]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s n ih =>
    rw [inf_cons, (On.indep_compl (m k) (Class.finsetInf _ fun l h => On.compl (m l) (apart (ne_of_mem_of_not_mem h n).symm))).rk_inf]
    exact mul_ne_zero (by simp [ne]) ih

theorem rk_copies_mix [Finite α] {G : F.Sub κ} {X : β → F.Sub κ} {Q : Partition F β} {R : Set Site} (q : Q.In (On S)) (pos : 0 ≤ w)
    (unif : ∀ k, rk (Q k) = w) (d : Disjoint S P) (r : Disjoint R (S ∪ P)) (sub : ∀ k, H k ⊆ R) (apart : Pairwise fun k l => Disjoint (H k) (H l))
    (o : On (S ∪ P) G) (m : ∀ k, On (H k) (M k)) (x : ∀ k, On (H k ∪ P) (X k)) (step : ∀ k, Under (S ∪ H k) (M k) G (X k))
    {g : α → Perm Site} (c : Copies R (S ∪ P) g) (few : w * Nat.card α ≤ 1) {Y} (y : On (⋃ a, g a '' S)ᶜ Y) (y' : On Rᶜ Y) :
    (1 - w * Nat.card α) ^ Nat.card α * (rk (univ.inf M) * rk (copies g G ⊓ Y)) ≤ rk (copies g (Q.mix X) ⊓ Y ⊓ (univ.inf M).pow _) := by
  let := Fintype.ofFinite α
  have fix (a k) (s) (h : s ∈ H k) := c.fix a s (sub k h)
  have x' (a k) := On.copy (x k) (fix a k)
  have r' (a) : Disjoint R (g a '' S ∪ g a '' P) := Set.image_union .. ▸ c.shared a
  have o' (a) : On (g a '' S ∪ g a '' P) (perm (g a) G) := Set.image_union .. ▸ On.image o _
  have one : w * #(univ : Finset β) = 1 := by simpa [unif, mul_comm] using Q.sum_rk
  rw [Nat.card_eq_fintype_card] at few ⊢
  refine rk_means (S := (g · '' S)) (H := H) (X := fun a k => (perm (g a) (X k)).comap (.pull (a, ·))) pos (fun a Z z => ?_) (fun a k => ?_)
    (fun a b n => ?_) (fun k l n => ⟨On.compl (m l) (apart n), fun a => ?_⟩) m (fun a k => ?_) (fun k a => ?_) (sub_nonneg.2 few) univ
    (by rw [one, card_univ, sub_add_cancel]) (fun a _ => On.mono y (Set.compl_subset_compl.2 (Set.subset_iUnion (g · '' S) a)))
    fun k _ => On.mono y' (Set.compl_subset_compl.2 (sub k))
  · beta_reduce; rw [Q.map_mix, ← Partition.mix_comap, Partition.rk_mix_inf _ (fun k => (q.copy _).off ?_) ((q.copy _).off z)]
    · simp [unif]
    · exact Class.comap _ (On.compl (x' a k) (by sites [r' a, sub k, Set.disjoint_image_of_injective (g a).injective d]))
  · exact .comap (by simpa only [Set.image_union, Site.image_of_fix (fix a k), On.fixed (m k) (fix a k)] using (step k).copy (g a)) (On.inr (m k)) _
  · have e : Disjoint (g a '' S) (R ∪ g b '' (S ∪ P)) := ((c.shared a).symm.union_right (c.pairwise n)).mono_left (Set.image_mono Set.subset_union_left)
    have l (k) : On (R ∪ (S ∪ P)) (X k) := On.mono (x k) (Set.union_subset_union (sub k) Set.subset_union_right)
    have t {X : F.Sub κ} (h : On (R ∪ (S ∪ P)) X) := Class.comap _ (f := .pull (b, ·)) (On.compl (On.copy h (c.fix b)) e)
    exact ⟨t ((q.subset (by sites)).mix l), t (On.inr o), fun k => t (l k)⟩
  · exact Class.comap _ (On.compl (x' a l) ((apart n).union_right ((r' a).mono (sub k) Set.subset_union_right)))
  · exact On.compl (m k) ((r' a).mono (sub k) Set.subset_union_left).symm
  · exact Class.comap _ (On.compl (o' a) ((r' a).mono_left (sub k)))

end SteinbergRankThree.Descent.Matrices
