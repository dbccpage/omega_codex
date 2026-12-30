import Gln.GaussianModel.Foundations.Sites.Main

namespace SteinbergRankThree.Separation
open GaussianFoundations Finset Lin.Sub

variable {L : Lin} [Tensor L] {σ J : Type*} {s : Finset σ} {X A : σ → L.Sub Unit} {k r : ℕ} {p q x z : ℝ}

theorem le_atLeast_iff (h : Set.Pairwise s fun a b => Indep (X a) (X b)) (e : k + r = #s + 1) {Y : L.Sub Unit} :
    Y ≤ atLeast s X k ↔ ∀ t ⊆ s, #t = r → Y ≤ t.sup X := by
  classical
  refine ⟨fun l t a b => l.trans (atLeast_le_iff.2 fun t' a' b' => ?_), fun l => ?_⟩
  · obtain ⟨i, m⟩ := inter_nonempty_of_card_lt_card_add_card a a' (by omega)
    exact (inf_le (Finset.mem_inter.1 m).2).trans (le_sup (Finset.mem_inter.1 m).1)
  induction s using Finset.induction generalizing k r Y with
  | empty =>
    rcases r with _ | r
    · exact (l ∅ le_rfl rfl).trans bot_le
    · simp [show k = 0 by simp at e; omega]
  | insert i s n H =>
    rcases k with _ | k; · simp
    rcases r with _ | r; · exact (l ∅ (by simp) rfl).trans bot_le
    have I (a) (m : a ∈ s) : Indep (X a) (X i) := h (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n)
    have h' := h.mono (coe_subset.2 (subset_insert i s))
    rw [card_insert_of_notMem n] at e
    have a : Y ≤ atLeast s X k := H (r := r + 1) h' (by omega) fun t m => l t (m.trans (subset_insert ..))
    have b : (s.powersetCard r).inf (·.sup X) ≤ atLeast s X (k + 1) := H (r := r) h' (by omega) fun t a b => inf_le (mem_powersetCard.2 ⟨a, b⟩)
    have c := inf_induction (s := s.powersetCard r) (f := (·.sup X)) (p := fun Z => Indep Z (X i) ∧ Y ≤ Z ⊔ X i) (by simp)
      (fun Z a Z' b => ⟨a.1.inf_left b.1, (le_inf a.2 b.2).trans (by simpa only [pow_unit] using (inf_sup_pow a.1 b.1).ge)⟩) fun t m => by
        obtain ⟨a, b⟩ := mem_powersetCard.1 m
        exact ⟨.finsetSup fun j m => I j (a m), by
          simpa [sup_comm] using l (insert i t) (insert_subset_insert _ a) (by rw [card_insert_of_notMem fun m => n (a m), b])⟩
    rw [atLeast_insert_indep n I, inf_comm, ← sup_inf_assoc_of_le _ (atLeast_antitone s X k.le_succ)]
    exact le_inf (c.2.trans (sup_le_sup_right b _)) a

theorem atLeast_inf_le (h : ∀ a ∈ s, ∀ b ∈ s, Indep (X a) (A b)) (k r) : atLeast s X k ⊓ atLeast s A r ≤ atLeast s (fun a => X a ⊓ A a) (k + r - #s) := by
  classical
  refine (isProduct_inf.finsetSup fun t m => .finsetInf fun a i => .symm (.atLeast fun b j => (h a ((mem_powersetCard.1 m).1 i) b j).symm)).trans_le
    (Finset.sup_le fun t m => ?_)
  obtain ⟨l, e⟩ := mem_powersetCard.1 m
  refine (isProduct_inf.flip.finsetSup fun t m => .finsetInf fun a i => .symm (.finsetInf fun b j => (h a (l i) b ((mem_powersetCard.1 m).1 j)).symm)).trans_le
    (Finset.sup_le fun t' m => ?_)
  obtain ⟨l', e'⟩ := mem_powersetCard.1 m
  refine le_trans (Finset.le_inf fun a m => inf_le_inf (inf_le (Finset.mem_inter.1 m).1) (inf_le (Finset.mem_inter.1 m).2))
    (inf_le_atLeast (t := t ∩ t') (inter_subset_left.trans l) ?_)
  have := card_union_add_card_inter t t'; have := card_le_card (union_subset l l'); omega

theorem inf_atLeast_le {F : Finset J} {X : J → σ → L.Sub Unit} (h : Set.Pairwise s fun a b => ∀ i ∈ F, ∀ j ∈ F, Indep (X i a) (X j b))
    (h' : ∀ a ∈ s, Set.Pairwise F fun i j => Indep (X i a) (X j a)) :
    (F.inf fun j => atLeast s (X j) (#s - r)) ≤ atLeast s (fun a => F.inf (X · a)) (#s - #F * r) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons i F n H =>
    simp only [inf_cons]
    refine (inf_le_inf_left _ (H (h.imp fun _ _ k i a j b => k i (by simp [a]) j (by simp [b])) fun a m => (h' a m).mono (by simp))).trans
      ((atLeast_inf_le (fun a x b y => .symm (.finsetInf fun j m => ?_)) _ _).trans (atLeast_antitone _ _ (by rw [card_cons, Nat.succ_mul]; omega)))
    obtain rfl | e := eq_or_ne b a
    exacts [h' b x (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n), h y x e _ (by simp [m]) _ (by simp)]

theorem excess_sup_inf_le_three_terms {U U' V V' X A : L.Sub Unit} (l : A ≤ X) (u : U ≤ U') (v : V ≤ V') (h : ∀ Z ∈ [U, U', V, V'], Indep Z X ∧ Indep Z A) :
    exc (U ⊔ U' ⊓ X) (V ⊔ V' ⊓ A) ≤ (1 - rk X) * exc U V + (rk X - rk A) * exc U' V + rk A * exc U' V' := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨⟨a, -⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨-, d⟩, -⟩ := h
  have e := rk_sup_inf_pow d c' v
  have f := isProduct_inf.excess_tensor_eq (b'.sup_left d) (b'.sup_left c')
  have g := rk_sup_inf_pow (b.sup_left c) (a.sup_left c) (sup_le_sup_right u V)
  have i : exc ((U' ⊔ V') ⊓ A) (U ⊔ V ⊔ (U' ⊔ V) ⊓ X) ≤ _ := (excess_mono₃ le_rfl (le_sup_of_le_right (inf_le_inf_left _ l))).trans f.le
  have j : rk (U ⊔ U' ⊓ X ⊔ (V ⊔ V' ⊓ A)) ≤ rk ((U' ⊔ V') ⊓ A ⊔ (U ⊔ V ⊔ (U' ⊔ V) ⊓ X)) := rk_mono (by order)
  rw [pow_unit] at e g; rw [excess_of_ge₂ (sup_le_sup_left v U')] at i
  simp only [exc] at i ⊢; linarith

theorem excess_atLeast_le₂ {w B : ℝ} (hw : 1 ≤ w) (z₀ : 0 ≤ z) (z₁ : z ≤ 1)
    (h : Pairwise fun a b => Indep (X a) (X b) ∧ Indep (X a) (A b) ∧ Indep (A a) (A b)) (l : ∀ a, A a ≤ X a) (B₀ : 0 ≤ B)
    (b : ∀ a, 1 + w * (rk (X a) - (1 - z) * rk (A a)) ≤ B) (s : Finset σ) (k j) :
    exc (atLeast s X k) (atLeast s A (j + 1)) * w ^ k * z ^ j ≤ B ^ #s := by
  classical
  induction s using Finset.induction generalizing k j with
  | empty => cases k <;> simp [pow_le_one₀ z₀ z₁]
  | insert i s n H =>
    have I {a} (m : a ∈ s) := h (ne_of_mem_of_not_mem m n)
    have e : atLeast (insert i s) X k = atLeast s X k ⊔ atLeast s X (k - 1) ⊓ X i := by
      cases k; exacts [by simp, atLeast_insert_indep n fun _ m => (I m).1]
    have x k : Indep (atLeast s X k) (X i) ∧ Indep (atLeast s X k) (A i) := ⟨.atLeast fun _ m => (I m).1, .atLeast fun _ m => (I m).2.1⟩
    have a k : Indep (atLeast s A k) (X i) ∧ Indep (atLeast s A k) (A i) :=
      ⟨.atLeast fun _ m => (h (ne_of_mem_of_not_mem m n).symm).2.1.symm, .atLeast fun _ m => (I m).2.2⟩
    have H₁ j : exc (atLeast s X (k - 1)) (atLeast s A (j + 1)) * w ^ k * z ^ j ≤ w * B ^ #s := by
      have := exc_nonneg (atLeast s X (k - 1)) (atLeast s A (j + 1))
      grw [← H (k - 1) j, pow_le_pow_right₀ hw (show k ≤ k - 1 + 1 by omega)]; exact le_of_eq (by ring)
    have H₂ : exc (atLeast s X (k - 1)) (atLeast s A j) * w ^ k * z ^ j ≤ w * B ^ #s * z := by
      rcases j with _ | j
      · rw [atLeast_zero, excess_eq_zero₂.2 le_top, zero_mul, zero_mul]; positivity
      · rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (H₁ j) z₀
    rw [e, atLeast_insert_indep n fun _ m => (I m).2.2, card_insert_of_notMem n, pow_succ]
    grw [excess_sup_inf_le_three_terms (l i) (atLeast_antitone _ _ (Nat.sub_le ..)) (atLeast_antitone _ _ j.le_succ) (by simp [x, a])]
    nlinarith [mul_le_mul_of_nonneg_left (H k j) (sub_nonneg.2 (rk_le_one (X i))), mul_le_mul_of_nonneg_left (H₁ j) (sub_nonneg.2 (rk_mono (l i))),
      mul_le_mul_of_nonneg_left H₂ (rk_nonneg (A i)), mul_le_mul_of_nonneg_left (b i) (pow_nonneg B₀ #s), mul_nonneg (pow_nonneg B₀ #s) (rk_nonneg (X i))]

open Real in
theorem exists_wordsWithFewExceptions {δ γ : ℝ} (d : 0 < δ) (g : 0 < γ) : ∃ ρ > 0, ρ ≤ γ * δ ∧ ∀ (L : Lin) [Tensor L] (m k j : ℕ) (X A : Fin m → L.Sub Unit) (α p t : ℝ),
    δ ≤ α → 0 ≤ t → (1 - ρ) * m ≤ k → (∀ a, A a ≤ X a ∧ rk (X a) ≤ α + ρ ∧ p * α ≤ rk (A a)) →
      (Pairwise fun a b => Indep (X a) (X b) ∧ Indep (X a) (A b) ∧ Indep (A a) (A b)) →
        exc (atLeast univ X k) (atLeast univ A (j + 1)) ≤ exp (j * t + m * (2 * γ - (1 - exp (-t)) * p)) * α ^ m := by
  obtain ⟨w, w₀, hw⟩ : ∃ w > 0, 2 ≤ exp w * (γ * δ) := ⟨2 / (γ * δ), by positivity, (div_le_iff₀ (by positivity)).1 (by linarith [add_one_le_exp (2 / (γ * δ))])⟩
  obtain ⟨ρ, r, r₁, r₂⟩ : ∃ ρ > 0, ρ ≤ γ * δ / 2 ∧ ρ ≤ γ / w := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ w₀] at r₂
  refine ⟨ρ, r, by linarith, fun L _ m k j X A α p t a t₀ big h I => ?_⟩
  have z : exp (-t) ≤ 1 := by simpa
  have a₀ := d.trans_le a
  have := excess_atLeast_le₂ (B := exp w * exp (γ - (1 - exp (-t)) * p) * α) (one_le_exp w₀.le) (exp_pos _).le z I (fun a => (h a).1) (by positivity) (fun i => by
    have := sub_nonneg.2 z
    grw [(h i).2.1, ← (h i).2.2, r₁, ← add_one_le_exp (γ - _)]
    nlinarith [mul_le_mul_of_nonneg_left a (mul_pos (exp_pos w) g).le]) univ k j
  rw [mul_assoc, ← le_div_iff₀ (by positivity), mul_pow, mul_div_right_comm] at this
  simp only [← exp_add, ← exp_nat_mul, ← exp_sub, card_univ, Fintype.card_fin] at this
  refine this.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left r₂ m.cast_nonneg]

theorem exists_deviations {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) : ∃ ρ > 0, ∀ (L : Lin) [Tensor L] (m k : ℕ) (X : Fin m → L.Sub Unit) (α : ℝ),
    δ ≤ α → α ≤ 1 → (∀ a, rk (X a) ≤ α + ρ) → (1 - ρ) * m ≤ k →
      ((Pairwise fun a b => Indep (X a) (X b)) → rk (atLeast univ X k) ≤ Real.exp (ε * m) * α ^ m) ∧
      ∀ (A : Fin m → L.Sub Unit) (S : Fin m → Set Site) (θ : ℝ) (j : ℕ), Pairwise (fun a b => Disjoint (S a) (S b)) →
        (∀ a, On (S a) (X a) ∧ On (S a) (A a) ∧ (θ + δ) * α ≤ rk (X a ⊓ A a)) → j ≤ θ * m + 1 →
          exc (atLeast univ X k) (atLeast univ A j) ≤ Real.exp (-(δ ^ 2 / 4) * m) * α ^ m := by
  obtain ⟨γ, g, g'⟩ : ∃ γ > 0, γ ≤ min (ε / 2) (min (δ ^ 2 / 16) (1 / 4)) := ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at g'
  obtain ⟨ρ, r, r', H⟩ := exists_wordsWithFewExceptions d g
  refine ⟨ρ, r, fun L _ m k X α a _ x big => ?_⟩
  have a₀ := d.trans_le a
  refine ⟨fun I => ?_, fun A S θ j D h small => ?_⟩
  · have := H L m k 0 X (fun _ => ⊥) α 0 0 a le_rfl big (by simpa) (by simpa)
    simp [atLeast_one] at this
    grw [this, mul_comm ε]; gcongr; linarith
  rcases j with _ | j
  · rw [atLeast_zero, excess_eq_zero₂.2 le_top]; positivity
  have o a := (On _).inf (h a).1 (h a).2.1
  refine (excess_mono₃ le_rfl (atLeast_mono le_rfl (fun a _ => inf_le_right (a := X a)) _)).trans ((H L m k j X _ α (θ + δ) δ a d.le big
    (fun a => ⟨inf_le_left, x a, (h a).2.2⟩) fun a b n => ⟨On.indep (h a).1 (h b).1 (D n), On.indep (h a).1 (o b) (D n), On.indep (o a) (o b) (D n)⟩).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)))
  have j' : j ≤ θ * m := by simpa using small
  grw [j']
  obtain rfl | n := m.eq_zero_or_pos; · simp
  have p : θ + δ ≤ 5 / 4 := le_of_mul_le_mul_right (by nlinarith [((h ⟨0, n⟩).2.2.trans (rk_mono inf_le_left)).trans (x _)]) a₀
  have lo := Real.add_one_le_exp (-δ)
  have hi : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
    grw [Real.exp_neg, ← Real.quadratic_le_exp_of_nonneg d.le, inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_pos d 4]
  have : θ * δ + 2 * γ - (1 - Real.exp (-δ)) * (θ + δ) ≤ -(δ ^ 2 / 4) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left this m.cast_nonneg]

end SteinbergRankThree.Separation
