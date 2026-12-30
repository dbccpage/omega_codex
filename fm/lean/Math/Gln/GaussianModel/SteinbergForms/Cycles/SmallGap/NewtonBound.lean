import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.CubeHomology
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ThinLeaves
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums

noncomputable section
namespace SteinbergForms.Cycle.Small.Far
open GaussianFoundations Lin.Sub Finset
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {n I : Type} [Finite n] [DecidableEq I] {A A' X X' : ℕ → Ω.Sub n} {d : ℕ → Ω.Map n n} {a D : ℕ} {ε : ℝ}

def homology (d : ℕ → Ω.Map n n) (A X : ℕ → Ω.Sub n) (a : ℕ) : ℝ := exc (A a ⊓ (d a).preimage (X (a - 1))) (X a ⊔ (d (a + 1)).image (A (a + 1)))

def Keeps (d : ℕ → Ω.Map n n) (A : ℕ → Ω.Sub n) : Prop := ∀ ⦃a x⦄, x ∈ A a → d a x ∈ A (a - 1)

theorem Keeps.sup (h : Keeps d A) (k : Keeps d X) : Keeps d fun a => A a ⊔ X a := fun _ _ m =>
  have ⟨_, y, z⟩ := mem_sup_iff.1 m; mem_sup_iff.2 ⟨_, k y, by simpa using h z⟩

structure IsComplex (d : ℕ → Ω.Map n n) (A X : ℕ → Ω.Sub n) : Prop where
  top : Keeps d A
  rel : Keeps d X
  square : ∀ {a x}, x ∈ A (a + 1) → d a (d (a + 1) x) ∈ X (a - 1)

namespace IsComplex
variable (h : IsComplex d A X)
include h

theorem sup (k : Keeps d A') : IsComplex d A fun a => X a ⊔ A' a := ⟨h.top, Keeps.sup h.rel k, fun m => inl (h.square m)⟩

omit [Tensor Ω] [Complete Ω] in
theorem image (a) : (d a).image (A a) ≤ A (a - 1) := image_le_iff.2 fun _ m => mem_preimage.2 (h.top m)

theorem eq : homology d A X a = exc (A a) (X a) - exc ((d a).image (A a)) (X (a - 1)) - exc ((d (a + 1)).image (A (a + 1))) (X a) := by
  have l : X a ⊔ (d (a + 1)).image (A (a + 1)) ≤ (d a).preimage (X (a - 1)) :=
    sup_le (fun _ m => mem_preimage.2 (h.rel m)) (image_le_iff.2 fun _ m => mem_preimage.2 (mem_preimage.2 (h.square m)))
  have k : _ ≤ A a := h.image (a + 1)
  have e := (d a).rk_exact (A a ⊓ (d a).preimage (X (a - 1)))
  rw [inf_assoc, inf_eq_right.2 ((d a).preimage_mono bot_le), (d a).image_inf_preimage] at e
  have f := rk_sup_add_inf ((d (a + 1)).image (A (a + 1))) (X a ⊓ A a)
  rw [← sup_inf_assoc_of_le _ k, inf_comm (X a), ← inf_assoc, inf_eq_left.2 k, sup_comm, inf_comm _ (A a)] at f
  simp only [homology, excess_eq_rank_sub_rank_inf₂]; rw [inf_assoc, inf_eq_right.2 l]; linarith [(d a).rk_exact (A a)]

theorem inf : homology d A (fun a => A a ⊓ X a) a = homology d A X a := by
  have e : A a ⊓ (d a).preimage (A (a - 1) ⊓ X (a - 1)) = A a ⊓ (d a).preimage (X (a - 1)) := by ext; have := @h.top a; simp +contextual [this]
  rw [homology, homology, e, inf_sup_assoc_of_le (x := A a) _ (h.image (a + 1)), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, inf_assoc]

theorem near (k : IsComplex d A X') (l : ∀ a, X a ≤ X' a) (r : ∀ a, exc (A a ⊓ X' a) (X a) ≤ ε) : homology d A X' a ≤ homology d A X a + 2 * ε := by
  rw [h.eq, k.eq]
  linarith [excess_mono₃ (le_refl (A a)) (l a), r a, r (a - 1), Minors.Modules.excess_le_add_inf₂ (h.image a) (X' (a - 1)) (X (a - 1)),
    Minors.Modules.excess_le_add_inf₂ (n := A a) (h.image (a + 1)) (X' a) (X a)]

theorem middle (l : ∀ a, A' a ≤ A a) : homology d A X a ≤ homology d A' X a + homology d A (fun a => X a ⊔ A' a) a := by
  refine quotRank_le_add_of_exact 1 1 (fun _ m => sup_le_sup_left ((d _).image_mono (l _)) (X a) m) (fun x m => ⟨m.1, mem_preimage.2 (inl (mem_preimage.1 m.2))⟩) fun x m e => ?_
  obtain ⟨y, i, e⟩ := mem_sup_image.1 e; obtain ⟨z, j, e⟩ := mem_sup_iff.1 e
  exact ⟨z, ⟨j, mem_preimage.2 (by simpa using sub_mem (sub_mem (mem_preimage.1 m.2) (h.square i)) (h.rel e))⟩, mem_sup_image.2 ⟨y, i, by rwa [sub_right_comm]⟩⟩

theorem right (l : ∀ a, A' a ≤ A a) : homology d A (fun a => X a ⊔ A' a) (a + 1) ≤ homology d A X (a + 1) + homology d A' X a := by
  refine (quotRank_le_add_of_exact (Z'' := X a ⊔ A' a ⊓ (d a).preimage (X (a - 1))) 1 (d (a + 1)) (fun _ m => sup_le_sup_right (le_sup_left (a := X _)) _ m) (fun x m => ?_)
    fun x m e => ?_).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans_eq (by rw [excess_eq_zero₂.2 le_sup_left, zero_add]; rfl)))
  · obtain ⟨z, j, e⟩ := mem_sup_iff.1 (mem_preimage.1 m.2)
    exact mem_sup_iff.2 ⟨z, ⟨j, mem_preimage.2 (by simpa using sub_mem (h.square m.1) (h.rel e))⟩, e⟩
  · obtain ⟨y, i, e⟩ := mem_sup_image.1 e
    exact ⟨x - y, Lin.Sub.mem_inf.2 ⟨sub_mem m.1 (l _ i), mem_preimage.2 (by simpa)⟩, inl (inr (by simpa))⟩

end IsComplex

theorem newton {A B : ℕ → Finset I → Ω.Sub n} (mono : ∀ a, Monotone (A a) ∧ Monotone (B a)) (h : ∀ s, IsComplex d (A · s) (B · s)) (pos : 0 ≤ ε)
    (regular : ∀ a s t c, t ⊆ s → c ∉ s → exc (A a s ⊓ Split.cut (A a) (B a) (insert c s) t) (Split.cut (A a) (B a) s t) ≤ ε)
    (onto : ∀ a s t, t ⊆ s → #t = D + 1 → exc (A a s) (Split.cut (A a) (B a) s t) ≤ ε)
    (low : ∀ s, #s ≤ D → ∀ k ≤ D, homology d (A · s) (B · s) (a + k) ≤ ε) (s) : homology d (A · s) (B · s) (a + D) ≤ 4 ^ (D + #s) * ε := by
  let face (s t) := homology d (A · s) fun a => Split.cut (A a) (B a) s t
  have one (k : ℕ) : ε ≤ 4 ^ k * ε := le_mul_of_one_le_left pos (one_le_pow₀ (by simp))
  have acts {s u} (l : s ⊆ u) (t) : IsComplex d (A · s) fun a => Split.cut (A a) (B a) u t := by
    refine IsComplex.sup ⟨(h s).top, (h u).rel, fun m => (mono _).2 l ((h s).square m)⟩ ?_
    induction t using Finset.induction with
    | empty => simp [Keeps]
    | insert c t _ i => simp only [sup_insert]; exact Keeps.sup (A := (A · (u.erase c))) (h (u.erase c)).top i
  have long {s t c} (l : t ⊆ s) (k : c ∉ s) (b) : face (insert c s) t b ≤ face s t b + 2 * ε + face (insert c s) (insert c t) b ∧
      face (insert c s) (insert c t) (b + 1) ≤ face (insert c s) t (b + 1) + (face s t b + 2 * ε) := by
    have u := subset_insert c s
    have near := (acts le_rfl t).near (a := b) (acts u t) (fun a => sup_le_sup ((mono a).2 u) (sup_mono_fun fun _ _ => (mono a).1 (erase_subset_erase _ u)))
      fun a => regular a s t c l k
    have e a : Split.cut (A a) (B a) (insert c s) (insert c t) = Split.cut (A a) (B a) (insert c s) t ⊔ A a s := by
      simp only [Split.cut, sup_insert, erase_insert k]; ac_rfl
    simp only [face, e]; grw [← near]
    exact ⟨(acts le_rfl t).middle fun a => (mono a).1 u, (acts le_rfl t).right fun a => (mono a).1 u⟩
  have first (t) : ∀ s, t ⊆ s → #s ≤ D → ∀ k ≤ D, #t ≤ k → face s t (a + k) ≤ 4 ^ #t * ε := by
    induction t using Finset.induction with
    | empty => simpa [face, Split.cut] using low
    | insert c t o i =>
      intro s l u k x y
      obtain ⟨s, m, rfl⟩ : ∃ u, c ∉ u ∧ insert c u = s := ⟨_, notMem_erase c s, insert_erase (l (by simp))⟩
      rw [card_insert_of_notMem o] at y ⊢
      obtain _ | k := k; omega
      have sub : t ⊆ s := (subset_insert_iff_of_notMem o).1 ((subset_insert ..).trans l)
      have := i _ (sub.trans (subset_insert c s)) u _ x (by omega)
      rw [← add_assoc] at this ⊢; rw [pow_succ]
      linarith [(long sub m (a + k)).2, i s sub ((card_mono (subset_insert ..)).trans u) k (by omega) (by omega), one #t]
  have second : ∀ t, Disjoint s t → #t ≤ D + 1 → face (s ∪ t) t (a + D) ≤ 4 ^ (D + #s) * ε := by
    have last (s t) (e : #t = D + 1) (k : ℕ) : face (s ∪ t) t (a + D) ≤ 4 ^ k * ε :=
      (excess_mono₃ inf_le_left le_sup_left).trans ((onto _ _ t subset_union_right e).trans (one _))
    induction s using Finset.induction with
    | empty => exact fun t _ l => l.eq_or_lt.elim (last _ t · _) fun l => (first t _ (by simp) (by simp; omega) D le_rfl (by omega)).trans (by gcongr <;> simp; omega)
    | insert c s m i =>
    refine fun t o l => l.eq_or_lt.elim (last _ t · _) fun l => ?_
    rw [disjoint_insert_left] at o
    have x := i (insert c t) (by simp [m, o]) ((card_insert_le ..).trans l)
    rw [union_insert] at x; rw [insert_union, card_insert_of_notMem m, ← add_assoc, pow_succ]
    linarith [(long (c := c) (subset_union_right (s₁ := s) (s₂ := t)) (by simp [m, o]) (a + D)).1, i t o.2 l.le, one (D + #s)]
  simpa [face, Split.cut] using second ∅

end SteinbergForms.Cycle.Small.Far
