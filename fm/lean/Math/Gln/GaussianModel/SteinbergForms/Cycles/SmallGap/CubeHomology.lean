import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.Cone

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations Lin.Sub Finset
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {n I : Type} [Finite n] [DecidableEq I] {T : Finset I → Ω.Sub n} {A A' N : Ω.Sub n} {X X' B : ℕ → Ω.Sub n}
  {d : ℕ → Ω.Map n n} {s t P : Finset I} {c : I} {a D : ℕ} {x y : n → Ω.M} {η : ℝ}
set_option linter.unusedSectionVars false

theorem inl (h : x ∈ A) : x ∈ A ⊔ N := le_sup_left (a := A) h
theorem inr (h : x ∈ N) : x ∈ A ⊔ N := le_sup_right (a := A) h
theorem mem_sup_iff : x ∈ A ⊔ N ↔ ∃ y ∈ N, x - y ∈ A := by simpa using mem_sup_image (f := (1 : Ω.Map n n)) (X := N) (R := A) (y := x)

def cut (T : Finset I → Ω.Sub n) (s t : Finset I) : Ω.Sub n := t.sup fun i => T (s.erase i)

theorem cut_insert : cut T s (insert c t) = cut T s t ⊔ T (s.erase c) := by rw [cut, sup_insert, sup_comm, cut]
theorem cut_mono (m : Monotone T) (l : P ⊆ s) : cut T P t ≤ cut T s t := sup_mono_fun fun _ _ => m (erase_subset_erase _ l)
theorem cut_le (m : Monotone T) : cut T s t ≤ T s := Finset.sup_le fun _ _ => m (erase_subset ..)

theorem apply_cut {f : Ω.Map n n} {s'} (h : ∀ i ∈ t, ∀ x ∈ T (s.erase i), f x ∈ T (Finset.erase s' i)) (m : x ∈ cut T s t) : f x ∈ cut T s' t :=
  mem_preimage.1 (Finset.sup_le (a := f.preimage _) (fun i k x m => mem_preimage.2 (le_sup (f := fun i => T (s'.erase i)) k (h i k x m))) m)

def Injects (T : Finset I → Ω.Sub n) (N : Ω.Sub n) (s t : Finset I) (c : I) : Prop := T s ⊓ (N ⊔ cut T (insert c s) t) ≤ N ⊔ cut T s t

structure IsCube (T : Finset I → Ω.Sub n) (D : ℕ) : Prop where
  mono : Monotone T
  injects : ∀ {s t c}, t ⊆ s → c ∉ s → T s ⊓ cut T (insert c s) t ≤ cut T s t
  onto : ∀ {s t}, t ⊆ s → D < #t → T s ≤ cut T s t

structure Lifts (T : Finset I → Ω.Sub n) (N A : Ω.Sub n) (c : I) (q : Ω.Map n n) : Prop where
  mem : ∀ {s x}, c ∉ s → x ∈ T s → q x ∈ T (insert c s)
  sub : ∀ {s x}, c ∉ s → x ∈ T s → x - q x ∈ N
  kills : ∀ {s x}, c ∉ s → x ∈ T s → x ∈ N → q x ∈ A

theorem Lifts.cut {q} (h : Lifts T N A c q) (l : t ⊆ s) (k : c ∉ s) : x ∈ cut T s t → q x ∈ cut T (insert c s) t :=
  apply_cut fun i m x z => by rw [erase_insert_of_ne (by grind)]; exact h.mem (by grind) z

namespace IsCube
variable (h : IsCube T D) {q : I → Ω.Map n n} (p : ∀ i ∈ P, Lifts T N ⊥ i (q i)) (big : D < #P) (l : P ⊆ s)
include h p big l

theorem mem_of_lift {f} (z : Lifts T N ⊥ c f) (k : c ∉ s) (j : t ⊆ s) (m : x ∈ T s) (e : f x ∈ cut T (insert c s) t) :
    x ∈ (P.sup fun i => (1 - q i).image (T (s.erase i))) ⊔ cut T s t := by
  have le : (P.sup fun i => (1 - q i).image (T (s.erase i))) ≤ T s ⊓ N := Finset.sup_le fun i m => image_le_iff.2 fun x z => mem_preimage.2 <|
    Lin.Sub.mem_inf.2 ⟨sub_mem (h.mono (erase_subset ..) z) (insert_erase (l m) ▸ (p i m).mem (notMem_erase _ _) z), (p i m).sub (notMem_erase _ _) z⟩
  induction u : #(P \ t) generalizing t x with
  | zero => exact inr (h.onto j (big.trans_le (card_le_card (by simpa using u))) m)
  | succ r ind =>
    obtain ⟨i, v⟩ := card_pos.1 (r.succ_pos.trans_eq u.symm); obtain ⟨iP, it⟩ := mem_sdiff.1 v
    have := ind (insert_subset (l iP) j) m (cut_insert (T := T) ▸ inl e) (by rw [sdiff_insert, card_erase_of_mem v, u]; rfl)
    rw [cut_insert, ← sup_assoc] at this
    obtain ⟨y, my, w⟩ := mem_sup_iff.1 this; obtain ⟨b, mb, g⟩ := mem_sup_iff.1 w
    have j' : t ⊆ s.erase i := subset_erase.2 ⟨j, it⟩
    have k' : c ∉ s.erase i := by grind
    have i' : i ∉ insert c (s.erase i) := by grind
    have a₁ : f y ∈ cut T (insert c (s.erase i)) t := h.injects (j'.trans (subset_insert ..)) i' ⟨z.mem k' my, by
      rw [insert_comm, insert_erase (l iP)]; have := Lin.Sub.mem_bot.1 (z.kills k (le g).1 (le g).2)
      rw [map_sub, map_sub, sub_right_comm, sub_eq_zero] at this; rw [← this]; exact (sub_mem e (z.cut j k mb) : _ ∈ cut T _ t)⟩
    have a₂ := Lin.Sub.mem_bot.1 ((p i iP).kills i' (sub_mem (h.mono (subset_insert ..) my) (z.mem k' my)) (z.sub k' my))
    have a₃ := (p i iP).cut (j'.trans (subset_insert ..)) i' a₁
    rw [map_sub, sub_eq_zero] at a₂; rw [← a₂, insert_comm, insert_erase (l iP)] at a₃
    rw [← sub_add_cancel x y]
    exact add_mem w (mem_sup_iff.2 ⟨_, h.injects j k ⟨insert_erase (l iP) ▸ (p i iP).mem (notMem_erase _ _) my, a₃⟩,
      le_sup (f := fun i => (1 - q i).image (T (s.erase i))) iP (mem_image.2 ⟨y, my, rfl⟩)⟩)

theorem injects_quotient {o f} (z : Lifts T N ⊥ o f) (k : o ∉ insert c s) (j : t ⊆ s) (i : c ∉ s) : Injects T N s t c := by
  rintro x ⟨m, e⟩; obtain ⟨y, my, e⟩ := mem_sup_iff.1 e
  have := Lin.Sub.mem_bot.1 (z.kills k (sub_mem (h.mono (subset_insert ..) m) (cut_le h.mono my)) e)
  rw [map_sub, sub_eq_zero] at this
  refine sup_le_sup_right (Finset.sup_le fun i m => image_le_iff.2 fun x z => mem_preimage.2 ((p i m).sub (notMem_erase _ _) z)) (cut T s t)
    (h.mem_of_lift p big l z (by grind) j m (h.injects (c := c) (j.trans (subset_insert ..)) (by grind) ⟨z.mem (by grind) m, ?_⟩))
  rw [insert_comm]; exact this ▸ z.cut (j.trans (subset_insert ..)) k my

end IsCube

def hom (d : ℕ → Ω.Map n n) (A : Ω.Sub n) (X : ℕ → Ω.Sub n) (a : ℕ) : ℝ := exc (A ⊓ (d a).preimage (X (a - 1))) (X a ⊔ (d (a + 1)).image A)

structure Acts (d : ℕ → Ω.Map n n) (A : Ω.Sub n) (X : ℕ → Ω.Sub n) : Prop where
  top : ∀ {a x}, x ∈ A → d a x ∈ A
  rel : ∀ {a x}, x ∈ X a → d a x ∈ X (a - 1)
  square : ∀ {a x}, x ∈ A → d (a - 1) (d a x) ∈ X (a - 1 - 1)

theorem hom_nonneg : 0 ≤ hom d A X a := exc_nonneg ..

namespace Acts
variable (h : Acts d A X)
include h

theorem sup (k : ∀ {a x}, x ∈ N → d a x ∈ N) : Acts d A (X · ⊔ N) :=
  ⟨h.top, fun m => have ⟨y, i, j⟩ := mem_sup_iff.1 m; mem_sup_iff.2 ⟨_, k i, by simpa using h.rel j⟩, fun m => inl (h.square m)⟩

theorem hom_eq : hom d A X a = exc A (X a) - exc ((d a).image A) (X (a - 1)) - exc ((d (a + 1)).image A) (X a) := by
  have l : X a ⊔ (d (a + 1)).image A ≤ (d a).preimage (X (a - 1)) :=
    sup_le (fun _ m => mem_preimage.2 (h.rel m)) (image_le_iff.2 fun _ m => mem_preimage.2 (mem_preimage.2 (h.square (a := a + 1) m)))
  have k : (d (a + 1)).image A ≤ A := image_le_iff.2 fun _ m => mem_preimage.2 (h.top m)
  have e := (d a).rk_exact (A ⊓ (d a).preimage (X (a - 1)))
  rw [inf_assoc, inf_eq_right.2 ((d a).preimage_mono bot_le), (d a).image_inf_preimage] at e
  have f := rk_sup_add_inf ((d (a + 1)).image A) (X a ⊓ A)
  rw [← sup_inf_assoc_of_le _ k, inf_comm (X a), ← inf_assoc, inf_eq_left.2 k, sup_comm, inf_comm _ A] at f
  simp only [hom, excess_eq_rank_sub_rank_inf₂]; rw [inf_assoc, inf_eq_right.2 l]; linarith [(d a).rk_exact A]

theorem congr (k : Acts d A X') (l : ∀ a, X a ≤ X' a) (r : ∀ a, A ⊓ X' a ≤ X a) : hom d A X' a = hom d A X a := by
  have e {Z} (z : Z ≤ A) (a) : exc Z (X' a) = exc Z (X a) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ z).trans (r a))) (inf_le_inf_left Z (l a))]
  simp only [h.hom_eq, k.hom_eq, e le_rfl, e (image_le_iff.2 fun _ m => mem_preimage.2 (h.top m))]

variable (k : Acts d A' X) (l : A' ≤ A)
include k l

theorem middle : hom d A X a ≤ hom d A' X a + hom d A (X · ⊔ A') a := by
  refine quotRank_le_add_of_exact 1 1 (fun _ m => sup_le_sup_left ((d _).image_mono l) (X a) m) (fun x m => ⟨m.1, mem_preimage.2 (inl (mem_preimage.1 m.2))⟩) fun x m e => ?_
  obtain ⟨y, i, e⟩ := mem_sup_image.1 e; obtain ⟨z, j, e⟩ := mem_sup_iff.1 e
  exact ⟨z, ⟨j, mem_preimage.2 (by simpa using sub_mem (sub_mem (mem_preimage.1 m.2) (h.square (a := a + 1) i)) (h.rel e))⟩,
    mem_sup_image.2 ⟨y, i, by rwa [sub_right_comm]⟩⟩

theorem right : hom d A (X · ⊔ A') (a + 1) ≤ hom d A X (a + 1) + hom d A' X a := by
  refine (quotRank_le_add_of_exact (Z'' := X a ⊔ A' ⊓ (d a).preimage (X (a - 1))) 1 (d (a + 1)) (fun _ m => sup_le_sup_right (le_sup_left (a := X _)) _ m) (fun x m => ?_)
    fun x m e => ?_).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans_eq (by rw [excess_eq_zero₂.2 le_sup_left, zero_add]; rfl)))
  · obtain ⟨z, j, e⟩ := mem_sup_iff.1 (mem_preimage.1 m.2)
    exact mem_sup_iff.2 ⟨z, ⟨j, mem_preimage.2 (by simpa using sub_mem (h.square (a := a + 1) m.1) (h.rel e))⟩, e⟩
  · obtain ⟨y, i, e⟩ := mem_sup_image.1 e
    exact ⟨x - y, Lin.Sub.mem_inf.2 ⟨sub_mem m.1 (l i), mem_preimage.2 (by simpa)⟩, inl (inr (by simpa))⟩

theorem left {q : Ω.Map n n} (b : ∀ a, B a ≤ X a) (i : ∀ x ∈ A', q x ∈ A ∧ (∀ a, d a (q x) = q (d a x)) ∧ ∀ a, x - q x ∈ X a ∧ (x ∈ X a → q x ∈ B a)) :
    hom d A' X a ≤ hom d A (X · ⊔ A') (a + 1) + hom d A B a := by
  refine quotRank_le_add_of_exact (d (a + 1)) q (fun x e => ?_)
    (fun x m => ⟨(i x m.1).1, mem_preimage.2 ((i x m.1).2.1 a ▸ ((i _ (k.top m.1)).2.2 _).2 (mem_preimage.1 m.2))⟩) fun x m e => ?_ <;>
    obtain ⟨y, j, e⟩ := mem_sup_image.1 e
  · obtain ⟨z, m, e⟩ := mem_sup_iff.1 e
    exact mem_sup_image.2 ⟨z, m, by convert add_mem (h.rel e) (h.square (a := a + 2) j) using 1 <;> simp; abel⟩
  have z : x - d (a + 1) y ∈ X a := by simpa using add_mem ((i x m.1).2.2 a).1 (b a e)
  exact ⟨y, ⟨j, mem_preimage.2 (mem_sup_iff.2 ⟨x, m.1, by simpa using neg_mem z⟩)⟩, inl z⟩

end Acts

variable (m : Monotone T) (h : ∀ s, Acts d (T s) X)

abbrev face (d : ℕ → Ω.Map n n) (T : Finset I → Ω.Sub n) (X : ℕ → Ω.Sub n) (s t : Finset I) : ℕ → ℝ := hom d (T s) (X · ⊔ cut T s t)

theorem face_empty : face d T X s ∅ = hom d (T s) X := by simp [face, cut]

include h in
theorem acts_cut (s s' t) : Acts d (T s) (X · ⊔ cut T s' t) := (h s).sup (apply_cut fun _ _ _ => (h _).top)

include m h

theorem le_face (r : Injects T (X (a - 1)) s t c) : hom d (T s) (X · ⊔ cut T (insert c s) t) a ≤ face d T X s t a :=
  excess_mono₃ (fun _ k => ⟨k.1, Lin.Map.mem_preimage.2 (r ⟨(h s).top k.1, Lin.Map.mem_preimage.1 k.2⟩)⟩) (sup_le_sup_right (sup_le_sup_left (cut_mono m (subset_insert ..)) _) _)

omit m h in
theorem face_insert (k : c ∉ s) : face d T X (insert c s) (insert c t) = hom d (T (insert c s)) (X · ⊔ cut T (insert c s) t ⊔ T s) := by
  simp only [face, cut_insert, erase_insert k, sup_assoc]

variable {o : I}

theorem face_le (r : ∀ b ≤ a - 1, ∀ s t c, P ⊆ s → o ∉ insert c s → t ⊆ s → c ∉ s → Injects T (X b) s t c)
    (z : ∀ s, T s ≤ X 0) (l : P ⊆ s) (k : o ∉ s) (j : t ⊆ s \ P) (b : ∀ u, s \ t ⊆ u → u ⊆ s → ∀ i ≤ #t, i + #u = #s → hom d (T u) X (a - i) ≤ η) :
    face d T X s t a ≤ 2 ^ #t * η := by
  have pos := hom_nonneg.trans (b s sdiff_subset le_rfl 0 (by simp) (by simp))
  induction t using Finset.induction generalizing s a with
  | empty => simpa [face_empty] using b s (by simp) le_rfl 0
  | insert c t e ind =>
    obtain _ | a := a
    · exact (excess_eq_zero₂.2 (inf_le_of_left_le (le_sup_of_le_left (le_sup_of_le_left (z s))))).trans_le (by positivity)
    obtain ⟨cs, cP⟩ := mem_sdiff.1 (j (mem_insert_self ..)); replace j := (subset_insert ..).trans j
    obtain ⟨s, i, rfl⟩ : ∃ u, c ∉ u ∧ insert c u = s := ⟨_, notMem_erase _ _, insert_erase cs⟩
    rw [card_insert_of_notMem e] at b ⊢; rw [face_insert i]
    refine ((acts_cut h ..).right (acts_cut h ..) (m (subset_insert ..))).trans ?_
    rw [pow_succ]
    linarith [le_face (a := a) m h (r _ (by omega) s t c (by grind) k (by grind) i), ind (a := a + 1) r l k (by grind) fun u p q i v => b u (by grind) q i (by omega),
      ind (s := s) (a := a) (fun b _ => r b (by omega)) (by grind) (by grind) (by grind) fun u p q r v e => by
        simpa using b u (by grind) (by grind) (r + 1) (by omega) (by rw [card_insert_of_notMem i]; omega)]

theorem hom_le_of_onto (r : ∀ b ≤ a - 1, ∀ s t c, P ⊆ s → o ∉ insert c s → t ⊆ s → c ∉ s → Injects T (X b) s t c)
    (z : ∀ s, T s ≤ X 0) (l : P ⊆ s) (k : o ∉ s) (e : T s ≤ cut T s (s \ P)) (pos : 0 ≤ η)
    (b : ∀ u, P ⊆ u → u ⊂ s → ∀ i, i + #u + 1 = #s → hom d (T u) X (a - i) ≤ η) : hom d (T s) X a ≤ #(s \ P) * (2 ^ #(s \ P) * η) := by
  suffices ∀ t ⊆ s \ P, hom d (T s) X a ≤ face d T X s t a + #t * (2 ^ #(s \ P) * η) from
    (this _ le_rfl).trans_eq (by rw [face, hom, excess_eq_zero₂.2 (inf_le_of_left_le (le_sup_of_le_left (le_sup_of_le_right e))), zero_add])
  intro t j
  induction t using Finset.induction with
  | empty => simp [face_empty]
  | insert c t i ind =>
    have c' : insert c (s.erase c) = s := insert_erase (by grind)
    have a₁ := (acts_cut h s s t).middle (a := a) (acts_cut h (s.erase c) s t) (m (erase_subset ..))
    have a₂ := le_face (a := a) m h (r _ le_rfl (s.erase c) t c (by grind) (by grind) (by grind) (notMem_erase _ _))
    have a₃ := (face_le (a := a) (s := s.erase c) (t := t) m h r z (by grind) (by grind) (by grind) fun u p q i _ e =>
      b u (by grind) (q.trans_ssubset (erase_ssubset (by grind))) i (e ▸ card_erase_add_one (by grind))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_le_card ((subset_insert ..).trans j))) pos)
    have a₄ := face_insert (d := d) (T := T) (X := X) (t := t) (notMem_erase c s)
    rw [c'] at a₂ a₄; rw [a₄, card_insert_of_notMem i]; push_cast; linarith [ind ((subset_insert ..).trans j)]

variable (r : ∀ a s t c, P ⊆ s → o ∉ insert c s → t ⊆ s → c ∉ s → Injects T (X a) s t c)
include r

theorem face_le_of_lifts {q : I → Ω.Map n n} (le : ∀ a, B a ≤ X a) (u : Finset I) (l : P ⊆ s) (k : o ∉ s ∪ u) (j : t ⊆ s) (off : Disjoint s u)
    (e : T (s ∪ u) ≤ cut T (s ∪ u) (t ∪ u)) (z : ∀ c ∈ u, (∀ a, Lifts T (X a) (B a) c (q c)) ∧ ∀ s x, c ∉ s → x ∈ T s → ∀ a, d a (q c x) = q c (d a x))
    (b : ∀ v ⊆ u, ∀ c ∈ u \ v, face d T B (insert c (s ∪ v)) (t ∪ v) (a + #v) ≤ η) : face d T X s t a ≤ #u * η := by
  induction u using Finset.induction generalizing s t a with
  | empty => rw [face, hom, excess_eq_zero₂.2 (inf_le_of_left_le (le_sup_of_le_left (le_sup_of_le_right (by simpa using e))))]; simp
  | insert c u i ind =>
    obtain ⟨cs, off⟩ := disjoint_insert_right.1 off; obtain ⟨⟨w, comm⟩, z⟩ := (forall_mem_insert ..).1 z
    have a₁ := (acts_cut h (insert c s) (insert c s) t).left (a := a) (q := q c) (B := (B · ⊔ cut T (insert c s) t)) (acts_cut h s ..) (m (subset_insert ..))
      (fun a => sup_le_sup_right (le a) _) fun x v => ⟨(w 0).mem cs v, comm s x cs v, fun a => ⟨inl ((w a).sub cs v), fun p =>
        have ⟨y, f, g⟩ := mem_sup_iff.1 (r a s t c l (by grind) j cs ⟨v, p⟩)
        mem_sup_iff.2 ⟨_, (w a).cut j cs f, by simpa using (w a).kills cs (sub_mem v (cut_le m f)) g⟩⟩⟩
    rw [(acts_cut h s s t).congr (acts_cut h s (insert c s) t) (fun _ => sup_le_sup_left (cut_mono m (subset_insert ..)) _) (r · _ _ _ l (by grind) j cs),
      ← face_insert cs] at a₁
    have a₂ := ind (s := insert c s) (t := insert c t) (a := a + 1) (by grind) (by grind) (by grind) (disjoint_insert_left.2 ⟨i, off⟩) (by simpa using e) z
      fun v p x y => by simpa [card_insert_of_notMem (show c ∉ v by grind), add_right_comm a 1, ← add_assoc] using b (insert c v) (by grind) x (by grind)
    have a₃ : face d T B (insert c s) t a ≤ η := by simpa using b ∅ (by simp) c (by simp)
    rw [card_insert_of_notMem i]; push_cast; linarith

theorem hom_le_of_lifts {q : I → Ω.Map n n} {u} (k : ∀ s, Acts d (T s) B) (r' : ∀ a s t c, P ⊆ s → o ∉ insert c s → t ⊆ s → c ∉ s → Injects T (B a) s t c)
    (zero : ∀ s, T s ≤ B 0) (le : ∀ a, B a ≤ X a) (out : o ∉ P ∪ u) (off : Disjoint P u) (e : T (P ∪ u) ≤ cut T (P ∪ u) u) (pos : 0 ≤ η)
    (z : ∀ c, (∀ a, Lifts T (X a) (B a) c (q c)) ∧ ∀ s x, c ∉ s → x ∈ T s → ∀ a, d a (q c x) = q c (d a x))
    (b : ∀ t, P ⊆ t → #(t \ P) ≤ #u → ∀ j ∈ Set.Ico a (a + #u), hom d (T t) B j ≤ η) : hom d (T P) X a ≤ #u * (2 ^ #u * η) := by
  rw [← face_empty]
  refine face_le_of_lifts m h r le u le_rfl out P.empty_subset off (by simpa) (fun c _ => z c) fun v i c j => ?_
  clear z e le r h
  have lt : #v < #u := card_lt_card ⟨i, by grind⟩
  have := disjoint_left.1 off
  exact (face_le m k (fun b _ => r' b) zero (by grind) (by grind) (by grind) fun t lo hi k le _ => b t (by grind) (card_le_card (by grind)) _ (by simp at le ⊢; omega)).trans
    (by gcongr <;> simp [i])

end SteinbergForms.Cycle.Small
