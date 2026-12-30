import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.FlandersNumber

namespace FormsAsCovers.Summit.Products
open Row Finset

variable {L L' L'' : Type*} [Row L] [Row L'] [Row L''] {w : Weight} {A X : L} {S : L → L'} {e ζ μ t : ℝ} {k : ℕ}

def CoversAt (S : L → L') (A X : L) (k : ℕ) (ζ : ℝ) : Prop := ∃ Y, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ ζ ∧
  ∀ ⦃w e⦄, Low w A X e → ∃ C, S Y ≤ C ∧ C ≤ S X ∧ Low w (S A) C (k * e)

theorem IsGeneral.coversAt (s : IsGeneral S) (l : A ≤ X) (size : len (S X) - len (S A) < k * ζ) : CoversAt S A X k ζ := by
  by_contra bad
  suffices ∀ i ≤ k, ∃ Z, S A ≤ Z ∧ Z ≤ S X ∧ len (S A) + i * ζ ≤ len Z ∧ ∀ ⦃w e⦄, Low w A X e → Low w (S A) Z (i * e) by
    obtain ⟨Z, -, b, c, -⟩ := this k le_rfl
    linarith [len_mono b]
  intro i
  induction i with
  | zero => exact fun _ => ⟨S A, le_rfl, s.mono l, by simp, fun _ _ _ => by simpa using Low.of_le le_rfl⟩
  | succ i ih =>
    intro lt
    obtain ⟨Z, a, b, long, low⟩ := ih (by omega)
    obtain ⟨f, le, gen⟩ := s.general X Z
    have next ⦃w e⦄ (h : Low w A X e) : Low w (S A) (f.map X ⊔ Z) ((i + 1 : ℕ) * e) := ((h.map f (le A)).sup (low h)).mono le_rfl (by push_cast; linarith)
    exact ⟨_, a.trans le_sup_right, sup_le (le X) b, not_lt.1 fun short => bad ⟨_, le_inf l (f.gc.le_u ((le A).trans a)), inf_le_left,
      by push_cast at short; linarith [f.len_eq X Z], fun w e h => ⟨_, le_sup_left, sup_le (s.mono inf_le_left) (sup_le (le X) b),
        (((Close.refl _).low gen).1 (next h)).mono le_rfl (mul_le_mul_of_nonneg_right (mod_cast lt) h.nonneg)⟩⟩, next⟩

theorem CoversAt.comp {S : L' → L''} {Γ : L → L'} (c : CoversAt S (Γ A) (Γ X) k ζ) (l : A ≤ X) (mono : Monotone S) {n : ℕ} (f : Fin (n + 1) → Map L L')
    (h : ∀ X Y, Γ X ≤ Y ↔ ∀ i, (f i).map X ≤ Y) : CoversAt (S ∘ Γ) A X (k * (n + 1)) ((n + 1) * ζ) := by
  have le X := (h X _).1 le_rfl
  obtain ⟨Z, a, b, near, cover⟩ := c
  have key (s : Finset (Fin (n + 1))) : ∃ Y C, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ #s * ζ ∧ C ≤ Γ X ∧ (∀ i ∈ s, (f i).map Y ≤ Z ∧ (f i).map X ≤ C) ∧
      ∀ ⦃w e⦄, Low w A X e → Low w (Γ A) C (#s * e) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨X, Γ A, l, le_rfl, by simp, a.trans b, by simp, fun _ _ _ => by simpa using Low.of_le le_rfl⟩
    | cons i s _ ih =>
      obtain ⟨Y, C, p, q, r, t, u, v⟩ := ih
      rw [card_cons]; push_cast
      refine ⟨Y ⊓ (f i).comap Z, (f i).map X ⊔ C, le_inf p ((f i).gc.le_u ((le A i).trans a)), inf_le_left.trans q, ?_, sup_le (le X i) t,
        (forall_mem_cons ..).2 ⟨⟨(f i).gc.l_le inf_le_right, le_sup_left⟩, fun j m => ⟨((f j).mono inf_le_left).trans (u j m).1, (u j m).2.trans le_sup_right⟩⟩,
        fun w e k => ((k.map _ (le A i)).sup (v k)).mono le_rfl (by linarith)⟩
      linarith [(f i).len_eq Y Z, len_mono (sup_le (((f i).mono q).trans (le X i)) b)]
  obtain ⟨Y, C, p, q, r, t, u, v⟩ := key univ
  cases t.antisymm ((h ..).2 fun i => (u i (mem_univ i)).2)
  refine ⟨Y, p, q, by simpa using r, fun w e k => (cover (v k)).imp fun C c => ⟨(mono ((h ..).2 fun i => (u i (mem_univ i)).1)).trans c.1, c.2.1, ?_⟩⟩
  simpa [mul_assoc] using c.2.2

theorem CoversAt.low (c : CoversAt S A X k ζ) (mono : Monotone S) (l : A ≤ X) (slope : 0 ≤ w.l) (μp : 0 < μ)
    (best : ∀ ⦃Y⦄, A ≤ Y → Y ≤ X → w.val X + μ * w.up.val (S X) ≤ w.val Y + μ * w.up.val (S Y) + t) (small : t + w.l * ζ ≤ μ * e) : Low w (S A) (S X) (k * t + e) := by
  obtain ⟨Y, a, b, near, cover⟩ := c
  obtain ⟨C, p, q, low⟩ := cover (w := w) (e := t) fun N n => by
    linarith [w.mod X N, best (le_inf l n) inf_le_left, mul_le_mul_of_nonneg_left (w.up_mono (mono (inf_le_left (a := X) (b := N)))) μp.le]
  have drop : w.up.val (S X) - w.up.val (S Y) ≤ e := le_of_mul_le_mul_left (by
    have := w.le_sub b
    rw [abs_of_nonneg slope] at this; linarith [best a b, mul_le_mul_of_nonneg_left near slope]) μp
  intro N n
  have := w.up.mod (S X) (C ⊔ N)
  rw [← sup_assoc, sup_of_le_left q] at this
  linarith [low n, w.up_mono (p.trans (le_inf q (le_sup_left (b := N)))), Weight.sub_le (w' := w) (w := w.up) le_rfl le_rfl slope (sup_le_sup_right q N)]

end FormsAsCovers.Summit.Products
