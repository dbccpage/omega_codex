import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.CorrespondenceLengths

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

variable {L L' L'' : Type*} [Row L] [Row L'] [Row L''] {w : Weight} {A A' X X' : L} {S : L → L'} {e ζ : ℝ} {k : ℕ}

theorem Close.refl (A : L) : Close A A 0 := ⟨le_rfl, by simp, by simp, by simp⟩

theorem Close.mono (c : Close A A' ζ) (l : ζ ≤ e) : Close A A' e := ⟨c.le, by linarith [c.len], by linarith [c.φ], by linarith [c.wide]⟩

theorem Close.sup_right (c : Close X X' ζ) (N : L) : Close (X ⊔ N) (X' ⊔ N) ζ := by
  simpa only [← sup_assoc, sup_of_le_left c.le] using c.sup (le_sup_left (b := N))

theorem Close.eq (c : Close X X' 0) (w : Weight) : w.val X' = w.val X := by simpa [sub_eq_zero] using c.val w

theorem Close.low (a : Close A A' 0) (x : Close X X' 0) : Low w A X e ↔ Low w A' X' e :=
  ⟨fun h N l => (x.sup_right N).eq w ▸ h (a.le.trans l), fun h N l => by
    have := h (le_sup_left (b := N))
    rwa [(x.sup_right _).eq, sup_left_comm, (a.sup l).eq, (a.sup (l.trans le_sup_right)).eq] at this⟩

theorem IsGeneral.covers (s : IsGeneral S) (size : ∀ X Y : L', len X - len Y < k * ζ) : Covers S k ζ := fun A X l => by
  by_contra bad
  suffices ∀ i ≤ k, ∃ Z, S A ≤ Z ∧ Z ≤ S X ∧ len (S A) + i * ζ ≤ len Z ∧ ∀ ⦃w e⦄, Low w A X e → Low w (S A) Z (i * e) by
    obtain ⟨Z, -, -, c, -⟩ := this k le_rfl
    linarith [size Z (S A)]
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

theorem Covers.comp {S : L' → L''} (c : Covers S k ζ) (mono : Monotone S) {n : ℕ} (f : Fin (n + 1) → Map L L') {Γ : L → L'} (h : ∀ X Y, Γ X ≤ Y ↔ ∀ i, (f i).map X ≤ Y) :
    Covers (S ∘ Γ) (k * (n + 1)) ((n + 1) * ζ) := fun A X l => by
  have le X := (h X _).1 le_rfl
  obtain ⟨Z, a, b, near, cover⟩ := c ((h A (Γ X)).2 fun i => ((f i).mono l).trans (le X i))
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

structure Drift (T : L → L') (z : Map L L') (A B : L) (η : ℝ) : Prop where
  mono : Monotone T
  le (I : L) : z.map I ≤ T I
  left : ex (T A) (z.map A) ≤ η
  right : ex (T B) (z.map B) ≤ η
  into : ex (B ⊓ z.comap (z.map A)) A ≤ η

namespace Drift

variable {T : L → L'} {z : Map L L'} {B Y : L} {η : ℝ} (t : Drift T z A B η)

include t

theorem le_len (a : A ≤ Y) (b : Y ≤ B) : len Y - len A ≤ ex (z.map Y) (T A) + 2 * η := by
  have := z.le_ex le_rfl b (a.trans b) le_rfl
  rw [sup_idem, ex_of_ge a] at this
  linarith [t.into, t.left, ex_trans (z.map Y) (T A) (z.map A)]

theorem len_le (a : A ≤ Y) : len (T Y) - len (T A) ≤ len Y - len A + ex (T Y) (z.map Y) := by
  linarith [len_le_ex (T Y) (z.map Y), len_le_ex (z.map Y) (z.map A), z.ex_le Y A, ex_of_ge a, len_mono (t.le A)]

theorem abs_len (a : A ≤ Y) (b : Y ≤ B) : |len (T Y) - len (T A) - (len Y - len A)| ≤ ex (T Y) (z.map Y) + 2 * η := by
  rw [abs_le]; constructor <;>
    linarith [t.le_len a b, t.len_le a, ex_mono (t.le Y) (le_refl (T A)), ex_of_ge (t.mono a), ex_nonneg (T Y) (z.map Y), (ex_nonneg ..).trans t.left]

theorem kernel {T' : L → L''} {z' : Map L L''} (t' : Drift T' z' A B η) (y : Map L' L'') (eq : y.map (z.map B) = z'.map B) (l : A ≤ B) :
    len (T B ⊓ y.comap (T' A)) - len (T A) ≤ 3 * η := by
  linarith [y.ex_eq (T B) (T' A), ex_eq (T B) (y.comap (T' A)), t'.le_len l le_rfl, t.len_le l, t.right, ex_mono (eq.ge.trans (y.mono (t.le B))) (le_refl (T' A))]

end Drift

end FormsAsCovers.Summit.Products
