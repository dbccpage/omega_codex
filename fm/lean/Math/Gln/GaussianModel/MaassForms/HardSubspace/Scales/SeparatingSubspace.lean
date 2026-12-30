import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BitExchange
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.ConstantSubquotient

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations MeasureTheory Set Lin.Sub Function
open Equiv (sumArrowEquivProdArrow)
variable {L : Lin} {A B P : Type} {a : ℝ}

def onBits (e : B ⊕ A ↪ P) (g : Mat ((B → Bool) × (A → Bool)) ((B → Bool) × (A → Bool))) : Mat (P → Bool) (P → Bool) :=
  .of (fun v z => g.app (fun p => v (extend e (Sum.elim p.1 p.2) z)) (fun b => z (e (.inl b)), fun a => z (e (.inr a)))) fun f _ _ => g.app_natural f _ _

def triple : ((B ⊕ A) ⊕ P → Bool) ≃ ((B → Bool) × (A → Bool)) × (P → Bool) :=
  (sumArrowEquivProdArrow ..).trans ((sumArrowEquivProdArrow ..).prodCongr (.refl _))

theorem triple_apply (z : (B ⊕ A) ⊕ P → Bool) : triple z = ((fun b => z (.inl (.inl b)), fun a => z (.inl (.inr a))), fun p => z (.inr p)) := rfl

theorem extend_inr (u : P → Bool) (z : A ⊕ P → Bool) : extend Embedding.inr u z = Sum.elim (z ∘ .inl) u := extend_eq (by simp) (by simp)

theorem extend_middle (u : A ⊕ P → Bool) (z : (B ⊕ A) ⊕ P → Bool) :
    extend (Embedding.sumMap .inr (.refl P)) u z = Sum.elim (Sum.elim (z ∘ .inl ∘ .inl) (u ∘ .inl)) (u ∘ .inr) := extend_eq (by simp) (by simp)

variable [Finite A] [Finite B] [Finite P]

section
variable [Ranked L]

theorem rename_push_inr (X : L.Sub (P → Bool)) : rename (sumArrowEquivProdArrow A P Bool) (push .inr X) = X.right _ := by
  ext v; simp only [mem_rename, mem_push, extend_inr, mem_right]
  exact ⟨fun h k => h (Sum.elim k default), fun h z => h (z ∘ .inl)⟩

theorem copies_rename (X : L.Sub (A ⊕ P → Bool)) :
    copies (B → Bool) (rename (sumArrowEquivProdArrow ..) X) = rename triple (push (.sumMap .inr (.refl P)) X) := by
  ext v; simp only [mem_rename, mem_push, extend_middle, mem_copies]
  exact ⟨fun h z => h (z ∘ .inl ∘ .inl), fun h k => h (Sum.elim (Sum.elim k default) default)⟩

theorem swap_rename (X : L.Sub ((A ⊕ A) ⊕ P → Bool)) :
    (rename triple X).map ((Mat.pull Prod.swap).left _) = rename triple (push ((Equiv.sumComm A A).sumCongr (.refl P)).toEmbedding X) := by
  ext v; simp only [mem_rename, mem_push_equiv, mem_map, Mat.left_app, Mat.pull_app]
  exact ⟨by rintro ⟨w, m, rfl⟩; exact m, fun m => ⟨fun p => v (p.1.swap, p.2), m, rfl⟩⟩

theorem map_rename_le {e : B ⊕ A ↪ P} {g} {X Y : L.Sub (P → Bool)} (h : ∀ v ∈ X, (onBits e g).app v ∈ Y) :
    (rename triple (push (out e) X)).map (g.left _) ≤ rename triple (push (out e) Y) := by
  refine Lin.Sub.map_le_iff.2 fun v m => ?_
  simp only [mem_comap, mem_rename, mem_push] at m ⊢
  have k (u : B ⊕ A → Bool) z : extend (e.trans (out e)) u z = Sum.elim u (z ∘ .inr) := extend_eq (by simp) (by simp)
  intro z; convert h _ (m z) using 1; ext u
  simp only [onBits, Mat.of_app, Mat.left_app, extend_extend, k]
  simp only [triple_apply, Sum.elim_inl, Sum.elim_inr, comp_apply]; simp only [← out_at e, extend_at]
end

variable [World L]

theorem exists_separating (w : (Neutral : Class L).HasSwaps) {y : SubspaceFlag₂ L (P → Bool)} (b : Bounded y) (n : ∀ t, Neutral (y t)) (s : A ↪ P) (p : 0 < a) :
    ∃ X : L.Sub (A → Bool), Neutral X ∧ tail (ex y (range s)) 0 ≤ 2 * a * moved X (.pull Prod.swap) + 2 * tail (ex y (range s)) a ∧
      ∀ {B : Type} [Finite B] (e : B ⊕ A ↪ P) (g l), (∀ a, e (.inr a) = s a) → 0 ≤ l → (∀ t, ∀ v ∈ y t, (onBits e g).app v ∈ y (t - l)) →
        2 * a * moved X g ≤ l + 2 * tail (ex y (range fun b => e (.inl b))) 0 := by
  let two (e : P ↪ A ⊕ P) := (y.map (push e)).map (rename (sumArrowEquivProdArrow ..))
  have x t : two .inr t = (y t).right _ := rename_push_inr _
  have m e t : Neutral (two e t) := Class.reindex _ (Class.left _ (Class.reindex _ (Class.left _ (n t))))
  obtain ⟨X, m, I⟩ := exists_window w (Y := clip (two (out s)) (two .inr) a) b n (fun t => by rw [clip_apply]; in_class) p
    (fun t => x _ ▸ apply_add_le_clip p.le t) fun t => x _ ▸ clip_le t
  replace I {B : Type} [Finite B] (g : Mat ((B → Bool) × _) _) := (I g).congr (fun _ => rfl)
    (v := Nat.card (((B → Bool) × (A → Bool)) × (P → Bool)) * (2 * a * moved X g)) <| by
      have := card_pos (A → Bool); have := card_pos (B → Bool)
      simp only [moved, mapExcess, Nat.card_prod, Nat.cast_mul]; field_simp
  let three {B : Type} [Finite B] (e : P ↪ (B ⊕ A) ⊕ P) := (y.map (push e)).map (rename triple)
  let f B : P ↪ (B ⊕ A) ⊕ P := (out s).trans (.sumMap .inr (.refl P))
  have c B [Finite B] t : copies (B → Bool) (two (out s) t) = three (f B) t := (copies_rename _).trans (congrArg _ (push_push ..))
  refine ⟨X, m, ?_, fun {B} _ e g l es l0 h => ?_⟩
  · have J := integrates_tail (three ((f A).trans ((Equiv.sumComm A A).sumCongr (.refl P)).toEmbedding)) (three (f A)) 0
    have K := (integrates_tail (two .inr) (two (out s)) a).add (integrates_tail' (two (out s)) (two .inr) a)
    simp only [two, gap_rename, (apart_out s).gap_eq, (apart_out s).symm.gap_eq] at K
    rw [gap_rename, Apart.gap_eq (S := range s)] at J
    · refine le_of_mul_le_mul_left ((J.le ((I (.pull Prod.swap)).add (K.mul (Nat.card (A → Bool)))) fun t => ?_).trans_eq ?_) (card_pos _)
      · refine le_trans (b := mapExcess ((Mat.pull Prod.swap).left _) (copies _ (two (out s) t))) ?_ ?_
        · simp only [c, mapExcess, three, GaussianFoundations.Flag.map_apply, swap_rename, push_push, add_zero, le_rfl]
        grw [mapExcess_le_add_dist _ _ (copies _ (clip (two (out s)) (two .inr) a t)), dist_copies, dist_comm, dist_clip_le p.le]
      simp only [Nat.card_prod, Nat.cast_mul]; ring
    intro p q
    obtain ⟨p, rfl⟩ | u := em (p ∈ range s) <;> obtain ⟨q, rfl⟩ | v := em (q ∈ range s) <;> simp [f, out_off, *, -mem_range]
    all_goals grind
  have A : Apart (range fun b => e (.inl b)) (f B) (out e) := by
    have k p (u : p ∉ range e) : out s p = .inr p := out_off fun ⟨a, h⟩ => u ⟨_, (es a).trans h⟩
    have j b : out s (e (.inl b)) = .inr (e (.inl b)) := out_off (by simp [← es])
    have i a : out s (e (.inr a)) = .inl a := by simp [es]
    intro p q; clear es
    obtain ⟨p | p, rfl⟩ | u := em (p ∈ range e) <;> obtain ⟨q | q, rfl⟩ | v := em (q ∈ range e) <;>
      simp only [f, Embedding.trans_apply, i, j, out_at] <;> simp (disch := assumption) [k, out_off] <;> grind
  have J := (integrates_tail (three (f B)) (three (out e)) 0).add (integrates_tail (three (out e)) (three (f B)) 0)
  rw [gap_rename, gap_rename, A.gap_eq, A.symm.gap_eq] at J
  refine le_of_mul_le_mul_left (((I g).le ((((three (out e)).shift l).integrates_rk_sub (three (out e))).add J) fun t => ?_).trans_eq ?_) (card_pos _)
  · rw [clip_apply, x, x, copies, spread_inf, spread_sup, ← copies]
    grw [slip_sup_inf_le (map_copies_le ..) (map_copies_le ..), c, mapExcess_le_add_dist _ _ (three (out e) t), add_zero, dist_eq_excess_add_excess, ← excess_of_ge₂ (GaussianFoundations.Flag.le_shift _ l0 t)]
    gcongr; exact excess_mono₃ (by simp only [GaussianFoundations.Flag.shift_apply]; exact map_rename_le (h t)) le_rfl
  rw [GaussianFoundations.Flag.mean_shift, rk_top]; ring

end Maass.HardSubspace₂.Scales
