import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.TwistedConstantComplexes

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large ZeroObject
open scoped ENNReal

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {A X V A' X' V' K : (lines r).Large R} {c j : ℤ}

namespace Box

theorem const_zero {a : Fin r → ℤ} (h : ∀ b : Fin r → ℤ, (∀ i, a i ≤ b i + 1) → ¬ a ≤ b → ∀ n, A.hl b n = 0) (z : ∀ n ≥ j, A.hl a n = 0)
    (b : Fin r → ℤ) (l : ∀ i, a i ≤ b i + 1) : ∀ n ≥ j, A.hl b n = 0 := by
  obtain ⟨k, e⟩ := exists_nat_gt (∑ i, (b i + 1 - a i))
  induction k generalizing b with
  | zero => exact absurd e (Finset.sum_nonneg fun i _ => sub_nonneg.2 (l i)).not_gt
  | succ k ih =>
    intro n m
    by_cases p : a ≤ b; swap; exact h b l p n
    obtain rfl | p := p.eq_or_lt; exact z n m
    obtain ⟨-, i, p⟩ := Pi.lt_def.1 p
    have u := ih (b - Pi.single i 1) (by simp [Pi.single_apply]; grind) (by simp [Finset.sum_add_distrib] at e ⊢; omega) n m
    have v := ih (b - Pi.single i 1 - Pi.single i 1) (by simp [Pi.single_apply]; grind) (by simp [Finset.sum_add_distrib] at e ⊢; omega)
    have := cohomologyLength_add_single_le A i (b - Pi.single i 1) n
    rw [sub_add_cancel, u, v (n + 1) (by omega)] at this
    simpa using this

variable {S : (Fin r → ℤ) → ℤ → Prop} (hS : ∀ a b m n, a ≤ b → n ≤ m → S a m → S b n)
include hS

theorem exists_cut (f : X ⟶ V) (h : ∀ a ∈ box r c, ∀ n, S a n → V.hl a n = 0) :
    ∃ (A C : (lines r).Large R) (u : A ⟶ X) (v : X ⟶ C), IsTri u v ∧ (∃ g, v ≫ g = f) ∧
      (∀ a ∈ box r c, ∀ n, ¬ S a n → A.hl a n = 0) ∧ ∀ a ∈ box r c, ∀ n, S a n → C.hl a n = 0 := by
  suffices ∀ T ⊆ box r c, ∃ (A C : (lines r).Large R) (u : A ⟶ X) (v : X ⟶ C), IsTri u v ∧ (∃ g, v ≫ g = f) ∧
    (∀ a ∈ box r c, ∀ n, ¬ S a n → A.hl a n = 0) ∧ ∀ a ∈ T, ∀ n, S a n → C.hl a n = 0 from this _ subset_rfl
  intro T
  induction T using Finset.induction_on_max_value (f := fun a : Fin r → ℤ => ∑ i, a i) with
  | empty => exact fun _ => ⟨0, X, _, _, .zero_id (isZero_zero _) X, ⟨f, by simp⟩, fun a _ n _ => isZero_iff.1 (isZero_zero _) a n, by simp⟩
  | insert a T new max ih =>
    rw [Finset.insert_subset_iff]
    rintro ⟨m, s⟩
    obtain ⟨A, C, u, v, t, ⟨g, rfl⟩, hA, hC⟩ := ih s
    obtain ⟨A', C', u', v', t', z, con, hA', hC'⟩ := exists_const a (P := {n | S a n}) (fun _ _ => hS a a _ _ le_rfl) g (h a m)
    obtain ⟨g, rfl⟩ := t'.desc g z
    obtain ⟨B, w, t''⟩ := IsTri.cocone (v ≫ v')
    obtain ⟨_, _, o, -⟩ := t.octahedral_cocone t' t''
    have near {b} (k : b ∈ box r c) (i) : a i ≤ b i + 1 := by have := mem_box.1 m i; have := mem_box.1 k i; omega
    refine ⟨B, C', w, _, t'', ⟨g, by simp⟩, fun b k n p => ?_, Finset.forall_mem_insert .. |>.2 ⟨hC', fun b k n p => ?_⟩⟩
    · refine zero₂ o.isExt (hA b k n p) ?_
      by_cases l : a ≤ b
      exacts [const_zero con (fun n' q => hA' n' (mt (hS _ _ _ _ l q) p)) b (near k) n le_rfl, con b (near k) l n]
    · refine zero₃ t'.isExt (hC b k n p) (con b (near (s k)) (fun l => ?_) _)
      exact (max b k).not_gt (Fintype.sum_strictMono (l.lt_of_ne (ne_of_mem_of_not_mem k new).symm))

theorem perp (h : ∀ a ∈ box r c, ∀ n, ¬ S a n → X.hl a n = 0) (h' : ∀ a ∈ box r c, ∀ n, S a n → V.hl a n = 0) : Perp X V := fun f => by
  obtain ⟨A, C, u, v, t, ⟨g, rfl⟩, hA, hC⟩ := exists_cut hS f h'
  have : IsZero C := isZero fun a m n => (em _).elim (hC a m n) fun p =>
    zero₃ t.isExt (h a m n p) (hA a m _ (mt (hS _ _ _ _ le_rfl (by omega)) p))
  rw [this.eq_zero_of_src g, comp_zero]

theorem exists_isExt (c : ℤ) (X : (lines r).Large R) :
    ∃ A C, IsExt A X C ∧ (∀ a ∈ box r c, ∀ n, ¬ S a n → A.hl a n = 0) ∧ ∀ a ∈ box r c, ∀ n, S a n → C.hl a n = 0 :=
  have ⟨A, C, _, _, t, _, h⟩ := exists_cut (c := c) hS (0 : X ⟶ 0) fun a _ n _ => isZero_iff.1 (isZero_zero _) a n
  ⟨A, C, t.isExt, h⟩

end Box
open Box

theorem BoxCohomologyVanishesAbove.perp (h : BoxCohomologyVanishesAbove c j A) {k : ℤ} (h' : BoxCohomologyVanishesBelow c k V) (l : j < k) : Perp A V :=
  Box.perp (S := fun _ n => n < k) (by omega) (fun a m n _ => h a m n (by omega)) h'

theorem exists_trunc (c j : ℤ) (X : (lines r).Large R) :
    ∃ (A V : (lines r).Large R) (f : A ⟶ X) (g : X ⟶ V), IsTri f g ∧ BoxCohomologyVanishesAbove c j A ∧ BoxCohomologyVanishesBelow c (j + 1) V :=
  have ⟨A, V, ⟨f, g, t⟩, h, k⟩ := exists_isExt (S := fun _ n => n < j + 1) (by omega) c X
  ⟨A, V, f, g, t, fun a m n _ => h a m n (by omega), k⟩

theorem cohomologyLength_trunc_left (t : IsExt A X V) (h : BoxCohomologyVanishesAbove c j A) (h' : BoxCohomologyVanishesBelow c (j + 1) V) {a} (m : a ∈ box r c) (n : ℤ) :
    A.hl a n = if n ≤ j then X.hl a n else 0 := by
  split_ifs
  · exact le_antisymm (by simpa [h' a m (n - 1) (by omega)] using le₁ t a n) (by simpa [h' a m n (by omega)] using le₂ t a n)
  · exact h a m n (by omega)

theorem cohomologyLength_trunc_right (t : IsExt A X V) (h : BoxCohomologyVanishesAbove c j A) (h' : BoxCohomologyVanishesBelow c (j + 1) V) {a} (m : a ∈ box r c) (n : ℤ) :
    V.hl a n = if n ≤ j then 0 else X.hl a n := by
  split_ifs
  · exact h' a m n (by omega)
  · exact le_antisymm (by simpa [h a m (n + 1) (by omega)] using le₃ t a n) (by simpa [h a m n (by omega)] using le₂ t a n)

theorem exists_lift (f : A ⟶ X) {f' : A' ⟶ X'} {g' : X' ⟶ V'} (t' : IsTri f' g') (h : BoxCohomologyVanishesAbove c j A) (h' : BoxCohomologyVanishesBelow c (j + 1) V') (u : X ⟶ X') :
    ∃ v : A ⟶ A', v ≫ f' = f ≫ u := t'.lift _ (h.perp h' (lt_add_one j) _)

theorem Vanishes.perp {i : Fin r} (h : Vanishes i 0 A) (h' : Vanishes i 1 V) : Perp A V :=
  Box.perp (c := 0) (S := fun a _ => 0 < a i) (fun _ _ _ _ l _ p => p.trans_le (l i))
    (fun a m n _ => h a (by have := mem_box.1 m i; omega) n) fun a m n _ => h' a (by have := mem_box.1 m i; omega) n

theorem exists_large_components (i : Fin r) (X : (lines r).Large R) : ∃ A V, IsExt A X V ∧ Vanishes i 0 A ∧ Vanishes i 1 V :=
  have ⟨A, V, t, h, k⟩ := exists_isExt (S := fun a _ => 0 < a i) (fun _ _ _ _ l _ p => p.trans_le (l i)) 0 X
  ⟨A, V, t, vanishes (.inl rfl) fun a m _ n => h a m n (by omega), vanishes (c := 0) (.inr rfl) fun a m _ n => k a m n (by omega)⟩

theorem exists_components (i : Fin r) (X : (lines r).Mod R) :
    ∃ A V : (lines r).Mod R, IsExt A X V ∧ Vanishes i 0 A.obj ∧ Vanishes i 1 V.obj := by
  obtain ⟨A, V, t, h, k⟩ := exists_large_components i X.obj
  have f : isFin _ A := isFin_of_le (c := 0) X.property fun a m n => by
    obtain e | e := mem_box.1 m i
    · simp [h a e]
    · simpa [k a e] using le₁ t a n
  exact ⟨⟨A, f⟩, ⟨V, t.fin₃ f X.property⟩, FinPart.isExt_iff.2 t, h, k⟩

end RamanujanBound.Lines
