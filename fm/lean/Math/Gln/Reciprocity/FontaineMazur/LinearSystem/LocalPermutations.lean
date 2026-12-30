import Gln.Reciprocity.FontaineMazur.Registers.Defs

noncomputable section

open Discrete

namespace FontaineMazurTheory

inductive Move
  | rename (f : ℕ ↪ ℕ)
  | perm (g : LocalPerm)

structure Move.Laws {α : Sort*} (a : Move → α → α) : Prop where
  rename_refl : ∀ x, a (.rename (.refl ℕ)) x = x
  rename_rename : ∀ f g x, a (.rename g) (a (.rename f) x) = a (.rename (f.trans g)) x
  perm_one : ∀ x, a (.perm 1) x = x
  perm_perm : ∀ g k x, a (.perm g) (a (.perm k) x) = a (.perm (g * k)) x
  rename_perm : ∀ f g x, a (.rename f) (a (.perm g) x) = a (.perm (pushPerm f g)) (a (.rename f) x)
  perm_odd : ∀ g x, a (.perm (pushPerm IndexRelabelling.even g)) (a (.rename IndexRelabelling.odd) x) = a (.rename IndexRelabelling.odd) x

namespace Move

open IndexRelabelling

theorem even_ne_odd (m n : ℕ) : even m ≠ odd n := by simp; omega

theorem natEmbedding_ext_even_odd {f g : ℕ ↪ ℕ} (h : even.trans f = even.trans g) (h' : odd.trans f = odd.trans g) : f = g := by
  ext n
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · exact congr($h k)
  · exact congr($h' k)

def both (f g : ℕ ↪ ℕ) : ℕ ↪ ℕ := join (f.trans even) (g.trans odd) fun _ _ => even_ne_odd _ _

def exchange : ℕ ↪ ℕ := join odd even fun _ _ => (even_ne_odd _ _).symm

@[simp] theorem even_trans_both (f g) : even.trans (both f g) = f.trans even := even_trans_join ..

@[simp] theorem odd_trans_both (f g) : odd.trans (both f g) = g.trans odd := odd_trans_join ..

@[simp] theorem even_trans_exchange : even.trans exchange = odd := even_trans_join ..

@[simp] theorem odd_trans_exchange : odd.trans exchange = even := odd_trans_join ..

theorem trans_assoc (f g h : ℕ ↪ ℕ) : (f.trans g).trans h = f.trans (g.trans h) := rfl

theorem both_trans (f g f' g') : (both f g).trans (both f' g') = both (f.trans f') (g.trans g') := by
  apply natEmbedding_ext_even_odd
  · rw [← trans_assoc, even_trans_both, even_trans_both, trans_assoc, even_trans_both]; rfl
  · rw [← trans_assoc, odd_trans_both, odd_trans_both, trans_assoc, odd_trans_both]; rfl

theorem both_refl : both (.refl ℕ) (.refl ℕ) = .refl ℕ :=
  natEmbedding_ext_even_odd (even_trans_both ..) (odd_trans_both ..)

def first : Move → Move
  | rename f => rename (both f (.refl ℕ))
  | perm g => perm (pushPerm even g)

def second : Move → Move
  | rename f => rename (both (.refl ℕ) f)
  | perm g => perm (pushPerm odd g)

namespace Laws

variable {α β : Sort*} {a : Move → α → α} {b : Move → β → β} (h : Laws a)
include h

theorem perm_of_ne {f f' : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ f' n) (g x) :
    a (.perm (pushPerm f g)) (a (.rename f') x) = a (.rename f') x := by
  have := congr(a (.rename (join f f' ne)) $(h.perm_odd g x))
  rwa [h.rename_perm, h.rename_rename, pushPerm_pushPerm, even_trans_join, odd_trans_join] at this

theorem first_even (m : Move) (x) : a m.first (a (.rename even) x) = a (.rename even) (a m x) := by
  cases m
  · simp only [first, h.rename_rename, even_trans_both]
  · exact (h.rename_perm ..).symm

theorem first_odd (m : Move) (x) : a m.first (a (.rename odd) x) = a (.rename odd) x := by
  cases m
  · simp only [first, h.rename_rename, odd_trans_both]; rfl
  · exact h.perm_odd ..

theorem second_odd (m : Move) (x) : a m.second (a (.rename odd) x) = a (.rename odd) (a m x) := by
  cases m
  · simp only [Move.second, h.rename_rename, odd_trans_both]
  · exact (h.rename_perm ..).symm

theorem second_even (m : Move) (x) : a m.second (a (.rename even) x) = a (.rename even) x := by
  cases m
  · simp only [Move.second, h.rename_rename, even_trans_both]; rfl
  · exact h.perm_of_ne (fun _ _ => (even_ne_odd _ _).symm) ..

protected theorem second : Laws fun m => a m.second where
  rename_refl x := by simp only [Move.second, both_refl, h.rename_refl]
  rename_rename f g x := by simp only [Move.second, h.rename_rename, both_trans]; rfl
  perm_one x := by simp only [Move.second, map_one, h.perm_one]
  perm_perm g k x := by simp only [Move.second, map_mul, h.perm_perm]
  rename_perm f g x := by simp only [Move.second, h.rename_perm, pushPerm_pushPerm, odd_trans_both]
  perm_odd g x := by
    simp only [Move.second, pushPerm_pushPerm]
    refine h.perm_of_ne (fun m n => ?_) ..
    change 2 * (2 * m) + 1 ≠ if n % 2 = 0 then 2 * (n / 2) else 2 * (2 * (n / 2) + 1) + 1
    split_ifs <;> omega

theorem of_injective {j : β → α} (inj : j.Injective) (eq : ∀ m x, j (b m x) = a m (j x)) : Laws b := by
  constructor <;> intros <;> apply inj <;> simp only [eq]
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

theorem of_surjective {j : α → β} (onto : j.Surjective) (eq : ∀ m x, b m (j x) = j (a m x)) : Laws b := by
  constructor <;> simp only [onto.forall, eq] <;> intros <;> refine congrArg j ?_
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

theorem of_denseRange {β : Type*} [TopologicalSpace β] [T2Space β] {b : Move → β → β} {j : α → β}
    (dense : Dense (Set.range j)) (cont : ∀ m, Continuous (b m)) (eq : ∀ m x, b m (j x) = j (a m x)) : Laws b := by
  have key {u v : β → β} (hu : Continuous u) (hv : Continuous v) (e : ∀ x, u (j x) = v (j x)) : ∀ y, u y = v y :=
    congrFun (Continuous.ext_on dense hu hv (Set.forall_mem_range.2 e))
  refine ⟨?_, fun f g => ?_, ?_, fun g k => ?_, fun f g => ?_, fun g => ?_⟩ <;>
    refine key (by fun_prop) (by fun_prop) fun x => ?_ <;> simp only [eq] <;> refine congrArg j ?_
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

omit h in
theorem pi {J : Sort*} {α : J → Sort*} {a : ∀ j, Move → α j → α j} (h : ∀ j, Laws (a j)) :
    Laws fun m (x : ∀ j, α j) j => a j m (x j) := by
  constructor <;> intros <;> funext j <;> have h := h j
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

end Laws

end Move

end FontaineMazurTheory
