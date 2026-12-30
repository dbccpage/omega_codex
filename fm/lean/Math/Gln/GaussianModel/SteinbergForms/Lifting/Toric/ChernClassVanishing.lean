import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace SteinbergForms.Lifting.Toric
open Finset

variable {R R' X ι : Type*} [CommRing R] [CommRing R']

def geom (k : ℕ) (x y : R) : R := ∑ i ∈ range k, x ^ i * y ^ (k - 1 - i)

@[simp] theorem geom_zero (x y : R) : geom 0 x y = 0 := rfl

theorem geom_succ (k) (x y : R) : geom (k + 1) x y = x ^ k + y * geom k x y := geom_sum₂_succ_eq x y

theorem geom_add (a b) (x y : R) : geom (a + b) x y = x ^ a * geom b x y + y ^ b * geom a x y := by
  induction b with
  | zero => simp
  | succ b h => rw [← add_assoc, geom_succ, h, geom_succ]; ring

theorem map_geom {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (f : F) (k x y) : f (geom k x y) = geom k (f x) (f y) := by simp [geom]

theorem geom_inner {s t i} {x y : R} (h : x ^ (s + i) = 0) (k : y ^ (i + t) = 0) : geom (s + (i + t)) x y = x ^ s * y ^ t * geom i x y := by
  rw [geom_add, k, geom_add]; linear_combination geom t x y * h

theorem geom_step {x y p s : R} (a : x * p = 0) (b : y * s = 0) (c : p * s = 0) (k) :
    geom (k + 1) x y = (x + p) ^ k + (y - p) * geom k (x + p) (y + s) := by
  have e k : x * (x + p) ^ k = x ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k h => linear_combination (x + p) * h + x ^ k * a
  induction k with
  | zero => simp [geom]
  | succ k h => rw [geom_succ, h, geom_succ]; linear_combination -e k + geom k (x + p) (y + s) * (c - b)

structure IsLow (I : Finset ι) (a : ι → X → ℝ) (f : X → ℝ) : Prop where
  le {i} : i ∈ I → ∀ x, f x ≤ a i x
  eq (x) : ∃ i ∈ I, f x = a i x

class IsLat (L : AddSubgroup (X → ℝ)) : Prop where
  min (f g : L) : ∃ m : L, ∀ x, m.1 x = min (f.1 x) (g.1 x)

variable {L : AddSubgroup (X → ℝ)} [IsLat L] {θ : AddChar L R} {Z Z' Z'' : Set X} {I : Finset ι} {a b : ι → L} {f g α β : L}

theorem exists_isLow (h : I.Nonempty) (a : ι → L) : ∃ f : L, IsLow I (a ·) f.1 := by
  induction h using Nonempty.cons_induction with
  | singleton i => exact ⟨a i, by simp, by simp⟩
  | cons i I _ _ h =>
    obtain ⟨f, h⟩ := h; obtain ⟨m, e⟩ := IsLat.min f (a i)
    exact ⟨m, fun {j} _ x => by have := fun k => h.le (i := j) k x; grind, fun x => by have := h.eq x; grind⟩

variable (θ) in
def van (Z : Set X) : Ideal R := .span {r | Z = ∅ ∨ ∃ f : L, (∀ x, 0 ≤ f.1 x) ∧ (∀ x ∈ Z, f.1 x = 0) ∧ r = θ f - 1}

omit [IsLat L] in
theorem van_anti (h : Z ⊆ Z') : van θ Z' ≤ van θ Z := Ideal.span_mono fun _ =>
  Or.imp (Set.subset_eq_empty h) (.imp fun _ k => ⟨k.1, fun x m => k.2.1 x (h m), k.2.2⟩)

omit [IsLat L] in
theorem van_zero [Nonempty X] {r} (m : r ∈ van θ Z) (h : ∀ x, x ∈ Z) : r = 0 := by
  refine (Ideal.span_le (I := ⊥)).2 ?_ m
  rintro _ (rfl | ⟨f, -, z, rfl⟩); · simp at h
  simp [show f = 0 from Subtype.ext (funext fun x => z x (h x))]

variable (θ) in
theorem sub_van (f g : L) : θ f - θ g ∈ van θ {x | f.1 x = g.1 x} := by
  obtain ⟨m, e⟩ := IsLat.min f g
  rw [show θ f - θ g = θ m * (θ (f - m) - 1 - (θ (g - m) - 1)) by simp [mul_sub, ← AddChar.map_add_eq_mul]]
  refine Ideal.mul_mem_left _ _ (sub_mem ?_ ?_) <;> exact Ideal.subset_span (.inr ⟨_, by simp [e], by simp +contextual [e], rfl⟩)

variable (θ) in
theorem one_van (f : L) : θ f - 1 ∈ van θ {x | f.1 x = 0} := by simpa using sub_van θ f 0

def IsChern (θ : AddChar L R) : Prop := ∀ f g : L, (∀ x, min (f.1 x) (g.1 x) = 0) → (θ f - 1) * (θ g - 1) = 0

omit [IsLat L] in
theorem char_neg (h : θ f = 1) : θ (-f) = 1 := by simpa [h] using (θ.map_add_eq_mul f (-f)).symm

namespace IsChern
variable (h : IsChern θ)
include h

theorem mul {r s} (u : r ∈ van θ Z) (v : s ∈ van θ Z') (l : ∀ x ∈ Z'', x ∈ Z ∨ x ∈ Z') : r * s ∈ van θ Z'' := by
  by_cases e : Z = ∅; · exact Ideal.mul_mem_left _ _ (van_anti (by grind) v)
  by_cases e' : Z' = ∅; · exact Ideal.mul_mem_right _ _ (van_anti (by grind) u)
  refine (?_ : van θ Z * van θ Z' ≤ _) (Ideal.mul_mem_mul u v)
  rw [van, van, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, p, _, q, rfl⟩
  obtain ⟨f, f₀, fz, rfl⟩ := p.resolve_left e; obtain ⟨g, g₀, gz, rfl⟩ := q.resolve_left e'; obtain ⟨m, w⟩ := IsLat.min f g
  have k (f : L) : θ f - θ (f - m) ∈ van θ Z'' := van_anti (fun x z => by simp [show m.1 x = 0 by obtain z | z := l x z <;> simp [w, fz, gz, z, f₀, g₀]]) (sub_van θ _ _)
  change _ * _ ∈ van θ Z''
  convert add_mem (Ideal.mul_mem_left _ (θ g - 1) (k f)) (Ideal.mul_mem_left _ (θ (f - m) - 1) (k g)) using 1
  linear_combination h (f - m) (g - m) fun x => by simp [min_sub_sub_right, w]

theorem pow (z : ∀ i ∈ I, θ (a i) = 1) (f : L) : (θ f - 1) ^ #I ∈ van θ {x | ∃ i ∈ I, f.1 x = (a i).1 x} := by
  induction I using Finset.cons_induction with
  | empty => exact Ideal.subset_span (by simp)
  | cons i I _ k =>
    rw [card_cons, pow_succ']
    exact h.mul (z i (by simp) ▸ sub_van θ f (a i)) (k fun j m => z j (by simp [m])) (by simp)

theorem pow_neg (z : ∀ i ∈ I, θ (a i) = 1) (f : L) : (θ (-f) - 1) ^ #I ∈ van θ {x | ∃ i ∈ I, f.1 x = (a i).1 x} := by
  simpa using h.pow (fun i m => char_neg (z i m)) (-f)

variable [Nonempty X] [DecidableEq ι] (za : ∀ i, θ (a i) = 1) (zb : ∀ i, θ (b i) = 1)
include za zb

theorem exceptional (A : IsLow I (a ·) α.1) (B : IsLow I (b ·) β.1) (S T : Finset ι) (s : S ⊆ I) (t : T ⊆ I) (g : L) (p : ∀ x, 0 ≤ g.1 x)
    (l : ∀ i ∈ I, ∀ x, g.1 x ≤ (a i).1 x - α.1 x + ((b i).1 x - β.1 x))
    (e : ∀ x, g.1 x = 0 ∨ (∃ i ∈ S, α.1 x = (a i).1 x) ∧ ∃ i ∈ T, β.1 x = (b i).1 x) : (θ g - 1) * geom #I (θ (-α) - 1) (θ β - 1) = 0 := by
  by_cases d : Disjoint S T
  · obtain ⟨k, c⟩ := Nat.exists_eq_add_of_le (card_union_of_disjoint d ▸ card_le_card (union_subset s t))
    have u := van_zero (Z := .univ) (h.mul (one_van θ g) (h.pow_neg (I := S) (fun i _ => za i) α) fun x _ => (e x).imp_right (·.1)) (by simp)
    have v := van_zero (Z := .univ) (h.mul (one_van θ g) (h.pow (I := T) (fun i _ => zb i) β) fun x _ => (e x).imp_right (·.2)) (by simp)
    rw [c, add_assoc, geom_add, mul_add, pow_add]; simp [← mul_assoc, u, v]
  obtain ⟨i, iS, iT⟩ := not_disjoint_iff.1 d
  obtain ⟨m, w⟩ := IsLat.min g (a i - α)
  have w' x : (g - m).1 x = g.1 x - m.1 x := rfl
  simp only [AddSubgroup.coe_sub, Pi.sub_apply] at w
  have u := exceptional A B (S.erase i) T ((erase_subset ..).trans s) t m (fun x => by have := A.le (s iS) x; grind) (by grind)
    fun x => by have := e x; have := A.le (s iS) x; have := p x; have := w x; clear e l; grind
  have v := exceptional A B S (T.erase i) s ((erase_subset ..).trans t) (g - m) (fun x => by grind)
    (fun j k x => by have := A.le (s iS) x; grind)
    fun x => by have := e x; have := A.le (s iS) x; have := l i (s iS) x; have := w x; rw [w']; clear e l; grind
  rw [← add_sub_cancel m g, θ.map_add_eq_mul]; linear_combination u + θ m * v
termination_by #S + #T
decreasing_by all_goals have := card_erase_lt_of_mem iS; have := card_erase_lt_of_mem iT; omega

theorem geom_van (ne : I.Nonempty) (A : IsLow I (a ·) α.1) (B : IsLow I (b ·) β.1) :
    geom #I (θ (-α) - 1) (θ β - 1) ∈ van θ {x | ∀ i ∈ I, ∃ k ∈ I, k ≠ i ∧ (a k).1 x + (b k).1 x ≤ (a i).1 x + (b i).1 x} := by
  induction ne using Nonempty.cons_induction generalizing α β with
  | singleton i => exact Ideal.subset_span (by simp)
  | cons j I nj ne ih =>
    obtain ⟨α', A'⟩ := exists_isLow ne a; obtain ⟨β', B'⟩ := exists_isLow ne b; obtain ⟨γ, C⟩ := exists_isLow ne fun i => a i + b i
    have low {a : ι → L} {α α' : L} (A : IsLow (cons j I nj) (a ·) α.1) (A' : IsLow I (a ·) α'.1) x : α.1 x = min ((a j).1 x) (α'.1 x) := by
      have := A.eq x; have := A'.eq x; have := fun i m => A.le (i := i) m x; have := fun i m => A'.le (i := i) m x; clear ih; grind
    set Z := {x | ∀ i ∈ cons j I nj, ∃ k ∈ cons j I nj, k ≠ i ∧ (a k).1 x + (b k).1 x ≤ (a i).1 x + (b i).1 x}
    have c₀ x : α'.1 x + β'.1 x ≤ γ.1 x := by obtain ⟨i, m, e⟩ := C.eq x; exact e ▸ add_le_add (A'.le m x) (B'.le m x)
    have c₁ x (z : x ∈ Z) : γ.1 x ≤ (a j).1 x + (b j).1 x := by
      obtain ⟨k, m, d, l⟩ := z j (by simp); exact (C.le ((mem_cons.1 m).resolve_left d) x).trans l
    have rel (f g : L) (e : ∀ x ∈ Z, f.1 x = 0 ∨ g.1 x = 0) :=
      Ideal.Quotient.eq_zero_iff_mem.2 (h.mul (one_van θ f) (one_van θ g) e)
    have key := geom_step (R := R ⧸ van θ Z) ((map_mul ..).symm.trans (rel (a j - α) (α - α') fun x _ => by simp [low A A', sub_eq_zero, le_total]))
      ((map_mul ..).symm.trans (rel (β - b j) (β' - β) fun x _ => by simp [low B B', sub_eq_zero, le_total]))
      ((map_mul ..).symm.trans (rel _ _ fun x z => by
        simp [low A A', low B B', sub_eq_zero]; by_contra! k; linarith [c₀ x, c₁ x z, k.1, k.2])) #I
    have sum (f g : L) (e : ∀ x, f.1 x = 0 ∨ g.1 x = 0) : θ f - 1 + (θ g - 1) = θ (f + g) - 1 := by
      rw [θ.map_add_eq_mul]; linear_combination -van_zero (Z := .univ) (h.mul (one_van θ f) (one_van θ g) fun x _ => e x) (by simp)
    have ta f : θ (a j - f) = θ (-f) := by simp [sub_eq_add_neg, θ.map_add_eq_mul, za]
    have tb f : θ (f - b j) = θ f := by simp [sub_eq_add_neg, θ.map_add_eq_mul, char_neg (zb j)]
    simp only [← map_add, ← map_sub, ← map_geom, ← map_pow, ← map_mul] at key
    rw [sum _ _ fun x => by simp [low A A', sub_eq_zero, le_total], sum _ _ fun x => by simp [low B B', sub_eq_zero, le_total],
      sub_add_sub_cancel, sub_add_sub_cancel', ta, ta, tb, tb] at key
    rw [card_cons, ← Ideal.Quotient.eq_zero_iff_mem, key, Ideal.Quotient.eq_zero_iff_mem, van_zero (h.pow_neg (fun i _ => za i) α') A'.eq]
    obtain ⟨m, w⟩ := IsLat.min (β - b j - (α - α')) 0; obtain ⟨g, w'⟩ := IsLat.min (-m) (γ - α' - β')
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_neg, AddSubgroup.coe_zero, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, w] at w'
    have ex := h.exceptional za zb A' B' I I le_rfl le_rfl g (fun x => w' x ▸ le_min (by simp) (by linarith [c₀ x]))
      (fun i m x => w' x ▸ min_le_of_right_le (by have := C.le m x; simp at this; linarith)) fun x => .inr ⟨A'.eq x, B'.eq x⟩
    convert h.mul (sub_van θ (β - b j + g) (α - α')) (ih A' B') (Z'' := Z) fun x z => ?_ using 1
    · rw [θ.map_add_eq_mul, tb]; linear_combination -θ β * ex
    obtain e | e := (c₁ x z).eq_or_lt
    · left; have := c₀ x; simp only [Set.mem_setOf_eq, AddSubgroup.coe_add, AddSubgroup.coe_sub, Pi.add_apply, Pi.sub_apply, w', low A A', low B B']
      clear * - this e; grind
    refine .inr fun i m => ?_
    obtain ⟨k, km, d, l⟩ := z i (by simp [m]); obtain ⟨u, um, ue : _ = (a u).1 x + (b u).1 x⟩ := C.eq x
    obtain rfl | km := mem_cons.1 km
    exacts [⟨u, um, by rintro rfl; linarith, by linarith⟩, ⟨k, km, d, l⟩]

theorem geom_eq_zero {S T : Finset ι} {n} (l : #(S ∪ T) ≤ n) (A : IsLow S (a ·) α.1) (B : IsLow T (b ·) β.1)
    (two : ∀ x, ∀ i ∈ S ∩ T, ∃ k ∈ S ∩ T, k ≠ i ∧ (a k).1 x + (b k).1 x ≤ (a i).1 x + (b i).1 x) : geom n (θ (-α) - 1) (θ β - 1) = 0 := by
  have u := van_zero (h.pow_neg (fun i _ => za i) α) A.eq; have v := van_zero (h.pow (fun i _ => zb i) β) B.eq
  have c := card_sdiff_add_card_inter S T; have c' := card_sdiff_add_card_inter T S; have := card_union_add_card_inter S T
  rw [inter_comm] at c'
  obtain ⟨k, rfl⟩ : ∃ k, n = #(S \ T) + (#(S ∩ T) + (k + #(T \ S))) := ⟨n - #(S ∪ T), by omega⟩
  rw [geom_inner (c ▸ u) (pow_eq_zero_of_le (by omega) v)]
  obtain e | ne := (S ∩ T).eq_empty_or_nonempty; · simp [e]
  obtain ⟨α', A'⟩ := exists_isLow ne a; obtain ⟨β', B'⟩ := exists_isLow ne b
  have low {S T} {a : ι → L} {α α' : L} (A : IsLow S (a ·) α.1) (A' : IsLow (S ∩ T) (a ·) α'.1) x :
      (∃ i ∈ S \ T, α.1 x = (a i).1 x) ∨ α.1 x = α'.1 x := by
    obtain ⟨i, m, e⟩ := A.eq x; obtain ⟨j, m', e'⟩ := A'.eq x
    by_cases t : i ∈ T
    exacts [.inr (le_antisymm (e' ▸ A.le (mem_inter.1 m').1 x) (e ▸ A'.le (mem_inter.2 ⟨m, t⟩) x)), .inl ⟨i, mem_sdiff.2 ⟨m, t⟩, e⟩]
  have p := van_zero (Z := .univ) (h.mul (h.pow_neg (I := S \ T) (fun i _ => za i) α) (sub_van θ (-α) (-α'))
    fun x _ => (low A A' x).imp_right (by simp)) (by simp)
  have q := van_zero (Z := .univ) (h.mul (h.pow (fun i _ => zb i) β) (sub_van θ β β') fun x _ => low B (inter_comm S T ▸ B') x) (by simp)
  have key {r x y x' y' : R} (p : r * x = r * x') (q : r * y = r * y') k : r * x ^ k = r * x' ^ k ∧ r * geom k x y = r * geom k x' y' := by
    induction k with
    | zero => simp
    | succ k h => simp only [geom_succ]; exact ⟨by linear_combination x * h.1 + x' ^ k * p, by linear_combination h.1 + y * h.2 + geom k x' y' * q⟩
  rw [(key (x' := θ (-α') - 1) (y' := θ β' - 1) (by linear_combination (θ β - 1) ^ (k + #(T \ S)) * p)
    (by linear_combination (θ (-α) - 1) ^ #(S \ T) * (θ β - 1) ^ k * q) _).2, van_zero (h.geom_van za zb ne A' B') two, mul_zero]

end IsChern
end SteinbergForms.Lifting.Toric
