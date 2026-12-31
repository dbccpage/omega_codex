import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Basic

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Function
open scoped ENNReal

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {A X V : (lines r).Large R} {c j k : ℤ}

def BoxCohomologyVanishesAbove (c j : ℤ) (X : (lines r).Large R) : Prop := ∀ a ∈ box r c, ∀ n, j < n → X.hl a n = 0

def BoxCohomologyVanishesBelow (c j : ℤ) (X : (lines r).Large R) : Prop := ∀ a ∈ box r c, ∀ n, n < j → X.hl a n = 0

def Vanishes (i : Fin r) (c : ℤ) (X : (lines r).Large R) : Prop := ∀ a, a i = c → ∀ n, X.hl a n = 0

theorem koszul (i : Fin r) (X : (lines r).Large R) :
    IsExt (((lines r).twist R (-Pi.single i 1)).obj X) (X ⊞ X) (((lines r).twist R (Pi.single i 1)).obj X) :=
  have m (e : Fin 2) : .X (i, e) ∈ linesDeg r (Pi.single i 1) := MvPolynomial.isWeightedHomogeneous_X ℤ _ (i, e)
  (lines r).isExt_pair (x := ⟨.X (i, 0), by simp [Subring.center_eq_top]⟩) (y := ⟨.X (i, 1), by simp [Subring.center_eq_top]⟩) X (m 0) (m 1)
    fun j => ⟨1, by simpa using elementary_mem_span r j i⟩

namespace Box

theorem le₂ (t : IsExt A X V) (a n) : X.hl a n ≤ A.hl a n + V.hl a n := cohomologyLength_le_add t a n

theorem le₁ (t : IsExt A X V) (a n) : A.hl a n ≤ V.hl a (n - 1) + X.hl a n := by simpa [sub_eq_add_neg] using le₂ t.inv a n

theorem le₃ (t : IsExt A X V) (a n) : V.hl a n ≤ X.hl a n + A.hl a (n + 1) := by simpa using le₂ t.rot a n

theorem zero₁ (t : IsExt A X V) {a n} (h : V.hl a (n - 1) = 0) (k : X.hl a n = 0) : A.hl a n = 0 := by simpa [h, k] using le₁ t a n

theorem zero₂ (t : IsExt A X V) {a n} (h : A.hl a n = 0) (k : V.hl a n = 0) : X.hl a n = 0 := by simpa [h, k] using le₂ t a n

theorem zero₃ (t : IsExt A X V) {a n} (h : X.hl a n = 0) (k : A.hl a (n + 1) = 0) : V.hl a n = 0 := by simpa [h, k] using le₃ t a n

theorem cohomologyLength_add_single_le (X : (lines r).Large R) (i a n) : X.hl (a + Pi.single i 1) n ≤ X.hl a n + X.hl a n + X.hl (a - Pi.single i 1) (n + 1) := by
  grw [← le₂ (.biprod X X)]
  simpa [sub_eq_add_neg] using le₃ (koszul i X) a n

theorem cohomologyLength_sub_single_le (X : (lines r).Large R) (i a n) : X.hl (a - Pi.single i 1) n ≤ X.hl a n + X.hl a n + X.hl (a + Pi.single i 1) (n + -1) := by
  grw [← le₂ (.biprod X X), add_comm]
  simpa [sub_eq_add_neg] using le₁ (koszul i X) a n

theorem induction {P : (Fin r → ℤ) → Prop} (c : ℤ) (base : ∀ a ∈ box r c, P a)
    (add : ∀ i a, P a → P (a - Pi.single i 1) → P (a + Pi.single i 1)) (sub : ∀ i a, P a → P (a + Pi.single i 1) → P (a - Pi.single i 1)) (a) :
    P a := by
  suffices ∀ (s : Finset (Fin r)) (a : Fin r → ℤ), (∀ i ∉ s, a i = c ∨ a i = c + 1) → P a from this .univ a (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun a h => base a (mem_box.2 (by simpa using h))
  | insert i s _ ih =>
    intro a h
    have p (n) : update a i n + Pi.single i 1 = update a i (n + 1) := by ext k; by_cases e : k = i <;> simp [e]
    have q (n) : update a i n - Pi.single i 1 = update a i (n - 1) := by ext k; by_cases e : k = i <;> simp [e]
    have H (n) : P (update a i n) ∧ P (update a i (n + 1)) := by
      induction n using Int.inductionOn' (b := c) with
      | zero => exact ⟨ih _ (by grind), ih _ (by grind)⟩
      | succ n _ k => exact ⟨k.2, p _ ▸ add i _ k.2 (by simpa [q] using k.1)⟩
      | pred n _ k => exact ⟨q _ ▸ sub i _ k.1 (p _ ▸ k.2), by simpa using k.1⟩
    simpa using (H (a i)).1

theorem induction' {P : (Fin r → ℤ) → Prop} (c : ℤ) (base : ∀ a ∈ box r c, P a)
    (step : ∀ a b d s, (∀ (R : Type) [Ring R] [BigLength R] (X : (lines r).Large R) n, X.hl d n ≤ X.hl a n + X.hl a n + X.hl b (n + s)) →
      P a → P b → P d) (a) : P a :=
  induction c base (fun i a => step _ _ _ _ fun _ _ _ X => cohomologyLength_add_single_le X i a) (fun i a => step _ _ _ _ fun _ _ _ X => cohomologyLength_sub_single_le X i a) a

theorem vanishes {i : Fin r} (m : j = c ∨ j = c + 1) (h : ∀ a ∈ box r c, a i = j → ∀ n, X.hl a n = 0) : Vanishes i j X := by
  suffices ∀ a n, X.hl (update a i j) n = 0 by rintro a rfl; simpa using this a
  have p (a k) : update (a + Pi.single k 1) i j = if k = i then update a i j else update a i j + (Pi.single k 1 : Fin r → ℤ) := by
    ext l; split_ifs <;> simp [update_apply, Pi.single_apply] <;> grind
  have q (a k) : update (a - Pi.single k 1) i j = if k = i then update a i j else update a i j - (Pi.single k 1 : Fin r → ℤ) := by
    ext l; split_ifs <;> simp [update_apply, Pi.single_apply] <;> grind
  refine induction c (fun a k => h _ (by grind [mem_box]) (by simp)) (fun k a u v n => ?_) fun k a u v n => ?_ <;>
    by_cases e : k = i <;> simp only [p, q, e, ite_true, ite_false, u] at v ⊢
  · simpa [u, v] using cohomologyLength_add_single_le X k (update a i j) n
  · simpa [u, v] using cohomologyLength_sub_single_le X k (update a i j) n

theorem bounded (h : BoxCohomologyVanishesBelow c j X) (h' : BoxCohomologyVanishesAbove c k X) (a) : ∃ N : ℕ, ∀ n : ℤ, N < |n| → X.hl a n = 0 := by
  induction a using induction' c with
  | base a m => exact ⟨j.natAbs + k.natAbs, fun n l => (show n < j ∨ k < n by grind).elim (h a m n) (h' a m n)⟩
  | step a b d s l u v =>
    obtain ⟨M, u⟩ := u
    obtain ⟨N, v⟩ := v
    exact ⟨M + N + s.natAbs, fun n _ => by simpa [u n (by grind), v (n + s) (by grind)] using l R X n⟩

theorem esize_eq (h : BoxCohomologyVanishesBelow c j X) (h' : BoxCohomologyVanishesAbove c k X) : esize X = ∑ m ∈ .range (r + 1), ∑' n, X.hl (m • 1) n := by
  choose N h using bounded h h'
  refine ite_eq_left ⟨(Finset.Iic r).sup fun m => N (m • 1), fun n l m k => h _ n (lt_of_le_of_lt ?_ l)⟩
  exact Nat.cast_le.2 (Finset.le_sup (f := fun m : ℕ => N (m • 1)) (Finset.mem_Iic.2 k))

theorem le_esize (X : (lines r).Large R) : ∑ m ∈ .range (r + 1), ∑' n, X.hl (m • 1) n ≤ esize X := by
  dsimp only [esize]; split_ifs; exacts [le_rfl, le_top]

theorem fin (h : isFin _ X) (a) : ∑' n, X.hl a n < ∞ :=
  have ⟨_, l⟩ := (lines r).exists_tsum_cohomologyLength_le a
  (l R X).trans_lt (ENNReal.mul_lt_top (by simp) h)

theorem exists_bounds (h : isFin _ X) (c : ℤ) : ∃ j k, BoxCohomologyVanishesBelow c j X ∧ BoxCohomologyVanishesAbove c k X := by
  choose N k using exists_degrees h
  refine ⟨-((box r c).sup N : ℕ), ((box r c).sup N : ℕ), ?_, ?_⟩ <;>
    exact fun a m n l => k a n (by have := Finset.le_sup (f := N) m; grind)

end Box

theorem exists_esize_le (r : ℕ) (c : ℤ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (X : (lines r).Large R) (j k : ℤ),
    BoxCohomologyVanishesBelow c j X → BoxCohomologyVanishesAbove c k X → esize X ≤ C * ∑ a ∈ box r c, ∑' n, X.hl a n := by
  have H (b) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (X : (lines r).Large R), ∑' n, X.hl b n ≤ C * ∑ a ∈ box r c, ∑' n, X.hl a n := by
    induction b using Box.induction' c with
    | base b m => exact ⟨1, fun R _ _ X => by simpa using Finset.single_le_sum_of_canonicallyOrdered (f := fun a => ∑' n, X.hl a n) m⟩
    | step a b d s l u v =>
      obtain ⟨M, u⟩ := u
      obtain ⟨N, v⟩ := v
      refine ⟨M + M + N, fun R _ _ X => (ENNReal.tsum_le_tsum (l R X)).trans ?_⟩
      simp only [ENNReal.tsum_add, Nat.cast_add, add_mul]
      exact add_le_add (add_le_add (u R X) (u R X)) (((Equiv.addRight s).tsum_eq (X.hl b)).trans_le (v R X))
  choose C h using H
  refine ⟨∑ m ∈ .range (r + 1), C (m • 1), fun R _ _ X j k u v => ?_⟩
  rw [Box.esize_eq u v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ => h _ R X

theorem Box.isFin_of_le (f : isFin _ X) (h : ∀ a ∈ box r c, ∀ n, A.hl a n ≤ X.hl a n) : isFin _ A := by
  obtain ⟨_, l⟩ := exists_esize_le r c
  obtain ⟨j, k, u, v⟩ := exists_bounds f c
  refine (l R A j k (fun a m n p => by simpa [u a m n p] using h a m n) fun a m n p => by simpa [v a m n p] using h a m n).trans_lt ?_
  exact ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.2 fun a m => (ENNReal.tsum_le_tsum (h a m)).trans_lt (fin f a))

theorem Box.isZero (h : ∀ a ∈ box r c, ∀ n, X.hl a n = 0) : IsZero X :=
  have ⟨_, l⟩ := exists_esize_le r c
  esize_eq_zero.1 (by simpa +contextual [h] using l R X 0 0 (fun a m n _ => h a m n) fun a m n _ => h a m n)

end RamanujanBound.Lines
