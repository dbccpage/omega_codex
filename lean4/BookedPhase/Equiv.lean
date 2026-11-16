import BookedPhase.Invariance

/-!
# Target C, Rounds 13–15: certified equivalence of AQ presentations

Core Lean only. `equivAQ_correct : equivAQ n A B = true ↔ ∀ x ∈ allVecs n, aterm A x = aterm B x`,
via three evaluator runs on inner-product presentations (Σ|a−b|² = 0).
-/

namespace BookedPhase.Equiv
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook

def isum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: as, f => f a + isum as f

theorem gsum_fst {α : Type} (l : List α) (f : α → GI) : (gsum l f).1 = isum l (fun a => (f a).1) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [gsum, isum, gadd, ih]

theorem isum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ a, a ∈ l → f a = g a) :
    isum l f = isum l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [isum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem isum_lin {α : Type} (l : List α) (f g h d : α → Int)
    (hd : ∀ a, d a = f a + g a - 2 * h a) :
    isum l d = isum l f + isum l g - 2 * isum l h := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [isum, ih, hd]; omega

theorem isum_nonneg_zero {α : Type} (l : List α) (d : α → Int) (h0 : ∀ a, a ∈ l → 0 ≤ d a)
    (hs : isum l d = 0) : ∀ a, a ∈ l → d a = 0 := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b bs ih =>
    simp only [isum] at hs
    have hb := h0 b List.mem_cons_self
    have hr : 0 ≤ isum bs d := by
      clear ih hs
      induction bs with
      | nil => exact Int.le_refl 0
      | cons c cs ih2 =>
        simp only [isum]
        have := h0 c (List.mem_cons_of_mem b List.mem_cons_self)
        have := ih2 (fun a ha => by
          rcases List.mem_cons.mp ha with h | h
          · exact h0 a (h ▸ List.mem_cons_self)
          · exact h0 a (List.mem_cons_of_mem b (List.mem_cons_of_mem c h)))
        omega
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · exact ih (fun a ha => h0 a (List.mem_cons_of_mem b ha)) (by omega) a h

def gconj (a : GI) : GI := (a.1, -a.2)

def V5 : List GI := [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)]

def dist2 (a b : GI) : Int := (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)

theorem point_identity : ∀ a, a ∈ V5 → ∀ b, b ∈ V5 →
    dist2 a b = (gmul (gconj a) a).1 + (gmul (gconj b) b).1 - 2 * (gmul (gconj a) b).1 ∧
    0 ≤ dist2 a b ∧ (dist2 a b = 0 → a = b) := by
  decide

theorem ipow_mem (k : Nat) : ipow k ∈ V5 := by
  rw [ipow_mod]
  have : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize k % 4 = r at this
  match r, this with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

theorem aterm_mem (A : AQ) (x : List Bool) : aterm A x ∈ V5 := by
  unfold aterm
  split
  · exact ipow_mem _
  · decide

def ipA (A B : AQ) : AQ :=
  ⟨B.c + 3 * A.c, B.lin ++ A.lin.map (fun t => (3 * t.1, t.2)), B.quad ++ A.quad, B.rows ++ A.rows⟩

theorem linVal_three (l : List (Nat × Form)) (y : List Bool) :
    linVal (l.map (fun t => (3 * t.1, t.2))) y = 3 * linVal l y := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, linVal_cons, ih]; rw [Nat.mul_assoc]; omega

theorem quadVal_even (l : List (Form × Form)) (y : List Bool) : quadVal l y % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons t rest ih => rw [quadVal_cons]; omega

theorem pval_ipA (A B : AQ) (y : List Bool) :
    pval (ipA A B) y % 4 = (pval B y + 3 * pval A y) % 4 := by
  have := quadVal_even A.quad y
  simp only [pval, ipA, linVal_append, quadVal_append, linVal_three]
  omega

theorem conj_ipow_small : ∀ p, p < 4 → ∀ q, q < 4 →
    gmul (gconj (ipow p)) (ipow q) = ipow (q + 3 * p) := by decide

theorem conj_ipow (p q : Nat) : gmul (gconj (ipow p)) (ipow q) = ipow (q + 3 * p) := by
  rw [ipow_mod p, ipow_mod q, ipow_congr (a := q + 3 * p) (b := q % 4 + 3 * (p % 4)) (by omega)]
  exact conj_ipow_small _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem aterm_ipA (A B : AQ) (x : List Bool) :
    aterm (ipA A B) x = gmul (gconj (aterm A x)) (aterm B x) := by
  unfold aterm
  have hr : rowsOK (ipA A B).rows x = (rowsOK B.rows x && rowsOK A.rows x) := by
    simp [ipA, rowsOK, List.all_append]
  rw [hr]
  cases hb : rowsOK B.rows x <;> cases ha : rowsOK A.rows x <;>
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, if_true, if_false,
      Bool.false_eq_true]
  · simp [gmul, gconj, gzero]
  · simp [gmul, gconj, gzero]
  · simp [gmul, gconj, gzero]
  · rw [conj_ipow, ipow_congr (pval_ipA A B x)]

def equivAQ (n : Nat) (A B : AQ) : Bool :=
  2 * (eval n (ipA A B)).1 == (eval n (ipA A A)).1 + (eval n (ipA B B)).1

theorem re_amp (n : Nat) (A B : AQ) :
    (eval n (ipA A B)).1 = isum (allVecs n) (fun x => (gmul (gconj (aterm A x)) (aterm B x)).1) := by
  rw [eval_correct, aqAmp, gsum_fst]
  apply isum_congr
  intro x _
  rw [aterm_ipA]

theorem equivAQ_correct (n : Nat) (A B : AQ) :
    equivAQ n A B = true ↔ ∀ x, x ∈ allVecs n → aterm A x = aterm B x := by
  have hlin := isum_lin (allVecs n)
    (fun x => (gmul (gconj (aterm A x)) (aterm A x)).1)
    (fun x => (gmul (gconj (aterm B x)) (aterm B x)).1)
    (fun x => (gmul (gconj (aterm A x)) (aterm B x)).1)
    (fun x => dist2 (aterm A x) (aterm B x))
    (fun x => (point_identity _ (aterm_mem A x) _ (aterm_mem B x)).1)
  simp only [equivAQ, beq_iff_eq, re_amp]
  constructor
  · intro h x hx
    have hz := isum_nonneg_zero (allVecs n) (fun x => dist2 (aterm A x) (aterm B x))
      (fun x _ => (point_identity _ (aterm_mem A x) _ (aterm_mem B x)).2.1) (by omega) x hx
    exact (point_identity _ (aterm_mem A x) _ (aterm_mem B x)).2.2 hz
  · intro h
    have e1 : isum (allVecs n) (fun x => (gmul (gconj (aterm A x)) (aterm B x)).1) =
        isum (allVecs n) (fun x => (gmul (gconj (aterm A x)) (aterm A x)).1) :=
      isum_congr _ _ _ (fun x hx => by rw [h x hx])
    have e2 : isum (allVecs n) (fun x => (gmul (gconj (aterm A x)) (aterm B x)).1) =
        isum (allVecs n) (fun x => (gmul (gconj (aterm B x)) (aterm B x)).1) :=
      isum_congr _ _ _ (fun x hx => by rw [h x hx])
    omega

def czA : AQ := ⟨0, [], [(unitF 0, unitF 1)], []⟩
def czB : AQ := ⟨0, [(1, unitF 0), (1, unitF 1), (3, ⟨false, [true, true]⟩)], [], []⟩
theorem cz_same_map : equivAQ 2 czA czB = true := by decide
theorem cz_same_map_pointwise : ∀ x, x ∈ allVecs 2 → aterm czA x = aterm czB x :=
  (equivAQ_correct 2 czA czB).mp cz_same_map

def czC : AQ := ⟨0, [], [(unitF 0, unitF 1)], [unitF 0]⟩
theorem cz_support_differs : equivAQ 2 czA czC = false := by decide

def suppA : AQ := ⟨1, [], [], [⟨false, [true, true]⟩, unitF 1]⟩
def suppB : AQ := ⟨1, [], [], [unitF 0, unitF 1]⟩
theorem supp_same_map : equivAQ 2 suppA suppB = true := by decide

end BookedPhase.Equiv
