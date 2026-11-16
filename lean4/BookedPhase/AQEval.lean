import BookedPhase.Kernel

/-!
# Booked-phase Round 1: a verified AQ evaluator with a polynomial step count

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

Representation (`AQ`): q(y) = c + Σ a_t [f_t(y)] + 2 Σ [g_t(y)][h_t(y)] (mod 4) over affine Boolean
forms, with support rows (forms that must evaluate to `false`).
Algorithm (`eval`): one variable per step; a row through the head variable is substituted,
otherwise the head is split off (odd: factor 1 + i^S; even: factor 2 and a new row).
Theorems: `eval_correct`, `steps_le`, `aqE_exact`, `booked_exact`.
-/

namespace BookedPhase.AQEval
open BookedPhase.Kernel

/-! ## Gaussian-integer multiplication -/

def gmul (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

theorem gmul_gadd (z a b : GI) : gmul z (gadd a b) = gadd (gmul z a) (gmul z b) := by
  simp only [gmul, gadd, Int.mul_add]
  apply Prod.ext <;> simp <;> omega

theorem gmul_gzero (z : GI) : gmul z gzero = gzero := by
  simp [gmul, gzero]

theorem gsum_smul {α : Type} (l : List α) (z : GI) (f : α → GI) :
    gsum l (fun a => gmul z (f a)) = gmul z (gsum l f) := by
  induction l with
  | nil => simp [gsum, gmul_gzero]
  | cons a as ih => simp only [gsum, ih, gmul_gadd]

theorem gsum_add {α : Type} (l : List α) (f g : α → GI) :
    gadd (gsum l f) (gsum l g) = gsum l (fun a => gadd (f a) (g a)) := by
  induction l with
  | nil => simp [gsum, gadd, gzero]
  | cons a as ih =>
    show gadd (gadd (f a) (gsum as f)) (gadd (g a) (gsum as g)) =
      gadd (gadd (f a) (g a)) (gsum as (fun a => gadd (f a) (g a)))
    rw [← ih]
    simp only [gadd]
    apply Prod.ext <;> simp <;> omega

theorem ipow_mod (k : Nat) : ipow k = ipow (k % 4) := by
  simp [ipow, Nat.mod_mod]

theorem ipow_congr {a b : Nat} (h : a % 4 = b % 4) : ipow a = ipow b := by
  rw [ipow_mod a, ipow_mod b, h]

/-! ## Affine Boolean forms -/

structure Form where
  const : Bool
  coef : List Bool

def dot : List Bool → List Bool → Bool
  | c :: cs, b :: y => xor (c && b) (dot cs y)
  | _, _ => false

def fval (f : Form) (y : List Bool) : Bool := xor f.const (dot f.coef y)

def ftail (f : Form) : Form := ⟨f.const, f.coef.tail⟩
def fhead (f : Form) : Bool := f.coef.headD false

theorem fval_cons (f : Form) (b : Bool) (y : List Bool) :
    fval f (b :: y) = xor (fhead f && b) (fval (ftail f) y) := by
  cases f with
  | mk c cs =>
    cases cs with
    | nil => simp [fval, dot, fhead, ftail]
    | cons a as =>
      simp only [fval, dot, fhead, ftail, List.headD_cons, List.tail_cons]
      cases c <;> cases a <;> cases b <;> cases dot as y <;> rfl

def bxor : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: bxor as bs
  | as, [] => as
  | [], bs => bs

theorem dot_bxor : ∀ (a b y : List Bool), dot (bxor a b) y = xor (dot a y) (dot b y)
  | [], [], _ => rfl
  | [], _ :: _, _ => by simp [bxor, dot]
  | _ :: _, [], _ => by simp [bxor, dot]
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: ys => by
    simp only [bxor, dot]
    rw [dot_bxor as bs ys]
    cases a <;> cases b <;> cases c <;> cases dot as ys <;> cases dot bs ys <;> rfl

def fxor (f g : Form) : Form := ⟨xor f.const g.const, bxor f.coef g.coef⟩

theorem fval_fxor (f g : Form) (y : List Bool) :
    fval (fxor f g) y = xor (fval f y) (fval g y) := by
  simp only [fval, fxor, dot_bxor]
  cases f.const <;> cases g.const <;> cases dot f.coef y <;> cases dot g.coef y <;> rfl

/-- Substitute the head variable by the form `g` (over the tail variables). -/
def subst0 (g f : Form) : Form := if fhead f then fxor (ftail f) g else ftail f

theorem fval_subst0 (g f : Form) (y : List Bool) :
    fval (subst0 g f) y = fval f (fval g y :: y) := by
  rw [fval_cons]
  unfold subst0
  cases fhead f
  · simp
  · simp only [if_true, fval_fxor]
    cases fval (ftail f) y <;> cases fval g y <;> rfl

/-! ## AQ presentations -/

def bn (b : Bool) : Nat := if b then 1 else 0

structure AQ where
  c : Nat
  lin : List (Nat × Form)
  quad : List (Form × Form)
  rows : List Form

def linVal (l : List (Nat × Form)) (y : List Bool) : Nat :=
  l.foldr (fun t acc => t.1 * bn (fval t.2 y) + acc) 0

def quadVal (l : List (Form × Form)) (y : List Bool) : Nat :=
  l.foldr (fun t acc => 2 * (bn (fval t.1 y) * bn (fval t.2 y)) + acc) 0

def pval (A : AQ) (y : List Bool) : Nat := A.c + linVal A.lin y + quadVal A.quad y

def rowsOK (rows : List Form) (y : List Bool) : Bool := rows.all (fun r => !fval r y)

def aterm (A : AQ) (y : List Bool) : GI := if rowsOK A.rows y then ipow (pval A y) else gzero

/-- Exact unnormalised amplitude of an AQ presentation on `n` variables. -/
def aqAmp (n : Nat) (A : AQ) : GI := gsum (allVecs n) (aterm A)

/-! ## Step 1: a support row through the head variable -/

def substA (g : Form) (A : AQ) : AQ :=
  ⟨A.c, A.lin.map (fun t => (t.1, subst0 g t.2)),
   A.quad.map (fun t => (subst0 g t.1, subst0 g t.2)), A.rows.map (subst0 g)⟩

theorem linVal_subst (g : Form) (l : List (Nat × Form)) (y : List Bool) :
    linVal (l.map (fun t => (t.1, subst0 g t.2))) y = linVal l (fval g y :: y) := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [linVal, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, fval_subst0]

theorem quadVal_subst (g : Form) (l : List (Form × Form)) (y : List Bool) :
    quadVal (l.map (fun t => (subst0 g t.1, subst0 g t.2))) y = quadVal l (fval g y :: y) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [quadVal, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, fval_subst0, fval_subst0]

theorem rowsOK_subst (g : Form) (rows : List Form) (y : List Bool) :
    rowsOK (rows.map (subst0 g)) y = rowsOK rows (fval g y :: y) := by
  induction rows with
  | nil => rfl
  | cons r rest ih => simp only [rowsOK, List.map_cons, List.all_cons] at ih ⊢; rw [ih, fval_subst0]

theorem aterm_subst (g : Form) (A : AQ) (y : List Bool) :
    aterm (substA g A) y = aterm A (fval g y :: y) := by
  unfold aterm pval substA
  simp only
  rw [linVal_subst, quadVal_subst, rowsOK_subst]

theorem rowsOK_false (rows : List Form) (r : Form) (y : List Bool) (hr : r ∈ rows)
    (hv : fval r y = true) : rowsOK rows y = false := by
  induction rows with
  | nil => cases hr
  | cons a rest ih =>
    simp only [rowsOK, List.all_cons] at ih ⊢
    cases hr with
    | head => simp [hv]
    | tail _ h => rw [ih h]; simp

theorem step_row (A : AQ) (r : Form) (hr : r ∈ A.rows) (hh : fhead r = true) (y : List Bool) :
    gadd (aterm A (false :: y)) (aterm A (true :: y)) = aterm (substA (ftail r) A) y := by
  rw [aterm_subst]
  have key : ∀ b : Bool, b ≠ fval (ftail r) y → aterm A (b :: y) = gzero := by
    intro b hb
    have : fval r (b :: y) = true := by
      rw [fval_cons, hh]; cases b <;> cases h : fval (ftail r) y <;> simp_all
    simp [aterm, rowsOK_false A.rows r _ hr this]
  cases hv : fval (ftail r) y
  · rw [key true (by simp [hv]), gadd_zero]
  · rw [key false (by simp [hv])]
    cases h : aterm A (true :: y); simp [gadd, gzero]

/-! ## Step 2: splitting off the head variable -/

def zeroForm : Form := ⟨false, []⟩

theorem fval_zero (y : List Bool) : fval zeroForm y = false := by
  simp [fval, zeroForm, dot]

def splitLin : List (Nat × Form) → List (Nat × Form) × Nat × Form
  | [] => ([], 0, zeroForm)
  | t :: rest =>
    let r := splitLin rest
    if fhead t.2 then
      ((t.1, ftail t.2) :: r.1, t.1 + r.2.1,
        if t.1 % 2 = 1 then fxor (ftail t.2) r.2.2 else r.2.2)
    else ((t.1, ftail t.2) :: r.1, r.2.1, r.2.2)

def splitQuad : List (Form × Form) → List (Form × Form) × Nat × Form
  | [] => ([], 0, zeroForm)
  | t :: rest =>
    let r := splitQuad rest
    let u := ftail t.1
    let v := ftail t.2
    match fhead t.1, fhead t.2 with
    | false, false => ((u, v) :: r.1, r.2.1, r.2.2)
    | true, false => ((u, v) :: r.1, r.2.1, fxor v r.2.2)
    | false, true => ((u, v) :: r.1, r.2.1, fxor u r.2.2)
    | true, true => ((u, v) :: r.1, 2 + r.2.1, fxor (fxor u v) r.2.2)

theorem linVal_cons (t : Nat × Form) (l : List (Nat × Form)) (y : List Bool) :
    linVal (t :: l) y = t.1 * bn (fval t.2 y) + linVal l y := rfl

theorem quadVal_cons (t : Form × Form) (l : List (Form × Form)) (y : List Bool) :
    quadVal (t :: l) y = 2 * (bn (fval t.1 y) * bn (fval t.2 y)) + quadVal l y := rfl

theorem splitLin_spec (l : List (Nat × Form)) (b : Bool) (y : List Bool) :
    linVal l (b :: y) % 4 =
      (linVal (splitLin l).1 y + bn b * ((splitLin l).2.1 + 2 * bn (fval (splitLin l).2.2 y))) % 4 := by
  induction l with
  | nil => simp [linVal, splitLin, fval_zero, bn]
  | cons t rest ih =>
    rw [linVal_cons, fval_cons]
    simp only [splitLin]
    revert ih
    generalize (splitLin rest).1 = l0
    generalize (splitLin rest).2.1 = s
    generalize (splitLin rest).2.2 = L
    generalize linVal rest (b :: y) = R
    intro ih
    cases hh : fhead t.2
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, if_false, linVal_cons]
      revert ih
      generalize linVal l0 y = R0
      cases b <;> cases fval (ftail t.2) y <;> cases fval L y <;> simp [bn] <;> omega
    · simp only [Bool.true_and, if_true, linVal_cons]
      by_cases ha : t.1 % 2 = 1
      · rw [if_pos ha, fval_fxor]
        revert ih
        generalize linVal l0 y = R0
        cases b <;> cases fval (ftail t.2) y <;> cases fval L y <;> simp [bn] <;> omega
      · rw [if_neg ha]
        revert ih
        generalize linVal l0 y = R0
        cases b <;> cases fval (ftail t.2) y <;> cases fval L y <;> simp [bn] <;> omega

theorem splitQuad_spec (l : List (Form × Form)) (b : Bool) (y : List Bool) :
    quadVal l (b :: y) % 4 =
      (quadVal (splitQuad l).1 y + bn b * ((splitQuad l).2.1 + 2 * bn (fval (splitQuad l).2.2 y))) % 4 := by
  induction l with
  | nil => simp [quadVal, splitQuad, fval_zero, bn]
  | cons t rest ih =>
    rw [quadVal_cons, fval_cons, fval_cons t.2]
    simp only [splitQuad]
    revert ih
    generalize (splitQuad rest).1 = l0
    generalize (splitQuad rest).2.1 = s
    generalize (splitQuad rest).2.2 = L
    generalize quadVal rest (b :: y) = R
    intro ih
    cases fhead t.1 <;> cases fhead t.2 <;>
      simp only [quadVal_cons, fval_fxor, Bool.false_and, Bool.true_and, Bool.false_xor] <;>
      revert ih <;>
      generalize quadVal l0 y = R0 <;>
      cases b <;> cases fval (ftail t.1) y <;> cases fval (ftail t.2) y <;> cases fval L y <;>
      simp [bn] <;> omega

/-- The head-variable split of a phase. -/
def splitA (A : AQ) : AQ × Nat × Form :=
  let sl := splitLin A.lin
  let sq := splitQuad A.quad
  (⟨A.c, sl.1, sq.1, A.rows.map ftail⟩, sl.2.1 + sq.2.1, fxor sl.2.2 sq.2.2)

theorem pval_split (A : AQ) (b : Bool) (y : List Bool) :
    pval A (b :: y) % 4 =
      (pval (splitA A).1 y + bn b * ((splitA A).2.1 + 2 * bn (fval (splitA A).2.2 y))) % 4 := by
  have h1 := splitLin_spec A.lin b y
  have h2 := splitQuad_spec A.quad b y
  simp only [pval, splitA, fval_fxor]
  revert h1 h2
  generalize linVal A.lin (b :: y) = a1
  generalize quadVal A.quad (b :: y) = a2
  generalize linVal (splitLin A.lin).1 y = c1
  generalize quadVal (splitQuad A.quad).1 y = c2
  generalize (splitLin A.lin).2.1 = s1
  generalize (splitQuad A.quad).2.1 = s2
  cases b <;> cases fval (splitLin A.lin).2.2 y <;> cases fval (splitQuad A.quad).2.2 y <;>
    simp [bn] <;> omega

theorem rowsOK_tail (rows : List Form) (h : ∀ r, r ∈ rows → fhead r = false) (b : Bool)
    (y : List Bool) : rowsOK rows (b :: y) = rowsOK (rows.map ftail) y := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [rowsOK, List.all_cons, List.map_cons] at ih ⊢
    rw [ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr')), fval_cons,
      h r List.mem_cons_self]
    simp

/-! ## The two scalar identities (finite, decided) -/

def one : GI := (1, 0)

theorem odd_identity_small : ∀ p, p < 4 → ∀ s, s < 4 → s % 2 = 1 → ∀ l : Bool,
    gadd (ipow p) (ipow (p + s + 2 * bn l)) = gmul (gadd one (ipow s)) (ipow (p + 3 * s * bn l)) := by
  decide

theorem even_identity_small : ∀ p, p < 4 → ∀ s, s < 4 → s % 2 = 0 → ∀ l : Bool,
    gadd (ipow p) (ipow (p + s + 2 * bn l)) =
      (if xor l (s / 2 % 2 = 1) then gzero else gmul (2, 0) (ipow p)) := by
  decide

theorem bn_true : bn true = 1 := rfl
theorem bn_false : bn false = 0 := rfl

theorem odd_identity (p s : Nat) (hs : s % 2 = 1) (l : Bool) :
    gadd (ipow p) (ipow (p + s + 2 * bn l)) =
      gmul (gadd one (ipow s)) (ipow (p + (3 * s % 4) * bn l)) := by
  have h := odd_identity_small (p % 4) (Nat.mod_lt _ (by decide)) (s % 4) (Nat.mod_lt _ (by decide))
    (by omega) l
  have e1 : ipow p = ipow (p % 4) := ipow_mod p
  have e2 : ipow s = ipow (s % 4) := ipow_mod s
  have e3 : ipow (p + s + 2 * bn l) = ipow (p % 4 + s % 4 + 2 * bn l) :=
    ipow_congr (by cases l <;> simp only [bn_true, bn_false] <;> omega)
  have e4 : ipow (p + (3 * s % 4) * bn l) = ipow (p % 4 + 3 * (s % 4) * bn l) :=
    ipow_congr (by cases l <;> simp only [bn_true, bn_false] <;> omega)
  rw [e3, e4, e1, e2]
  exact h

theorem even_identity (p s : Nat) (hs : s % 2 = 0) (l : Bool) :
    gadd (ipow p) (ipow (p + s + 2 * bn l)) =
      (if xor l (s / 2 % 2 = 1) then gzero else gmul (2, 0) (ipow p)) := by
  have h := even_identity_small (p % 4) (Nat.mod_lt _ (by decide)) (s % 4) (Nat.mod_lt _ (by decide))
    (by omega) l
  have hs2 : (s % 4) / 2 % 2 = s / 2 % 2 := by omega
  rw [hs2] at h
  have e1 : ipow p = ipow (p % 4) := ipow_mod p
  have e3 : ipow (p + s + 2 * bn l) = ipow (p % 4 + s % 4 + 2 * bn l) :=
    ipow_congr (by cases l <;> simp only [bn_true, bn_false] <;> omega)
  rw [e3, e1]
  exact h

/-! ## The evaluator -/

def bitForm (b : Bool) : Form := ⟨b, []⟩

theorem fval_bitForm (b : Bool) (y : List Bool) : fval (bitForm b) y = b := by
  simp [fval, bitForm, dot]

/-- Odd head coefficient: phase `q0 + 3S [L]`. -/
def oddA (A : AQ) : AQ :=
  let sp := splitA A
  ⟨sp.1.c, ((3 * sp.2.1) % 4, sp.2.2) :: sp.1.lin, sp.1.quad, sp.1.rows⟩

/-- Even head coefficient: new support row `L ⊕ (S/2 odd)`. -/
def evenA (A : AQ) : AQ :=
  let sp := splitA A
  ⟨sp.1.c, sp.1.lin, sp.1.quad, fxor sp.2.2 (bitForm (sp.2.1 / 2 % 2 = 1)) :: sp.1.rows⟩

def eval : Nat → AQ → GI
  | 0, A => aterm A []
  | n + 1, A =>
    match A.rows.find? fhead with
    | some r => eval n (substA (ftail r) A)
    | none =>
      if (splitA A).2.1 % 2 = 1 then
        gmul (gadd one (ipow (splitA A).2.1)) (eval n (oddA A))
      else
        gmul (2, 0) (eval n (evenA A))

theorem step_odd (A : AQ) (hrows : ∀ r, r ∈ A.rows → fhead r = false)
    (hs : (splitA A).2.1 % 2 = 1) (y : List Bool) :
    gadd (aterm A (false :: y)) (aterm A (true :: y)) =
      gmul (gadd one (ipow (splitA A).2.1)) (aterm (oddA A) y) := by
  unfold aterm
  rw [rowsOK_tail A.rows hrows false y, rowsOK_tail A.rows hrows true y]
  have hr : (oddA A).rows = A.rows.map ftail := rfl
  rw [hr]
  cases hok : rowsOK (A.rows.map ftail) y
  · simp [gadd, gzero, gmul]
  · rw [if_pos rfl, if_pos rfl, if_pos rfl]
    rw [ipow_congr (pval_split A false y), ipow_congr (pval_split A true y)]
    have hp : pval (oddA A) y =
        pval (splitA A).1 y + (3 * (splitA A).2.1 % 4) * bn (fval (splitA A).2.2 y) := by
      simp only [pval, oddA, linVal_cons]
      omega
    rw [hp, bn_false, bn_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul, ← Nat.add_assoc]
    exact odd_identity _ _ hs _

theorem step_even (A : AQ) (hrows : ∀ r, r ∈ A.rows → fhead r = false)
    (hs : (splitA A).2.1 % 2 = 0) (y : List Bool) :
    gadd (aterm A (false :: y)) (aterm A (true :: y)) = gmul (2, 0) (aterm (evenA A) y) := by
  unfold aterm
  rw [rowsOK_tail A.rows hrows false y, rowsOK_tail A.rows hrows true y]
  have hr : rowsOK (evenA A).rows y =
      (!(xor (fval (splitA A).2.2 y) (decide ((splitA A).2.1 / 2 % 2 = 1))) &&
        rowsOK (A.rows.map ftail) y) := by
    simp only [evenA, rowsOK, List.all_cons, fval_fxor, fval_bitForm]
    rfl
  rw [hr]
  cases hok : rowsOK (A.rows.map ftail) y
  · simp [gadd, gzero, gmul]
  · rw [if_pos rfl, if_pos rfl]
    rw [ipow_congr (pval_split A false y), ipow_congr (pval_split A true y)]
    rw [bn_false, bn_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul, ← Nat.add_assoc]
    rw [even_identity _ _ hs]
    have hp : pval (evenA A) y = pval (splitA A).1 y := rfl
    rw [hp]
    cases xor (fval (splitA A).2.2 y) (decide ((splitA A).2.1 / 2 % 2 = 1)) <;>
      simp [gmul_gzero]

theorem aqAmp_succ (n : Nat) (A : AQ) :
    aqAmp (n + 1) A = gsum (allVecs n) (fun y => gadd (aterm A (false :: y)) (aterm A (true :: y))) := by
  simp only [aqAmp, allVecs, gsum_append, gsum_map, gsum_add]

theorem aqAmp_zero (A : AQ) : aqAmp 0 A = aterm A [] := by
  simp [aqAmp, allVecs, gsum, gadd_zero]

/-- CORRECTNESS: the evaluator returns the exact amplitude. -/
theorem eval_correct : ∀ (n : Nat) (A : AQ), eval n A = aqAmp n A
  | 0, A => by rw [aqAmp_zero]; rfl
  | n + 1, A => by
    rw [aqAmp_succ]
    unfold eval
    split
    · rename_i r hr
      have hmem := List.mem_of_find?_eq_some hr
      have hh := List.find?_some hr
      rw [eval_correct n, aqAmp]
      apply gsum_congr
      intro y _
      rw [step_row A r hmem hh]
    · rename_i hnone
      have hrows : ∀ r, r ∈ A.rows → fhead r = false := by
        intro r hr
        have := List.find?_eq_none.mp hnone r hr
        simpa using this
      split
      · rename_i hs
        rw [eval_correct n, aqAmp, ← gsum_smul]
        apply gsum_congr
        intro y _
        exact (step_odd A hrows hs y).symm
      · rename_i hs
        rw [eval_correct n, aqAmp, ← gsum_smul]
        apply gsum_congr
        intro y _
        exact (step_even A hrows (Nat.mod_two_ne_one.mp hs) y).symm

/-! ## Step count (declared cost model: one unit per term visited per elimination step) -/

def size (A : AQ) : Nat := A.lin.length + A.quad.length + A.rows.length

def steps : Nat → AQ → Nat
  | 0, A => size A + 1
  | n + 1, A =>
    size A + 1 +
      match A.rows.find? fhead with
      | some r => steps n (substA (ftail r) A)
      | none => if (splitA A).2.1 % 2 = 1 then steps n (oddA A) else steps n (evenA A)

theorem splitLin_length (l : List (Nat × Form)) : (splitLin l).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [splitLin]
    cases fhead t.2 <;> simp [ih]

theorem splitQuad_length (l : List (Form × Form)) : (splitQuad l).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [splitQuad]
    cases fhead t.1 <;> cases fhead t.2 <;> simp [ih]

theorem size_substA (g : Form) (A : AQ) : size (substA g A) = size A := by
  simp [size, substA]

theorem size_oddA (A : AQ) : size (oddA A) = size A + 1 := by
  simp only [size, oddA, splitA, List.length_cons, List.length_map, splitLin_length,
    splitQuad_length]
  omega

theorem size_evenA (A : AQ) : size (evenA A) = size A + 1 := by
  simp only [size, evenA, splitA, List.length_cons, List.length_map, splitLin_length,
    splitQuad_length]
  omega

/-- POLYNOMIAL STEP COUNT: at most `(n + 1) (size + n + 1)` term visits. -/
theorem steps_le : ∀ (n : Nat) (A : AQ), steps n A ≤ (n + 1) * (size A + n + 1)
  | 0, A => by simp [steps]
  | n + 1, A => by
    have key : ∀ B : AQ, size B ≤ size A + 1 →
        steps n B ≤ (n + 1) * (size A + n + 2) := by
      intro B h
      have h1 := steps_le n B
      have h2 : (n + 1) * (size B + n + 1) ≤ (n + 1) * (size A + n + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hrest : (match A.rows.find? fhead with
        | some r => steps n (substA (ftail r) A)
        | none => if (splitA A).2.1 % 2 = 1 then steps n (oddA A) else steps n (evenA A)) ≤
        (n + 1) * (size A + n + 2) := by
      split
      · exact key _ (by rw [size_substA]; omega)
      · split
        · exact key _ (Nat.le_of_eq (size_oddA A))
        · exact key _ (Nat.le_of_eq (size_evenA A))
    show size A + 1 + _ ≤ (n + 1 + 1) * (size A + (n + 1) + 1)
    have e : size A + (n + 1) + 1 = size A + n + 2 := by omega
    rw [e, Nat.succ_mul]
    omega

/-! ## Bridge from Round-0 presentations to the AQ evaluator -/

def unitF (i : Nat) : Form := ⟨false, List.replicate i false ++ [true]⟩

theorem dot_unit : ∀ (i : Nat) (y : List Bool), dot (List.replicate i false ++ [true]) y = getB y i
  | 0, [] => rfl
  | 0, b :: y => by cases b <;> rfl
  | i + 1, [] => rfl
  | i + 1, b :: y => by
    show xor (false && b) (dot (List.replicate i false ++ [true]) y) = getB (b :: y) (i + 1)
    rw [dot_unit i y]
    simp [getB]

theorem fval_unit (i : Nat) (y : List Bool) : fval (unitF i) y = getB y i := by
  simp [fval, unitF, dot_unit]

def convTerm (t : Nat × List Nat) : List (Nat × Form) × List (Form × Form) :=
  match t.2 with
  | [] => ([(t.1, bitForm true)], [])
  | [i] => ([(t.1, unitF i)], [])
  | [i, j] => if i = j then ([(t.1, unitF i)], []) else
      if t.1 % 4 = 2 then ([], [(unitF i, unitF j)]) else ([], [])
  | _ => ([], [])

def rowForm (r : Row) : Form := r.1.foldr (fun i f => fxor (unitF i) f) (bitForm r.2)

def conv (P : Pres) : AQ :=
  ⟨0, P.phase.foldr (fun t acc => (convTerm t).1 ++ acc) [],
   P.phase.foldr (fun t acc => (convTerm t).2 ++ acc) [], P.rows.map rowForm⟩

theorem linVal_append (a b : List (Nat × Form)) (y : List Bool) :
    linVal (a ++ b) y = linVal a y + linVal b y := by
  induction a with
  | nil => simp [linVal]
  | cons t rest ih => rw [List.cons_append, linVal_cons, linVal_cons, ih]; omega

theorem quadVal_append (a b : List (Form × Form)) (y : List Bool) :
    quadVal (a ++ b) y = quadVal a y + quadVal b y := by
  induction a with
  | nil => simp [quadVal]
  | cons t rest ih => rw [List.cons_append, quadVal_cons, quadVal_cons, ih]; omega

theorem convTerm_spec (t : Nat × List Nat) (h : monoAQ t = true) (y : List Bool) :
    (if monoVal y t.2 then t.1 else 0) % 4 =
      (linVal (convTerm t).1 y + quadVal (convTerm t).2 y) % 4 := by
  obtain ⟨c, m⟩ := t
  match m, h with
  | [], _ => simp [convTerm, monoVal, linVal, quadVal, fval_bitForm, bn]
  | [i], _ =>
    simp only [convTerm, monoVal, List.all_cons, List.all_nil, Bool.and_true, linVal_cons,
      fval_unit, quadVal]
    cases getB y i <;> simp [bn, linVal]
  | [i, j], h =>
    simp only [monoAQ] at h
    simp only [convTerm, monoVal, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [linVal, quadVal, List.foldr, fval_unit]
      cases getB y i <;> simp [bn]
    · rw [if_neg hij]
      have hc : c % 2 = 0 := by
        have : (i == j) = false := by simp [hij]
        rw [this] at h
        simpa using h
      by_cases h2 : c % 4 = 2
      · rw [if_pos h2]
        simp only [linVal, quadVal_cons, fval_unit, quadVal, List.foldr]
        cases getB y i <;> cases getB y j <;> simp [bn] <;> omega
      · rw [if_neg h2]
        simp only [linVal, quadVal, List.foldr]
        cases getB y i <;> cases getB y j <;> simp <;> omega
  | _ :: _ :: _ :: _, h =>
    simp only [monoAQ] at h
    have hc : c % 4 = 0 := by simpa using h
    simp only [convTerm, linVal, quadVal, List.foldr]
    split <;> omega

theorem peval_conv_list (l : Poly) (h : l.all monoAQ = true) (y : List Bool) :
    peval l y % 4 =
      (linVal (l.foldr (fun t acc => (convTerm t).1 ++ acc) []) y +
        quadVal (l.foldr (fun t acc => (convTerm t).2 ++ acc) []) y) % 4 := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [peval, List.foldr_cons, linVal_append, quadVal_append] at ih ⊢
    have h1 := convTerm_spec t h.1 y
    have h2 := ih h.2
    omega

theorem peval_conv (P : Pres) (h : isAQ P = true) (y : List Bool) :
    peval P.phase y % 4 = pval (conv P) y % 4 := by
  have := peval_conv_list P.phase h y
  simp only [pval, conv]
  omega

theorem fval_rowForm (r : Row) (y : List Bool) : fval (rowForm r) y = xor (parity y r.1) r.2 := by
  obtain ⟨idx, b⟩ := r
  simp only [rowForm]
  induction idx with
  | nil => simp [parity, fval_bitForm]
  | cons i rest ih =>
    simp only [List.foldr_cons, fval_fxor, fval_unit, parity] at ih ⊢
    rw [ih]
    cases getB y i <;> cases List.foldr (fun i acc => xor (getB y i) acc) false rest <;>
      cases b <;> rfl

theorem supp_conv (P : Pres) (y : List Bool) : supp P.rows y = rowsOK (conv P).rows y := by
  simp only [supp, conv, rowsOK]
  induction P.rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.all_cons, List.map_cons, fval_rowForm] at ih ⊢
    rw [ih]
    cases parity y r.1 <;> cases r.2 <;> rfl

theorem amp_conv (P : Pres) (h : isAQ P = true) : amp P = aqAmp P.n (conv P) := by
  unfold amp aqAmp
  apply gsum_congr
  intro y _
  unfold term aterm
  rw [supp_conv, ipow_congr (peval_conv P h y)]

/-- The concrete AQ evaluator on Round-0 presentations. -/
def aqE (P : Pres) : GI := eval P.n (conv P)

theorem aqE_exact (P : Pres) (h : isAQ P = true) : aqE P = amp P := by
  rw [aqE, eval_correct, amp_conv P h]

/-- UNCONDITIONAL BOOKED KERNEL. -/
theorem booked_exact (k m : Nat) (P : Pres) (hn : P.n = k + m) (hc : bookedAQ k P = true) :
    bookedEval aqE k m P = amp P :=
  kernel aqE (fun Q h => aqE_exact Q h) k m P hn hc

/-! ## Fixtures -/

theorem ccz_booked_eval : bookedEval aqE 1 2 ccz = (6, 0) := by decide
theorem cczPinned_booked_eval : bookedEval aqE 1 2 cczPinned = (2, 0) := by decide
theorem zeroSupp_eval : aqE zeroSupp = (0, 0) := by decide
theorem cancel_eval : aqE cancel = (0, 0) := by decide
theorem cz_eval : aqE ⟨2, [], [(2, [0, 1])]⟩ = (2, 0) := by decide
theorem s_eval : aqE ⟨1, [], [(1, [0])]⟩ = (1, 1) := by decide

end BookedPhase.AQEval
