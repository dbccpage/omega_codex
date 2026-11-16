import BookedPhase.MinTwoCCZ

/-!
# Target B, Round 11: booking numbers are preserved by invertible affine change

Core Lean only. `pull_cert` (pullback functoriality), `booking_invariant`, `twoCCZ_min_invariant`.
(Referee note: this covers affine reparametrisation of one phase function only.)
-/

namespace BookedPhase.Invariance
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.LowerBound BookedPhase.MinTwoCCZ

def evalM (M : List Form) (y : List Bool) : List Bool := M.map (fun g => fval g y)

def compCoef : List Bool → List Form → Form
  | b :: bs, g :: gs => if b then fxor g (compCoef bs gs) else compCoef bs gs
  | _, _ => zeroForm

def compF (f : Form) (M : List Form) : Form := fxor (bitForm f.const) (compCoef f.coef M)

theorem dot_compCoef : ∀ (bs : List Bool) (M : List Form) (y : List Bool),
    fval (compCoef bs M) y = dot bs (evalM M y)
  | [], M, y => by cases M <;> simp [compCoef, fval_zero, dot, evalM]
  | b :: bs, [], y => by simp [compCoef, fval_zero, dot, evalM]
  | b :: bs, g :: gs, y => by
    simp only [compCoef, evalM, List.map_cons, dot]
    have ih := dot_compCoef bs gs y
    simp only [evalM] at ih
    cases b
    · simp [ih]
    · simp only [if_true, fval_fxor, ih, Bool.true_and]

theorem fval_compF (f : Form) (M : List Form) (y : List Bool) :
    fval (compF f M) y = fval f (evalM M y) := by
  rw [compF, fval_fxor, fval_bitForm, dot_compCoef]; rfl

def pullCQ (C : CQ) (M : List Form) : CQ :=
  ⟨⟨C.aq.c, C.aq.lin.map (fun t => (t.1, compF t.2 M)),
    C.aq.quad.map (fun t => (compF t.1 M, compF t.2 M)), C.aq.rows.map (fun r => compF r M)⟩,
   C.book.map (fun l => compF l M), C.cubic.map (fun t => (t.1, compF t.2.1 M, compF t.2.2 M))⟩

theorem linVal_pull (l : List (Nat × Form)) (M : List Form) (y : List Bool) :
    linVal (l.map (fun t => (t.1, compF t.2 M))) y = linVal l (evalM M y) := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, linVal_cons, fval_compF, ih]

theorem quadVal_pull (l : List (Form × Form)) (M : List Form) (y : List Bool) :
    quadVal (l.map (fun t => (compF t.1 M, compF t.2 M))) y = quadVal l (evalM M y) := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, quadVal_cons, fval_compF, ih]

theorem wire_pull (book : List Form) (M : List Form) (i : Nat) (y : List Bool) :
    fval (wire (book.map (fun l => compF l M)) i) y = fval (wire book i) (evalM M y) := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases book[i]? with
  | none => simp [fval_zero]
  | some l => simp [fval_compF]

theorem cubicVal_pull (book : List Form) (l : List (Nat × Form × Form)) (M : List Form)
    (y : List Bool) :
    cubicVal (book.map (fun l => compF l M)) (l.map (fun t => (t.1, compF t.2.1 M, compF t.2.2 M))) y =
      cubicVal book l (evalM M y) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [cubicVal, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, wire_pull, fval_compF, fval_compF]

theorem cqPhase_pull (C : CQ) (M : List Form) (y : List Bool) :
    cqPhase (pullCQ C M) y = cqPhase C (evalM M y) := by
  simp only [cqPhase, pullCQ, pval, linVal_pull, quadVal_pull, cubicVal_pull]

theorem pull_cert (Q : List Bool → Nat) (C : CQ) (M : List Form)
    (hrep : ∀ x, Q x % 4 = cqPhase C x % 4) :
    (pullCQ C M).book.length = C.book.length ∧
      ∀ y, Q (evalM M y) % 4 = cqPhase (pullCQ C M) y % 4 :=
  ⟨by simp [pullCQ], fun y => by rw [cqPhase_pull]; exact hrep _⟩

def Bookable (Q : List Bool → Nat) (k : Nat) : Prop :=
  ∃ C : CQ, C.book.length = k ∧ ∀ y, Q y % 4 = cqPhase C y % 4

theorem booking_invariant (Q : List Bool → Nat) (M M' : List Form)
    (hinv : ∀ x, Q (evalM M (evalM M' x)) % 4 = Q x % 4) (k : Nat) :
    Bookable Q k ↔ Bookable (fun y => Q (evalM M y)) k := by
  constructor
  · rintro ⟨C, hk, hrep⟩
    obtain ⟨hk', hrep'⟩ := pull_cert Q C M hrep
    exact ⟨pullCQ C M, hk' ▸ hk, hrep'⟩
  · rintro ⟨C, hk, hrep⟩
    obtain ⟨hk', hrep'⟩ := pull_cert (fun y => Q (evalM M y)) C M' hrep
    refine ⟨pullCQ C M', hk' ▸ hk, fun x => ?_⟩
    rw [← hinv x]
    exact hrep' x

theorem twoCCZ_min_invariant (M M' : List Form)
    (hinv : ∀ x, Q (evalM M (evalM M' x)) % 4 = Q x % 4) :
    Bookable (fun y => Q (evalM M y)) 2 ∧ ¬ Bookable (fun y => Q (evalM M y)) 1 ∧
      ¬ Bookable (fun y => Q (evalM M y)) 0 := by
  refine ⟨(booking_invariant Q M M' hinv 2).mp ⟨upperCQ, rfl, twoCCZ_upper⟩, ?_, ?_⟩
  · intro h
    obtain ⟨C, hk, hrep⟩ := (booking_invariant Q M M' hinv 1).mpr h
    exact twoCCZ_lower C (by omega) hrep
  · intro h
    obtain ⟨C, hk, hrep⟩ := (booking_invariant Q M M' hinv 0).mpr h
    exact twoCCZ_lower C (by omega) hrep

end BookedPhase.Invariance
