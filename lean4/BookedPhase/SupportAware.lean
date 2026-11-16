import BookedPhase.CCZCompiler

/-!
# Booked-phase Round 5: support-aware certificates

Core Lean only. Hints XOR support rows into cubic factors; matched terms become quadratic.
`reduce_correct` (amplitude preserved), `reduce_k` (new k = remaining cubic terms; NOTE: no
deduplication, so k can increase — referee finding, Round 7).
-/

namespace BookedPhase.SupportAware
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.CCZCompiler

def fEq (f g : Form) : Bool := (f.const == g.const) && (bxor f.coef g.coef).all (fun b => b == false)

theorem dot_allfalse : ∀ (l y : List Bool), l.all (fun b => b == false) = true → dot l y = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: y, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hs⟩ := h
    subst ha
    show xor (false && b) (dot as y) = false
    rw [dot_allfalse as y hs]; rfl

theorem fval_of_fEq (f g : Form) (h : fEq f g = true) (y : List Bool) : fval f y = fval g y := by
  simp only [fEq, Bool.and_eq_true, beq_iff_eq] at h
  have h2 : fval (fxor f g) y = false := by
    simp only [fval, fxor, h.1, Bool.xor_self, Bool.false_xor]
    exact dot_allfalse _ y h.2
  rw [fval_fxor] at h2
  cases hf : fval f y <;> cases hg : fval g y <;> simp_all

def addRows (rows : List Form) (idxs : List Nat) (f : Form) : Form :=
  idxs.foldr (fun i acc => fxor acc (wire rows i)) f

theorem wire_rowsOK (rows : List Form) (y : List Bool) (h : rowsOK rows y = true) (i : Nat) :
    fval (wire rows i) y = false := by
  unfold wire
  rw [List.getD_eq_getElem?_getD]
  cases hi : rows[i]? with
  | none => simp [fval_zero]
  | some r =>
    simp only [Option.getD_some]
    have hm := List.mem_of_getElem? hi
    simp only [rowsOK, List.all_eq_true] at h
    simpa using h r hm

theorem fval_addRows (rows : List Form) (idxs : List Nat) (f : Form) (y : List Bool)
    (h : rowsOK rows y = true) : fval (addRows rows idxs f) y = fval f y := by
  induction idxs with
  | nil => rfl
  | cons i rest ih =>
    simp only [addRows, List.foldr_cons] at ih ⊢
    rw [fval_fxor, ih, wire_rowsOK rows y h i]
    simp

abbrev Hint := List Nat × List Nat

def reduce1 (book rows : List Form) (t : Nat × Form × Form) (hint : Hint) :
    Option (Form × Form) × (Form × Form × Form) :=
  let l := wire book t.1
  let g := addRows rows hint.1 t.2.1
  let h := addRows rows hint.2 t.2.2
  if fEq g l then (some (l, h), (l, g, h))
  else if fEq h l then (some (l, g), (l, g, h))
  else if fEq g h then (some (l, g), (l, g, h))
  else (none, (l, g, h))

def reduceList (book rows : List Form) :
    List (Nat × Form × Form) → List Hint → List (Form × Form) × List (Form × Form × Form)
  | [], _ => ([], [])
  | t :: ts, hs =>
    let hint := hs.headD ([], [])
    let r := reduceList book rows ts hs.tail
    match (reduce1 book rows t hint).1 with
    | some q => (q :: r.1, r.2)
    | none => (r.1, (reduce1 book rows t hint).2 :: r.2)

def reduce (C : CQ) (hints : List Hint) : CQ :=
  let r := reduceList C.book C.aq.rows C.cubic hints
  ⟨⟨C.aq.c, C.aq.lin, C.aq.quad ++ r.1, C.aq.rows⟩, r.2.map (fun t => t.1), mkCubic 0 r.2⟩

theorem reduce1_spec (book rows : List Form) (t : Nat × Form × Form) (hint : Hint) (y : List Bool)
    (hy : rowsOK rows y = true) :
    (match (reduce1 book rows t hint).1 with
      | some q => 2 * (bn (fval q.1 y) * bn (fval q.2 y))
      | none => cubVal [(reduce1 book rows t hint).2] y) =
    2 * (bn (fval (wire book t.1) y) * (bn (fval t.2.1 y) * bn (fval t.2.2 y))) := by
  have eg := fval_addRows rows hint.1 t.2.1 y hy
  have eh := fval_addRows rows hint.2 t.2.2 y hy
  unfold reduce1
  simp only
  by_cases h1 : fEq (addRows rows hint.1 t.2.1) (wire book t.1) = true
  · rw [if_pos h1]
    simp only
    have := fval_of_fEq _ _ h1 y
    rw [eh, ← eg, this]
    generalize fval (wire book t.1) y = a
    generalize fval t.2.2 y = c
    cases a <;> cases c <;> rfl
  · rw [if_neg h1]
    by_cases h2 : fEq (addRows rows hint.2 t.2.2) (wire book t.1) = true
    · rw [if_pos h2]
      simp only
      have := fval_of_fEq _ _ h2 y
      rw [eg, ← eh, this]
      generalize fval (wire book t.1) y = a
      generalize fval t.2.1 y = c
      cases a <;> cases c <;> rfl
    · rw [if_neg h2]
      by_cases h3 : fEq (addRows rows hint.1 t.2.1) (addRows rows hint.2 t.2.2) = true
      · rw [if_pos h3]
        simp only
        have := fval_of_fEq _ _ h3 y
        rw [eg, ← eh, ← this, eg]
        generalize fval (wire book t.1) y = a
        generalize fval t.2.1 y = c
        cases a <;> cases c <;> rfl
      · rw [if_neg h3]
        simp only [cubVal, List.foldr_cons, List.foldr_nil, Nat.add_zero]
        rw [eg, eh]

theorem reduceList_spec (book rows : List Form) (y : List Bool) (hy : rowsOK rows y = true) :
    ∀ (ts : List (Nat × Form × Form)) (hs : List Hint),
      quadVal (reduceList book rows ts hs).1 y + cubVal (reduceList book rows ts hs).2 y =
        cubicVal book ts y
  | [], _ => rfl
  | t :: ts, hs => by
    have ih := reduceList_spec book rows y hy ts hs.tail
    have h1 := reduce1_spec book rows t (hs.headD ([], [])) y hy
    show quadVal (reduceList book rows (t :: ts) hs).1 y + cubVal (reduceList book rows (t :: ts) hs).2 y =
      2 * (bn (fval (wire book t.1) y) * (bn (fval t.2.1 y) * bn (fval t.2.2 y))) + cubicVal book ts y
    simp only [reduceList]
    generalize reduceList book rows ts hs.tail = r at ih ⊢
    generalize reduce1 book rows t (hs.headD ([], [])) = R at h1 ⊢
    obtain ⟨o, c⟩ := R
    cases o with
    | some q =>
      simp only [quadVal_cons] at h1 ⊢
      omega
    | none =>
      simp only at h1 ⊢
      have e : cubVal (c :: r.2) y = cubVal [c] y + cubVal r.2 y := by
        simp only [cubVal, List.foldr_cons, List.foldr_nil, Nat.add_zero]
      rw [e]
      omega

theorem reduce_correct (n : Nat) (C : CQ) (hints : List Hint) :
    cqAmp n (reduce C hints) = cqAmp n C := by
  unfold cqAmp
  apply gsum_congr
  intro y _
  unfold cqTerm reduce
  simp only
  cases hy : rowsOK C.aq.rows y
  · rfl
  · simp only [if_true]
    apply ipow_congr
    have hs := reduceList_spec C.book C.aq.rows y hy C.cubic hints
    have hm := cubicVal_mk [] (reduceList C.book C.aq.rows C.cubic hints).2 y
    simp only [List.nil_append, List.length_nil] at hm
    simp only [pval, quadVal_append]
    rw [hm]
    omega

theorem reduce_k (C : CQ) (hints : List Hint) :
    (reduce C hints).book.length = (reduceList C.book C.aq.rows C.cubic hints).2.length := by
  simp [reduce]

theorem reduce_eval (n : Nat) (C : CQ) (hints : List Hint) :
    bookedEvalCQ n (reduce C hints) = cqAmp n C := by
  rw [bookedEvalCQ_correct, reduce_correct]

def cczEqCQ : CQ :=
  ⟨⟨0, [], [], [⟨false, [true, true]⟩, ⟨false, [false, true, true]⟩]⟩, [unitF 0],
   [(0, unitF 1, unitF 2)]⟩

theorem cczEq_reduces : (reduce cczEqCQ [([0], [1, 0])]).book.length = 0 ∧
    bookedEvalCQ 3 (reduce cczEqCQ [([0], [1, 0])]) = cqAmp 3 cczEqCQ ∧
    cqAmp 3 cczEqCQ = (0, 0) := by decide

end BookedPhase.SupportAware
