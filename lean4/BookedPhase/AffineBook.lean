import BookedPhase.Clifford

/-!
# Booked-phase Round 3: booking affine forms

Core Lean only. A `CQ` is an AQ part plus cubic terms `2[ℓ_i][g][h]` with booked affine forms
`ℓ_i`. Branch `s` adds the rows `ℓ_i = s_i`; every branch is AQ and the branches partition the cube.
Main theorem: `bookedEvalCQ_correct`.
-/

namespace BookedPhase.AffineBook
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford

structure CQ where
  aq : AQ
  book : List Form
  cubic : List (Nat × Form × Form)

def cubicVal (book : List Form) (l : List (Nat × Form × Form)) (y : List Bool) : Nat :=
  l.foldr (fun t acc =>
    2 * (bn (fval (wire book t.1) y) * (bn (fval t.2.1 y) * bn (fval t.2.2 y))) + acc) 0

def cqTerm (C : CQ) (y : List Bool) : GI :=
  if rowsOK C.aq.rows y then ipow (pval C.aq y + cubicVal C.book C.cubic y) else gzero

def cqAmp (n : Nat) (C : CQ) : GI := gsum (allVecs n) (cqTerm C)

def branch (C : CQ) (s : List Bool) : AQ :=
  ⟨C.aq.c, C.aq.lin,
   C.aq.quad ++ (C.cubic.filter (fun t => getB s t.1)).map (fun t => t.2),
   queryRows C.book s ++ C.aq.rows⟩

def bookedEvalCQ (n : Nat) (C : CQ) : GI :=
  gsum (allVecs C.book.length) (fun s => eval n (branch C s))

theorem gsum_zero {α : Type} (l : List α) : gsum l (fun _ => gzero) = gzero := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [gsum, ih, gzero_add]

theorem gsum_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → GI) :
    gsum l1 (fun a => gsum l2 (f a)) = gsum l2 (fun b => gsum l1 (fun a => f a b)) := by
  induction l1 with
  | nil => simp only [gsum]; exact (gsum_zero l2).symm
  | cons a as ih =>
    simp only [gsum]
    rw [ih, gsum_add]

theorem gsum_delta : ∀ (book : List Form) (y : List Bool) (G : List Bool → GI),
    gsum (allVecs book.length) (fun s => if weq book y s then G s else gzero) =
      G (book.map (fun f => fval f y))
  | [], y, G => by
    simp only [List.length_nil, allVecs, gsum, List.map_nil]
    rw [gadd_zero]; rfl
  | f :: fs, y, G => by
    simp only [List.length_cons, allVecs, gsum_append, gsum_map, List.map_cons]
    have ih0 := gsum_delta fs y (fun s => G (false :: s))
    have ih1 := gsum_delta fs y (fun s => G (true :: s))
    have e : ∀ b : Bool, (fun s => if weq (f :: fs) y (b :: s) then G (b :: s) else gzero) =
        (fun s => if (fval f y == b) then (if weq fs y s then G (b :: s) else gzero) else gzero) := by
      intro b; funext s
      show (if ((fval f y == b) && weq fs y s) = true then G (b :: s) else gzero) = _
      cases (fval f y == b) <;> cases weq fs y s <;> rfl
    rw [e false, e true]
    cases hv : fval f y
    · simp only [beq_self_eq_true, if_true, Bool.false_eq_true, beq_false, Bool.not_false,
        if_false]
      rw [ih0]
      rw [show (fun s => if (false == true) = true then (if weq fs y s = true then G (true :: s) else gzero)
          else gzero) = (fun _ => gzero) from rfl, gsum_zero, gadd_zero]
    · simp only [beq_self_eq_true, if_true]
      rw [ih1, show (true == false) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [gsum_zero, gzero_add]

theorem quadVal_filter (book : List Form) (l : List (Nat × Form × Form)) (s y : List Bool)
    (hs : ∀ i, getB s i = fval (wire book i) y) :
    quadVal ((l.filter (fun t => getB s t.1)).map (fun t => t.2)) y = cubicVal book l y := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    simp only [cubicVal, List.foldr_cons] at ih ⊢
    rw [← ih, List.filter_cons, hs]
    cases fval (wire book t.1) y
    · simp [bn]
    · simp only [if_true, List.map_cons, quadVal_cons]
      simp [bn]

theorem getB_map_fval (book : List Form) (y : List Bool) (i : Nat) :
    getB (book.map (fun f => fval f y)) i = fval (wire book i) y := by
  unfold getB wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases book[i]? with
  | none => simp [fval_zero]
  | some f => simp

theorem rowsOK_append (a b : List Form) (y : List Bool) :
    rowsOK (a ++ b) y = (rowsOK a y && rowsOK b y) := by
  simp [rowsOK, List.all_append]

/-- AFFINE BOOKING IS EXACT. -/
theorem bookedEvalCQ_correct (n : Nat) (C : CQ) : bookedEvalCQ n C = cqAmp n C := by
  unfold bookedEvalCQ cqAmp
  simp only [eval_correct, aqAmp]
  rw [gsum_comm]
  apply gsum_congr
  intro y _
  have key : ∀ s, s ∈ allVecs C.book.length →
      aterm (branch C s) y =
        (if weq C.book y s then
          (if rowsOK C.aq.rows y then
            ipow (pval C.aq y + quadVal ((C.cubic.filter (fun t => getB s t.1)).map (fun t => t.2)) y)
          else gzero) else gzero) := by
    intro s hs
    have hl := length_of_mem_allVecs _ s hs
    unfold aterm branch
    simp only [rowsOK_append, rowsOK_query C.book s y hl.symm, pval, quadVal_append]
    cases weq C.book y s <;> cases rowsOK C.aq.rows y <;> simp [Nat.add_assoc]
  rw [gsum_congr _ _ _ key]
  rw [gsum_delta C.book y (fun s => if rowsOK C.aq.rows y then
      ipow (pval C.aq y + quadVal ((C.cubic.filter (fun t => getB s t.1)).map (fun t => t.2)) y)
    else gzero)]
  unfold cqTerm
  rw [quadVal_filter C.book C.cubic _ y (getB_map_fval C.book y)]

theorem branch_count (C : CQ) : (allVecs C.book.length).length = 2 ^ C.book.length :=
  length_allVecs _

def hiddenCCZ : CQ := ⟨⟨0, [], [], []⟩, [⟨false, [true, true]⟩], [(0, ⟨false, [false, true]⟩, ⟨false, [false, false, true]⟩)]⟩

theorem hiddenCCZ_value : bookedEvalCQ 3 hiddenCCZ = (6, 0) ∧ cqAmp 3 hiddenCCZ = (6, 0) := by
  decide

def sharedCCZ : CQ := ⟨⟨0, [], [], []⟩, [unitF 0], [(0, unitF 1, unitF 2), (0, unitF 3, unitF 4)]⟩
theorem sharedCCZ_value : bookedEvalCQ 5 sharedCCZ = cqAmp 5 sharedCCZ ∧
    cqAmp 5 sharedCCZ = (20, 0) := by decide

end BookedPhase.AffineBook
