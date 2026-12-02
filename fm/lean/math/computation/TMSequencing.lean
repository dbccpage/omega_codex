import computation.TMProjection

namespace OmegaCodex.Computation.TMSequencing

open BinaryTMClock TuringRewriting TMProjection PolyTimeClasses

/-- The head is on the blank immediately before the binary word. Blanks beyond
the occupied interval may have been visited by an earlier program. -/
def ready (q : Fin n) (w : List Bool) (l r : Nat) : Config n :=
  ⟨q,none,List.replicate l none,w.map some ++ List.replicate r none⟩

theorem ready_output (q : Fin n) (w : List Bool) (l r : Nat) : output (ready q w l r)=w := by
  have nils (k : Nat) : (List.replicate k (none : Cell)).filterMap id=[] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,ih]
  simp [output,ready,nils]

def changeState (f : Fin n → Fin m) (c : Config n) : Config m :=
  ⟨f c.q,c.head,c.left,c.right⟩

private def relabel (f : Fin n → Fin m) (a : Fin n × Stmt Cell) : Fin m × Stmt Cell :=
  (f a.1,a.2)

/-- One TM0 with disjoint finite controls. At the first halt it does one
identity write to enter the second control, preserving tape and head. -/
def chain (p : Program n) (q : Program m) (start : Fin m) : Program (n+m) :=
  fun i a => Fin.addCases (fun j => match p j a with
    | none => some (Fin.natAdd n start,.write a)
    | some cmd => some (relabel (Fin.castAdd m) cmd))
    (fun j => (q j a).map (relabel (Fin.natAdd n))) i

private theorem left_step {p : Program n} (q : Program m) (s : Fin m) {c d : Config n}
    (h : step p c=some d) :
    step (chain p q s) (changeState (Fin.castAdd m) c)=some (changeState (Fin.castAdd m) d) := by
  cases c with
  | mk i a l r =>
    cases e : p i a with
    | none => simp [step,e] at h
    | some v => obtain ⟨j,cmd⟩ := v; cases cmd <;> simp [step,e] at h <;> subst d <;>
        simp [chain,step,changeState,relabel,e]

private theorem switch {p : Program n} (q : Program m) (s : Fin m) {c : Config n}
    (h : step p c=none) :
    step (chain p q s) (changeState (Fin.castAdd m) c)=
    some ⟨Fin.natAdd n s,c.head,c.left,c.right⟩ := by
  cases c with
  | mk i a l r =>
    cases e : p i a with
    | none => simp [step,chain,changeState,e]
    | some v => obtain ⟨j,cmd⟩ := v; cases cmd <;> simp [step,e] at h

private theorem right_step (p : Program n) (q : Program m) (s : Fin m) (c : Config m) :
    step (chain p q s) (changeState (Fin.natAdd n) c) =
    (step q c).map (changeState (Fin.natAdd n)) := by
  cases c with
  | mk i a l r =>
    cases e : q i a with
    | none => simp [step,chain,changeState,e,Fin.addCases_right]
    | some v => obtain ⟨j,cmd⟩ := v; cases cmd <;>
        simp [step,chain,changeState,e,relabel,Fin.addCases_right]

private theorem right_run (p : Program n) (s : Fin m) {q : Program m} {c z k}
    (r : Run q c k z) :
    Run (chain p q s) (changeState (Fin.natAdd n) c) k (changeState (Fin.natAdd n) z) := by
  induction r with
  | stop h => exact .stop (by rw [right_step,h]; rfl)
  | advance h _ ih => exact .advance (by rw [right_step,h]; rfl) ih

private theorem chain_run {p : Program n} {q : Program m} (s : Fin m) {c z k}
    (r : Run p c k z) {v j}
    (endRun : Run q ⟨s,z.head,z.left,z.right⟩ j v) :
    Run (chain p q s) (changeState (Fin.castAdd m) c) (k+1+j) (changeState (Fin.natAdd n) v) := by
  induction r with
  | stop h => rw [Nat.zero_add,Nat.add_comm 1 j]; exact .advance (switch q s h) (right_run p s endRun)
  | @advance c d z k h _ ih =>
    have count : k+1+1+j=(k+1+j)+1 := by omega
    rw [count]; exact .advance (left_step q s h) (ih endRun)

/-- Only a machine independently certified to halt with a clean word is a
program. The specification supplies no extra transitions. Its result and exact
cost are determined by the machine and may be read from any sufficient clock. -/
structure CleanProgram where
  states : Nat
  machine : Program states
  entry : Fin states
  result : List Bool → List Bool × Nat
  runs : ∀ w l r, ∃ halt lo hi,
    Run machine (ready entry w l r) (result w).2 (ready halt (result w).1 lo hi)

def compose (q p : CleanProgram) : CleanProgram where
  states := p.states+q.states
  machine := chain p.machine q.machine q.entry
  entry := Fin.castAdd q.states p.entry
  result w := ((q.result (p.result w).1).1,(p.result w).2+1+(q.result (p.result w).1).2)
  runs w l r := by
    obtain ⟨i,lo,hi,hp⟩ := p.runs w l r
    obtain ⟨j,ll,rr,hq⟩ := q.runs (p.result w).1 lo hi
    exact ⟨Fin.natAdd p.states j,ll,rr,chain_run q.entry hp hq⟩

def model : CostModel where
  Prog := CleanProgram
  run := CleanProgram.result
  comp := compose
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    change (p.result x).2+1+(q.result (p.result x).1).2 ≤
      1*((p.result x).2+(q.result (p.result x).1).2+x.length+1)
    omega
  size_law p x := by
    obtain ⟨j,l,r,h⟩ := p.runs x 0 0
    have size := (clock_sound _ _ _ _ _ (run_clock h _ (Nat.le_refl _))).2.2
    rw [ready_output,ready_output] at size; omega

def identity : CleanProgram where
  states := 1
  machine _ _ := none
  entry := 0
  result w := (w,0)
  runs _ l r := ⟨0,l,r,.stop rfl⟩

theorem model_composition_cost (p q : CleanProgram) (w : List Bool) :
    model.steps (model.comp q p) w=model.steps p w+1+model.steps q (model.out p w) := rfl

end OmegaCodex.Computation.TMSequencing
