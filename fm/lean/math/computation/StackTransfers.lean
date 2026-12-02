import computation.StackMachineSimulation

namespace OmegaCodex.Computation.StackTransfers

open BinaryTMClock BinaryStackTape StackRoutines PolyTimeClasses

/-- The other stacks in this layout can be arbitrary. -/
def Slot (i : Fin k) (layout : Word → List Word) :=
  ∃ pre post : List Word, pre.length=i.val ∧ ∀ w, layout w=pre++w::post

theorem push_at {op : Table Q k} {q v b} (i : Fin k) (h : op q=.push i b v) {layout}
    (slot : Slot i layout) (w : Word) : Action op q (layout w) v (layout (b::w)) := by
  obtain ⟨pre,post,len,eq⟩ := slot
  rw [eq,eq]; exact .push h len

theorem read_at {op : Table Q k} {q} (i : Fin k) (f : Cell → Q) (h : op q=take i f) {layout}
    (slot : Slot i layout) (w : Word) : Action op q (layout w) (f w.head?) (layout w.tail) := by
  obtain ⟨pre,post,len,eq⟩ := slot
  rw [eq,eq]; exact read i f h pre w post len

def seq (a b : Routine k) : Routine k :=
  table (a.names.sum b.names) (.inl a.entry) (fun s => match s with
  | .inl q => match a.code q with
    | .stop => .jump (.inr b.entry)
    | i => Instr.map Sum.inl i
  | .inr q => Instr.map Sum.inr (b.code q))

theorem seq_done {a b : Routine k} {x y z j t} (first : a.Done x y j) (next : b.Done y z t) :
    (seq a b).Done x z (j+1+t) := by
  obtain ⟨u,r,hu⟩ := first
  obtain ⟨v,s,hv⟩ := next
  have pre := relabel (dst:=(seq a b).code) Sum.inl (fun q active => by
    cases h : a.code q <;> simp_all [seq,Instr.map]) r
  have post := relabel (dst:=(seq a b).code) Sum.inr (by intro _ _; rfl) s
  have mid : Action (seq a b).code (.inl u) y (.inr b.entry) y := .jump (by simp [seq,hu])
  exact ⟨Sum.inr v,(pre.append (.next mid (.refl _ _))).append post,by simp [seq,hv,Instr.map]⟩

/-- Transfer a stack onto another in reverse order. Duplicating each bit
during the transfer instead prepares the doubled-prefix pairing. -/
private def trOp (double : Bool) (src dst : Fin k) : Table (Fin 6) k := fun q =>
  match q.val with
  | 0 => .pop src 5 1 2
  | 1 => .push dst false (if double then 3 else 0)
  | 2 => .push dst true (if double then 4 else 0)
  | 3 => .push dst false 0
  | 4 => .push dst true 0
  | _ => .stop

def reverseOnto (double : Bool) (src dst : Fin k) : Routine k :=
  table (Names.fin 6) 0 (trOp double src dst)

def copyBits (twice : Bool) (w : Word) := if twice then dbl w else w

theorem transfer_done (twice : Bool) (src dst : Fin k) (F : Word → Word → List Word)
    (sourceSlot : ∀ v, Slot src (fun w => F w v)) (destSlot : ∀ w, Slot dst (F w)) (x v : Word) :
    (reverseOnto twice src dst).Done (F x v) (F [] ((copyBits twice x).reverse++v))
      ((if twice then 3 else 2)*x.length+1) := by
  let op := trOp twice src dst
  refine ⟨(5:Fin 6),?_,rfl⟩
  change Trace op 0 _ _ 5 _
  induction x generalizing v with
  | nil =>
    have act := read_at (op:=op) (q:=0) src (fun a => match a with | none => 5 | some false => 1 | some true => 2)
      rfl (sourceSlot v) []
    simpa [copyBits,dbl] using Trace.next act (.refl _ _)
  | cons b w ih =>
    have act := read_at (op:=op) (q:=0) src (fun a => match a with | none => 5 | some false => 1 | some true => 2)
      rfl (sourceSlot v) (b::w)
    cases twice <;> cases b
    all_goals
      first
      | exact (by simpa [copyBits,dbl,List.append_assoc,Nat.mul_succ] using
          Trace.next act (.next (push_at (op:=op) (q:=1) dst rfl (destSlot w) v) (ih (false::v))))
      | exact (by simpa [copyBits,dbl,List.append_assoc,Nat.mul_succ] using
          Trace.next act (.next (push_at (op:=op) (q:=2) dst rfl (destSlot w) v) (ih (true::v))))
      | exact (by simpa [copyBits,dbl,List.append_assoc,Nat.mul_succ] using
          Trace.next act (.next (push_at (op:=op) (q:=1) dst rfl (destSlot w) v)
          (.next (push_at (op:=op) (q:=3) dst rfl (destSlot w) (false::v)) (ih (false::false::v)))))
      | exact (by simpa [copyBits,dbl,List.append_assoc,Nat.mul_succ] using
          Trace.next act (.next (push_at (op:=op) (q:=2) dst rfl (destSlot w) v)
          (.next (push_at (op:=op) (q:=4) dst rfl (destSlot w) (true::v)) (ih (true::true::v)))))

end OmegaCodex.Computation.StackTransfers
