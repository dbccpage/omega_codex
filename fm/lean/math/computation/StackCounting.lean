import computation.StackTransfers
namespace OmegaCodex.Computation.StackCounting

open BinaryTMClock PolyTimeClasses BinaryStackTape StackRoutines StackTransfers

def tokens (n : Nat) : Word := List.replicate n true

private def forkOp (src tmp dst : Fin k) : Table (Fin 5) k := fun q =>
  match q.val with
  | 0 => .pop src 4 1 2
  | 1 => .push tmp false 3
  | 2 => .push tmp true 3
  | 3 => .push dst true 0
  | _ => .stop

private def forkStack (src tmp dst : Fin k) := table (Names.fin 5) 0 (forkOp src tmp dst)

def countInto (src tmp dst : Fin k) := seq (forkStack src tmp dst) (reverseOnto false tmp src)

theorem count_into (src tmp dst : Fin k) (F : Word → Word → Word → List Word)
    (source : ∀ a b, Slot src (fun w => F w a b))
    (scratch : ∀ a b, Slot tmp (fun w => F a w b))
    (target : ∀ a b, Slot dst (fun w => F a b w)) (x acc : Word) :
    (countInto src tmp dst).Done (F x [] acc) (F x [] (tokens x.length++acc)) (5*x.length+3) := by
  let op := forkOp src tmp dst
  have fork (w s z : Word) : Trace op 0 (F w s z) (3*w.length+1) 4
      (F [] (w.reverse++s) (tokens w.length++z)) := by
    induction w generalizing s z with
    | nil =>
      exact .next (read_at (op:=op) (q:=0) src (fun a => match a with | none => 4 | some false => 1 | some true => 2)
        rfl (source s z) []) (.refl _ _)
    | cons b w ih =>
      have read := read_at (op:=op) (q:=0) src (fun a => match a with | none => 4 | some false => 1 | some true => 2)
        rfl (source s z) (b::w)
      have writeC := push_at (op:=op) (q:=3) dst rfl (target w (b::s)) z
      have tail := ih (b::s) (true::z)
      have tk : tokens w.length++true::z=tokens (w.length+1)++z := by
        change List.replicate w.length true++([true]++z)=_
        rw [←List.append_assoc,←List.replicate_succ']; rfl
      rw [tk] at tail
      cases b
      · simpa [List.append_assoc,Nat.mul_succ] using Trace.next read
          (.next (push_at (op:=op) (q:=1) tmp rfl (scratch w z) s) (.next writeC tail))
      · simpa [List.append_assoc,Nat.mul_succ] using Trace.next read
          (.next (push_at (op:=op) (q:=2) tmp rfl (scratch w z) s) (.next writeC tail))
  have first : (forkStack src tmp dst).Done (F x [] acc) (F [] x.reverse (tokens x.length++acc)) (3*x.length+1) :=
    ⟨(4:Fin 5),by simpa [forkStack,op] using fork x [] acc,rfl⟩
  have next := transfer_done false tmp src (fun s d => F d s (tokens x.length++acc))
    (fun w => scratch w _) (fun w => source w _) x.reverse []
  simp only [copyBits,Bool.false_eq_true,if_false,List.reverse_reverse,List.length_reverse,List.append_nil] at next
  have run := seq_done first next
  simpa [countInto,show 3*x.length+1+1+(2*x.length+1)=5*x.length+3 by omega] using run

/-- Consume one bit for each call of the body, testing again after return. -/
def loop (i : Fin k) (body : Routine k) : Routine k :=
  table (Names.bool.sum body.names) (.inl false) (fun s => match s with
  | .inl false => .pop i (.inl true) (.inr body.entry) (.inr body.entry)
  | .inl true => .stop
  | .inr q => match body.code q with
    | .stop => .jump (.inl false)
    | cmd => Instr.map Sum.inr cmd)

theorem loop_empty (i : Fin k) (body : Routine k) {F} (slot : Slot i F) :
    (loop i body).Done (F []) (F []) 1 := by
  obtain ⟨pre,post,len,eq⟩ := slot; rw [eq]
  exact ⟨Sum.inl true,.next (.empty rfl len) (.refl _ _),rfl⟩

theorem loop_cons (i : Fin k) (body : Routine k) {F} (slot : Slot i F) (b : Bool) (w : Word)
    {y z j t} (one : body.Done (F w) y j) (tail : (loop i body).Done y z t) :
    (loop i body).Done (F (b::w)) z (j+t+2) := by
  obtain ⟨q,r,stop⟩ := one; obtain ⟨v,s,ev⟩ := tail
  have lift := relabel (dst:=(loop i body).code) Sum.inr (fun q active => by
    cases h : body.code q <;> simp_all [loop,Instr.map]) r
  have jmp : Action (loop i body).code (Sum.inr q) y (Sum.inl false) y := .jump (by simp [loop,stop])
  obtain ⟨pre,post,len,eq⟩ := slot
  have read : Action (loop i body).code (Sum.inl false) (F (b::w)) (Sum.inr body.entry) (F w) := by
    rw [eq,eq]; cases b <;> exact .pop rfl len
  have run := Trace.next read (lift.append (.next jmp s))
  exact ⟨v,by simpa [loop,show j+(t+1)+1=j+t+2 by omega] using run,ev⟩

def times (p : Routine k) : Nat → Routine k
  | 0 => skip k
  | n+1 => seq (times p n) p

end OmegaCodex.Computation.StackCounting
