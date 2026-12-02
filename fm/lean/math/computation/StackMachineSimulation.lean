import computation.StackRoutines

/-! Simulate the three-symbol tape faithfully on four binary stacks. The
unvisited part of the input has an implicit presence bit of one. -/
namespace OmegaCodex.Computation.StackMachineSimulation

open TuringRewriting BinaryTMClock TMProjection PolyTimeClasses BinaryStackTape StackRoutines

inductive Side : List Cell → Word → Word → Prop
  | raw (w : Word) : Side (w.map some) w []
  | cons (a : Cell) {xs data mask} : Side xs data mask →
    Side (a::xs) (a.getD false::data) (a.isSome::mask)

def decode (data mask : Cell) := if mask=some false then none else data

theorem Side.view {xs data mask} (h : Side xs data mask) :
    decode data.head? mask.head?=xs.headD none ∧ Side xs.tail data.tail mask.tail := by
  cases h with
  | raw =>
    cases data with
    | nil => exact ⟨rfl,.raw []⟩
    | cons b w => exact ⟨rfl,.raw w⟩
  | cons a h => cases a <;> exact ⟨rfl,h⟩

theorem Side.lengths {xs data mask} (h : Side xs data mask) :
    data.length=xs.length ∧ mask.length≤xs.length := by
  induction h <;> simp_all

inductive Control (Q : Type)
  | run (q : Q) (head : Cell)
  | pushMask (d : Bool) (q : Q) (present : Bool)
  | readData (d : Bool) (q : Q)
  | readMask (d : Bool) (q : Q) (data : Cell)
  deriving DecidableEq

private def codes (qs : Names Q) : Names (Control Q) :=
  let tags := qs.prod ((Names.fin 4).prod (Names.bool.prod Names.bool.option))
  tags.map (fun (q,s,d,a) => match s.val with
    | 0 => .run q a | 1 => .pushMask d q (a.getD false) | 2 => .readData d q | _ => .readMask d q a)
    (by intro s; cases s with
        | run q a => exact ⟨(q,0,false,a),rfl⟩
        | pushMask d q b => exact ⟨(q,1,d,some b),rfl⟩
        | readData d q => exact ⟨(q,2,d,none),rfl⟩
        | readMask d q a => exact ⟨(q,3,d,a),rfl⟩)

private def dataSlot (rightSide : Bool) : Fin (k+4) := if rightSide then ⟨0,by omega⟩ else ⟨2,by omega⟩
private def maskSlot (rightSide : Bool) : Fin (k+4) := if rightSide then ⟨1,by omega⟩ else ⟨3,by omega⟩

private def move (dir : Bool) (q : Q) (a : Cell) : Instr (Control Q) (k+4) :=
  .push (dataSlot (!dir)) (a.getD false) (.pushMask dir q a.isSome)

def code (m : Machine Cell Q) (k : Nat) : Table (Control Q) (k+4)
  | .run q a => match m q a with
    | none => .stop
    | some (v,.write b) => .jump (.run v b)
    | some (v,.moveLeft) => move false v a
    | some (v,.moveRight) => move true v a
  | .pushMask d q b => .push (maskSlot (!d)) b (.readData d q)
  | .readData d q => take (dataSlot d) (.readMask d q)
  | .readMask d q v => take (maskSlot d) (fun present => .run q (decode v present))

def simulator [DecidableEq Q] (names : Names Q) (m : Machine Cell Q) (q : Q) (k : Nat) : Routine (k+4) :=
  table (codes names) (.run q none) (code m k)

theorem transition {m : Machine Cell Q} {c u} (stepEq : step m c=some u)
    {rd rm ld lm : Word} (hr : Side c.right rd rm) (hl : Side c.left ld lm)
    (k : Nat) (tail : List Word) :
    ∃ rd' rm' ld' lm' t,
      Side u.right rd' rm' ∧ Side u.left ld' lm' ∧ t≤4 ∧
      Trace (code m k) (.run c.q c.head) (rd::rm::ld::lm::tail) t
        (.run u.q u.head) (rd'::rm'::ld'::lm'::tail) := by
  obtain ⟨q,a,l,r⟩ := c
  cases h : m q a with
  | none => simp [step,h] at stepEq
  | some ins =>
    obtain ⟨v,s⟩ := ins
    cases s with
    | write b =>
      simp only [step,h,Option.some.injEq] at stepEq; subst u
      exact ⟨rd,rm,ld,lm,1,hr,hl,by decide,.next (.jump (by simp [code,h])) (.refl _ _)⟩
    | moveRight =>
      simp only [step,h,Option.some.injEq] at stepEq; subst u
      obtain ⟨head,side⟩ := hr.view
      refine ⟨rd.tail,rm.tail,a.getD false::ld,a.isSome::lm,4,side,.cons a hl,by decide,?_⟩
      change Trace (code m k) (.run q a) _ _ (.run v (r.headD none)) _
      rw [←head]
      apply Trace.next (Action.push (i:=dataSlot false) (b:=a.getD false) (v:=.pushMask true v a.isSome) (pre:=[rd,rm]) (post:=lm::tail) (by simp [code,h,move]) rfl)
      apply Trace.next (Action.push (op:=code m k) (q:=.pushMask true v a.isSome) (i:=maskSlot false) (pre:=[rd,rm,a.getD false::ld]) (post:=tail) rfl rfl)
      apply Trace.next (read (op:=code m k) (q:=.readData true v) (dataSlot true) (.readMask true v) rfl [] rd _ rfl)
      apply Trace.next (read (op:=code m k) (q:=.readMask true v rd.head?) (maskSlot true) (fun p => .run v (decode rd.head? p)) rfl [rd.tail] rm _ rfl)
      exact .refl _ _
    | moveLeft =>
      simp only [step,h,Option.some.injEq] at stepEq; subst u
      obtain ⟨head,side⟩ := hl.view
      refine ⟨a.getD false::rd,a.isSome::rm,ld.tail,lm.tail,4,.cons a hr,side,by decide,?_⟩
      change Trace (code m k) (.run q a) _ _ (.run v (l.headD none)) _
      rw [←head]
      apply Trace.next (Action.push (i:=dataSlot true) (b:=a.getD false) (v:=.pushMask false v a.isSome) (pre:=[]) (post:=rm::ld::lm::tail) (by simp [code,h,move]) rfl)
      apply Trace.next (Action.push (op:=code m k) (q:=.pushMask false v a.isSome) (i:=maskSlot true) (pre:=[a.getD false::rd]) (post:=ld::lm::tail) rfl rfl)
      apply Trace.next (read (op:=code m k) (q:=.readData false v) (dataSlot false) (.readMask false v) rfl [a.getD false::rd,a.isSome::rm] ld _ rfl)
      apply Trace.next (read (op:=code m k) (q:=.readMask false v ld.head?) (maskSlot false) (fun p => .run v (decode ld.head? p)) rfl [a.getD false::rd,a.isSome::rm,ld.tail] lm _ rfl)
      exact .refl _ _

theorem simulate_run {m : Machine Cell Q} {c z n} (r : Run m c n z)
    {rd rm ld lm : Word} (hr : Side c.right rd rm) (hl : Side c.left ld lm)
    (k : Nat) (tail : List Word) :
    ∃ rd' rm' ld' lm' t, Side z.right rd' rm' ∧ Side z.left ld' lm' ∧ t≤4*n ∧
      Trace (code m k) (.run c.q c.head) (rd::rm::ld::lm::tail) t
        (.run z.q z.head) (rd'::rm'::ld'::lm'::tail) ∧ (code m k (.run z.q z.head))=.stop := by
  induction r generalizing rd rm ld lm with
  | stop halted =>
    refine ⟨rd,rm,ld,lm,0,hr,hl,by decide,.refl _ _,?_⟩
    unfold step at halted
    split at halted
    · rename_i eq; simp [code,eq]
    all_goals contradiction
  | advance st _ ih =>
    obtain ⟨_,_,_,_,j,h₁,h₂,cost,first⟩ := transition st hr hl k tail
    obtain ⟨a,b,c,d,t,ar,al,tc,last,endH⟩ := ih h₁ h₂
    exact ⟨a,b,c,d,j+t,ar,al,by omega,first.append last,endH⟩

end OmegaCodex.Computation.StackMachineSimulation
