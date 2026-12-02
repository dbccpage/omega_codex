import computation.BinaryStackTape

namespace OmegaCodex.Computation.StackRoutines

open BinaryStackTape PolyTimeClasses BinaryTMClock

def Instr.map (f : A → B) : Instr A k → Instr B k
  | .stop => .stop
  | .jump a => .jump (f a)
  | .push i b a => .push i b (f a)
  | .pop i e a b => .pop i (f e) (f a) (f b)

/-- A subroutine can change its halted instruction when it is linked. All
enabled stack actions and their costs are preserved by state relabelling. -/
theorem relabel {op : Table A k} {dst : Table B k} (f : A → B)
    (enabled : ∀ q, op q≠.stop → dst (f q)=Instr.map f (op q))
    {q u v w t} (r : Trace op q u t v w) : Trace dst (f q) u t (f v) w := by
  induction r with
  | refl => exact .refl _ _
  | next a _ ih =>
    apply Trace.next _ ih
    cases a with
    | jump h => exact .jump (by rw [enabled _ (by simp [h]),h]; rfl)
    | push h i => exact .push (by rw [enabled _ (by simp [h]),h]; rfl) i
    | @pop i e z o b w pre post h eq =>
      cases b <;> exact .pop (by rw [enabled _ (by simp [h]),h]; rfl) eq
    | empty h i => exact .empty (by rw [enabled _ (by simp [h]),h]; rfl) i

def Names.sigma (labels : Names A) (families : (a : A) → Names (F a)) : Names (Sigma F) :=
  ⟨labels.all.flatMap (fun a => (families a).all.map (Sigma.mk a)),fun ⟨a,v⟩ =>
    List.mem_flatMap.mpr ⟨a,labels.covers a,List.mem_map.mpr ⟨v,(families a).covers v,rfl⟩⟩⟩

/-- Link a finite family of finite-control subroutines. A terminal state
selects the next entry or terminates the complete program. -/
def link [DecidableEq L] (labels : Names L) (first : L) (blocks : L → Routine k)
    (exit : (l : L) → (blocks l).State → Option L) : Routine k where
  State := (l : L) × (blocks l).State
  decEq := inferInstance
  names := Names.sigma labels (fun l => (blocks l).names)
  entry := ⟨first,(blocks first).entry⟩
  code s := match (blocks s.1).code s.2 with
    | .stop => match exit s.1 s.2 with
      | none => .stop
      | some l => .jump ⟨l,(blocks l).entry⟩
    | .jump q => .jump ⟨s.1,q⟩
    | .push i b q => .push i b ⟨s.1,q⟩
    | .pop i e f t => .pop i ⟨s.1,e⟩ ⟨s.1,f⟩ ⟨s.1,t⟩

theorem linked [DecidableEq L] (names : Names L) (first : L) (B : L → Routine k)
    (exit : (l : L) → (B l).State → Option L) {l : L} {a x t q y}
    (r : Trace (B l).code a x t q y) :
    Trace (link names first B exit).code ⟨l,a⟩ x t ⟨l,q⟩ y := by
  apply relabel (fun q => Sigma.mk l q) _ r
  intro q active
  cases h : (B l).code q <;> simp_all [link,Instr.map]

theorem transfer [DecidableEq L] (ns : Names L) (f : L) (B : L → Routine k)
    (exit : (l : L) → (B l).State → Option L) {l j : L} {a x t q y}
    (r : Trace (B l).code a x t q y) (stop : (B l).code q=.stop) (next : exit l q=some j) :
    Trace (link ns f B exit).code ⟨l,a⟩ x (t+1) ⟨j,(B j).entry⟩ y := by
  exact Trace.append (linked ns f B exit r)
    (.next (.jump (by simp [link,stop,next])) (.refl _ _))

theorem stopped [DecidableEq L] (ns : Names L) (f : L) (B : L → Routine k)
    (exit : (l : L) → (B l).State → Option L) {l : L} {q}
    (stop : (B l).code q=.stop) (last : exit l q=none) :
    (link ns f B exit).code ⟨l,q⟩=.stop := by simp [link,stop,last]

/-- A decidable finite controller, one entry, and a regular one-step
instruction table give an executable routine. -/
abbrev table [deq : DecidableEq Q] (qs : Names Q) (entry : Q) (op : Table Q k) : Routine k :=
  ⟨Q,deq,qs,entry,op⟩

def skip (k : Nat) : Routine k := table Names.bool false (fun _ => .stop)

def push (i : Fin k) (b : Bool) : Routine k :=
  table Names.bool false (fun done => if done then .stop else .push i b true)

abbrev testPop (i : Fin k) : Routine k :=
  table (Names.fin 4) 0 (fun q => if q=0 then .pop i 1 2 3 else .stop)

theorem skip_done (s : List Word) : (skip k).Done s s 0 := ⟨false,.refl _ _,rfl⟩

theorem push_done (pre post : List Word) (w : Word) (b : Bool) (i : Fin k)
    (h : pre.length=i.val) : (push i b).Done (pre++w::post) (pre++(b::w)::post) 1 :=
  ⟨true,.next (.push rfl h) (.refl _ _),rfl⟩

theorem pop_bit (pre post : List Word) (w : Word) (b : Bool) (i : Fin k) (h : pre.length=i.val) :
    Trace (testPop i).code 0 (pre++(b::w)::post) 1 (if b then 3 else 2) (pre++w::post) :=
  .next (.pop rfl h) (.refl _ _)

theorem pop_empty (pre post : List Word) (i : Fin k) (h : pre.length=i.val) :
    Trace (testPop i).code 0 (pre++[]::post) 1 1 (pre++[]::post) :=
  .next (.empty rfl h) (.refl _ _)

def take (i : Fin k) (f : Option Bool → Q) : Instr Q k :=
  .pop i (f none) (f (some false)) (f (some true))

theorem read {op : Table Q k} {q : Q} (i : Fin k) (f : Cell → Q) (hop : op q=take i f)
    (pre : List Word) (w : Word) (post : List Word) (h : pre.length=i.val) :
    Action op q (pre++w::post) (f w.head?) (pre++w.tail::post) := by
  cases w with
  | nil => exact .empty hop h
  | cons b w => cases b <;> exact .pop hop h

/-- A finite list of cells processed on a particular stack can be dropped
without disturbing any other stack. -/
def clear (i : Fin k) : Routine k := table Names.bool false
  (fun done => if done then .stop else .pop i true false false)

theorem clear_done (i : Fin k) (pre : List Word) (w : Word) (post : List Word)
    (h : pre.length=i.val) : (clear i).Done (pre++w::post) (pre++[]::post) (w.length+1) := by
  refine ⟨true,?_,rfl⟩
  induction w with
  | nil => exact .next (.empty rfl h) (.refl _ _)
  | cons b w ih => cases b <;> exact .next (.pop rfl h) ih

theorem drop_trace {op : Table Q k} (q next : Q) (i : Fin k)
    (instr : op q=.pop i next q q) (pre : List Word) (w : Word) (post : List Word)
    (h : pre.length=i.val) : Trace op q (pre++w::post) (w.length+1) next (pre++[]::post) := by
  induction w with
  | nil => exact .next (.empty instr h) (.refl _ _)
  | cons b w ih => cases b <;> exact .next (.pop instr h) ih

end OmegaCodex.Computation.StackRoutines
