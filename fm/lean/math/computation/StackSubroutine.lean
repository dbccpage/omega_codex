import computation.StackTransfers
namespace OmegaCodex.Computation.StackSubroutine

open BinaryTMClock TuringRewriting TMSequencing TMProjection PolyTimeClasses
open BinaryStackTape StackRoutines StackTransfers StackMachineSimulation

def slot0 (k : Nat) : Fin (k+4) := ⟨0,by omega⟩
def slot1 (k : Nat) : Fin (k+4) := ⟨1,by omega⟩
def slot2 (k : Nat) : Fin (k+4) := ⟨2,by omega⟩
def slot3 (k : Nat) : Fin (k+4) := ⟨3,by omega⟩

private def extractOp (k : Nat) : Table (Fin 6) (k+4) := fun q =>
  match q.val with
  | 0 => .pop (slot0 k) 5 1 2
  | 1 => .pop (slot1 k) 3 0 3
  | 2 => .pop (slot1 k) 4 0 4
  | 3 => .push (slot2 k) false 0
  | 4 => .push (slot2 k) true 0
  | _ => .stop

private def extract (k : Nat) : Routine (k+4) := table (Names.fin 6) 0 (extractOp k)

private theorem extract_step (k : Nat) (b : Bool) (d m buf : Word) (tail : List Word) :
    ∃ j, j≤3 ∧ Trace (extractOp k) 0 ((b::d)::m::buf::[]::tail) j 0
      (d::m.tail::(if m.head?=some false then buf else b::buf)::[]::tail) := by
  let op := extractOp k
  cases b <;> cases m with
  | nil =>
    exact ⟨3,by decide,.next (.pop (pre:=[]) (op:=op) (q:=0) rfl rfl)
      (.next (.empty (pre:=[d]) rfl rfl) (.next (.push (pre:=[d,[]]) (post:=[]::tail) rfl rfl) (.refl _ _)))⟩
  | cons flag mask =>
    cases flag
    · exact ⟨2,by decide,.next (.pop (pre:=[]) (op:=op) (q:=0) rfl rfl)
        (.next (.pop (pre:=[d]) rfl rfl) (.refl _ _))⟩
    · exact ⟨3,by decide,.next (.pop (pre:=[]) (op:=op) (q:=0) rfl rfl)
        (.next (.pop (pre:=[d]) rfl rfl) (.next (.push (pre:=[d,mask]) (post:=[]::tail) rfl rfl) (.refl _ _)))⟩

private theorem extract_done (k : Nat) {xs d m} (rep : Side xs d m) (buf : Word) (tail : List Word) :
    ∃ t, t≤3*xs.length+1 ∧ (extract k).Done (d::m::buf::[]::tail)
      ([]::[]::((xs.filterMap id).reverse++buf)::[]::tail) t := by
  induction xs generalizing d m buf with
  | nil =>
    obtain ⟨hd,hm⟩ := rep.lengths
    have ed : d=[] := List.length_eq_zero_iff.mp hd
    have em : m=[] := List.length_eq_zero_iff.mp (by simpa using hm)
    subst d; subst m
    exact ⟨1,by decide,(5:Fin 6),.next (.empty (pre:=[]) rfl rfl) (.refl _ _),rfl⟩
  | cons a xs ih =>
    obtain ⟨hd,_⟩ := rep.lengths
    cases d with
    | nil => exact False.elim (Nat.noConfusion hd)
    | cons b bs =>
      obtain ⟨read,rest⟩ := rep.view
      obtain ⟨j,hj,run⟩ := extract_step k b bs m buf tail
      obtain ⟨t,ht,q,rt,halt⟩ := ih rest (if m.head?=some false then buf else b::buf)
      have eq : (xs.filterMap id).reverse++(if m.head?=some false then buf else b::buf)=
          ((a::xs).filterMap id).reverse++buf := by
        change decode (some b) m.head?=a at read
        subst a
        cases m.head? with
        | none => simp [decode,List.append_assoc]
        | some flag => cases flag <;> simp [decode,List.append_assoc]
      refine ⟨j+t,by simp; omega,q,?_,halt⟩
      rw [←eq]; exact run.append rt

/-- Invoke a clean tape subroutine on stack zero. Three work stacks are
cleared at return. Stacks after those four can hold arbitrary caller data. -/
def call (p : CleanProgram) (k : Nat) : Routine (k+4) :=
  seq (simulator (Names.fin p.states) p.machine p.entry k)
    (seq (clear (slot2 k)) (seq (clear (slot3 k))
      (seq (extract k) (reverseOnto false (slot2 k) (slot0 k)))))

theorem call_done (p : CleanProgram) (x : Word) (k : Nat) (tail : List Word) :
    ∃ t, t≤32*((p.result x).2+x.length+1) ∧
      (call p k).Done (x::[]::[]::[]::tail) ((p.result x).1::[]::[]::[]::tail) t := by
  obtain ⟨q,l,r,run⟩ := p.runs x 0 0
  have rr : Side (ready p.entry x 0 0).right x [] := by simpa [ready] using Side.raw x
  obtain ⟨a,b,c,d,j,hr,hl,hj,sim,stop⟩ := simulate_run run rr (.raw []) k tail
  have first : (simulator (Names.fin p.states) p.machine p.entry k).Done (x::[]::[]::[]::tail)
      (a::b::c::d::tail) j := ⟨.run q none,sim,stop⟩
  have moveL := clear_done (slot2 k) [a,b] c (d::tail) rfl
  have moveM := clear_done (slot3 k) [a,b,[]] d tail rfl
  obtain ⟨v,hv,ex⟩ := extract_done k hr [] tail
  have bits : ((ready q (p.result x).1 l r).right.filterMap id)=(p.result x).1 := by
    simp [ready,List.filterMap_append,List.filterMap_map,Function.comp_def]
  rw [bits,List.append_nil] at ex
  have back := transfer_done false (slot2 k) (slot0 k) (fun src dest => dest::[]::src::[]::tail)
    (fun dest => ⟨[dest,[]],[]::tail,rfl,fun _ => rfl⟩)
    (fun src => ⟨[],[]::src::[]::tail,rfl,fun _ => rfl⟩) (p.result x).1.reverse []
  simp only [copyBits,Bool.false_eq_true,if_false,List.reverse_reverse,List.append_nil,
    List.length_reverse] at back
  have total := seq_done first (seq_done moveL (seq_done moveM (seq_done ex back)))
  refine ⟨_,?_,total⟩
  have space := sim.space
  simp [pack] at space
  have rightSize := hr.lengths.1
  simp [ready] at rightSize hv
  omega

end OmegaCodex.Computation.StackSubroutine
