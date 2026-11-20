import Computation.TMSequencing

namespace OmegaCodex.Computation.TMClassCorrespondence

open BinaryTMClock TuringRewriting TMProjection TMSequencing PolyTimeClasses

private theorem padded_run {p : Program n} {c d z k} (h : Run p c k z) (eq : CfgEq c d) :
    ∃ z', Run p d k z' ∧ CfgEq z z' := by
  induction h generalizing d with
  | stop halted => exact ⟨d,.stop (step_congr_none eq halted),eq⟩
  | advance step _ ih =>
    obtain ⟨d',h',eq'⟩ := step_congr eq step
    obtain ⟨z',run,he⟩ := ih eq'
    exact ⟨z',.advance h' run,he⟩

private theorem blanks {xs : List Cell} (h : BlankEq [] xs) :
    xs=List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := h.headD_tail
    change none=a at head
    change BlankEq [] xs at tail
    rw [List.length_cons,List.replicate_succ,←head]
    exact congrArg (none :: ·) (ih tail)

private theorem shape (w : List Bool) (xs : List Cell) (h : BlankEq (w.map some) xs) :
    ∃ r, xs=w.map some ++ List.replicate r none := by
  induction w generalizing xs with
  | nil => exact ⟨xs.length,blanks h⟩
  | cons b w ih =>
    obtain ⟨head,tail⟩ := h.headD_tail
    cases xs with
    | nil => cases head
    | cons a xs =>
      change some b=a at head
      obtain ⟨r,eq⟩ := ih xs tail
      exact ⟨r,by simp [eq,←head]⟩

private theorem initial_pad (q : Fin n) (w : List Bool) (l r : Nat) :
    CfgEq (ready q w 0 0) (ready q w l r) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact blankEq_pad [] l
  · simpa [ready,show (default : Cell)=none from rfl] using blankEq_pad (w.map some) r

private theorem ready_shape {q : Fin n} {w : List Bool} {l r} {z : Config n}
    (h : CfgEq (ready q w l r) z) :
    ∃ l' r', z=ready q w l' r' := by
  obtain ⟨state,head,left,right⟩ := (initial_pad q w l r).trans_of h
  obtain ⟨r',hr⟩ := shape w z.right (by simpa [ready] using right)
  have hl := blanks (xs:=z.left) left
  obtain ⟨s,a,L,R⟩ := z
  exact ⟨L.length,r',by cases state; cases head; simp only [ready]; congr⟩

/-- Transfer a complete input/output trace between any amounts of blank
padding. The output word and number of transitions stay the same. -/
theorem padded_io {p : Program n} {s q : Fin n} {w y l r lo hi k}
    (h : Run p (ready s w l r) k (ready q y lo hi)) (l' r' : Nat) :
    ∃ lo' hi', Run p (ready s w l' r') k (ready q y lo' hi') := by
  have same := (initial_pad s w l r).symm_of.trans_of (initial_pad s w l' r')
  obtain ⟨z,run,eq⟩ := padded_run h same
  obtain ⟨lo',hi',rfl⟩ := ready_shape eq
  exact ⟨lo',hi',run⟩

/-- A single finite-state, one-tape deterministic machine terminates on every
input in the polynomial clock, in the clean output convention. There is no
cost model or externally supplied run function in this definition. -/
def TimedDecider (n : Nat) (p : Program n) (entry : Fin n) (bound : Nat → Nat)
    (language : List Bool → Prop) :=
  ∀ w, ∃ q y l r k, Run p (ready entry w 0 0) k (ready q y l r) ∧
    k≤bound w.length ∧ (language w ↔ y=[true])

def MachineP (language : List Bool → Prop) :=
  ∃ (n : Nat) (p : Program n) (entry : Fin n) (c k : Nat),
    TimedDecider n p entry (fun size => c*(size+1)^k) language

private def clockResult (p : Program n) (entry : Fin n) (bound : Nat → Nat) (w : List Bool) :=
  ((clock p (bound w.length) (ready entry w 0 0)).map
    (fun z => (output z.1,z.2))).getD ([],0)

private theorem clockResult_eq {p : Program n} {q s : Fin n} {w y : List Bool} {l r k}
    {bound : Nat → Nat} (h : Run p (ready s w 0 0) k (ready q y l r)) (hk : k≤bound w.length) :
    clockResult p s bound w=(y,k) := by
  simp [clockResult,run_clock h _ hk,ready_output]

private def packaged {p : Program n} {s : Fin n} {bound lang}
    (h : TimedDecider n p s bound lang) : CleanProgram where
  states := n
  machine := p
  entry := s
  result := clockResult p s bound
  runs w l r := by
    obtain ⟨q,y,lo,hi,k,run,hk,_⟩ := h w
    have read := clockResult_eq run hk
    obtain ⟨z',path,eq⟩ := padded_run run (initial_pad s w l r)
    obtain ⟨l',r',rfl⟩ := ready_shape eq
    exact ⟨q,l',r',by rw [read]; exact path⟩

theorem p_iff (lang : List Bool → Prop) : InP model lang ↔ MachineP lang := by
  constructor
  · rintro ⟨program,⟨c,k,budget⟩,decides⟩
    refine ⟨_,program.machine,program.entry,c,k,?_⟩
    intro w
    obtain ⟨q,l,r,run⟩ := program.runs w 0 0
    exact ⟨q,(program.result w).1,l,r,(program.result w).2,run,budget w,decides w⟩
  · rintro ⟨n,p,s,c,k,h⟩
    refine ⟨packaged h,⟨c,k,?_⟩,?_⟩
    · intro w; obtain ⟨_,_,_,_,_,run,hk,_⟩ := h w
      change (clockResult p s _ w).2≤_; rw [clockResult_eq run hk]; exact hk
    · intro w; obtain ⟨_,_,_,_,_,run,hk,dec⟩ := h w
      change _ ↔ (clockResult p s _ w).1=_; rw [clockResult_eq run hk]; exact dec

/-- A single verifier works at every input and certificate length. The clock
charges the entire encoded pair and the certificate bound charges its bits. -/
def MachineNP (language : List Bool → Prop) :=
  ∃ c k, ∃ verifier : List Bool → Prop, MachineP verifier ∧
    ∀ x, language x ↔ ∃ y, y.length≤c*(x.length+1)^k ∧ verifier (tpair x y)

theorem np_iff (lang : List Bool → Prop) : NP model tpair lang ↔ MachineNP lang := by
  constructor
  · rintro ⟨c,k,v,hv,hw⟩; exact ⟨c,k,v,(p_iff v).mp hv,hw⟩
  · rintro ⟨c,k,v,hv,hw⟩; exact ⟨c,k,v,(p_iff v).mpr hv,hw⟩

end OmegaCodex.Computation.TMClassCorrespondence
