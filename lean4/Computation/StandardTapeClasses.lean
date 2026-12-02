import Computation.StackMachineSimulation

/-! State-based acceptance for conventional deterministic one-head binary
Turing machines, with unrestricted final tape, head and workspace. -/
namespace OmegaCodex.Computation.StandardTapeClasses

open TuringRewriting BinaryTMClock TMProjection TMSequencing PolyTimeClasses BinaryStackTape StackRoutines
open StackMachineSimulation (Control Side)

def StateDecider (p : Program n) (start : Fin n) (accept : Fin n → Bool)
    (bound : Nat → Nat) (lang : Word → Prop) :=
  ∀ w, ∃ z t, Run p (ready start w 0 0) t z ∧ t≤bound w.length ∧ (lang w ↔ accept z.q=true)

def StandardP (lang : Word → Prop) :=
  ∃ (n : Nat) (p : Program n), ∃ start accept c d, StateDecider p start accept (fun m => c*(m+1)^d) lang

def StandardNP (lang : Word → Prop) :=
  ∃ c d v, StandardP v ∧ ∀ x, lang x ↔ ∃ y, y.length≤c*(x.length+1)^d ∧ v (tpair x y)

private abbrev Stage n := Sum (Control (Fin n)) (Bool × Fin 6)

private def outputWord (b : Bool) : Word := if b then [true] else []

private def normalize (p : Program n) (accept : Fin n → Bool) : Table (Stage n) 4
  | .inl s =>
    match StackMachineSimulation.code p 0 s with
    | .stop => match s with
      | .run q _ => .jump (.inr (accept q,0))
      | _ => .stop
    | i => Instr.map Sum.inl i
  | .inr (b,j) => match j.val with
    | 0 => .pop 0 (.inr (b,1)) (.inr (b,0)) (.inr (b,0))
    | 1 => .pop 1 (.inr (b,2)) (.inr (b,1)) (.inr (b,1))
    | 2 => .pop 2 (.inr (b,3)) (.inr (b,2)) (.inr (b,2))
    | 3 => .pop 3 (.inr (b,4)) (.inr (b,3)) (.inr (b,3))
    | 4 => if b then .push 0 true (.inr (b,5)) else .jump (.inr (b,5))
    | _ => .stop

private def normRoutine (p : Program n) (start : Fin n) (accept : Fin n → Bool) : Routine 4 :=
  table ((StackMachineSimulation.simulator (Names.fin n) p start 0).names.sum (Names.bool.prod (Names.fin 6)))
    (.inl (.run start none)) (normalize p accept)

private theorem clearAll (p : Program n) (accept : Fin n → Bool) (b : Bool) (a c d f : Word) :
    Trace (normalize p accept) (.inr (b,0)) [a,c,d,f] (a.length+c.length+d.length+f.length+5)
      (.inr (b,5)) [outputWord b,[],[],[]] := by
  let dst := normalize p accept
  have u := drop_trace (op:=dst) (.inr (b,0)) (.inr (b,1)) 0 rfl [] a [c,d,f] rfl
  have v := drop_trace (op:=dst) (.inr (b,1)) (.inr (b,2)) 1 rfl [[]] c [d,f] rfl
  have w := drop_trace (op:=dst) (.inr (b,2)) (.inr (b,3)) 2 rfl [[],[]] d [f] rfl
  have y := drop_trace (op:=dst) (.inr (b,3)) (.inr (b,4)) 3 rfl [[],[],[]] f [] rfl
  have final : Trace dst (.inr (b,4)) [[],[],[],[]] 1 (.inr (b,5)) [outputWord b,[],[],[]] := by
    cases b with
    | false => exact .next (.jump rfl) (.refl _ _)
    | true => exact .next (.push (pre:=[]) (w:=[]) (post:=[[],[],[]]) rfl rfl) (.refl _ _)
  have all := (((u.append v).append w).append y).append final
  exact (show a.length+1+(c.length+1)+(d.length+1)+(f.length+1)+1=a.length+c.length+d.length+f.length+5 by omega) ▸ all

private theorem normalize_run (p : Program n) (start : Fin n) (accept : Fin n → Bool) {w z t}
    (run : Run p (ready start w 0 0) t z) :
    ∃ steps, steps≤w.length+8*t+6 ∧
      (normRoutine p start accept).Done (cells 3 w) (cells 3 (outputWord (accept z.q))) steps := by
  have hr : Side (ready start w 0 0).right w [] := by simpa [ready] using Side.raw w
  have hl : Side (ready start w 0 0).left [] [] := .raw []
  obtain ⟨a,b,c,d,j,_,_,time,path,endH⟩ := StackMachineSimulation.simulate_run run hr hl 0 []
  have cost := path.space
  simp [pack] at cost
  have lift := relabel (dst:=normalize p accept) Sum.inl (fun q active => by
    cases h : StackMachineSimulation.code p 0 q <;> simp_all [normalize,Instr.map]) path
  have join : Action (normalize p accept) (.inl (.run z.q z.head)) [a,b,c,d] (.inr (accept z.q,0)) [a,b,c,d] :=
    .jump (by simp [normalize,endH])
  have post := clearAll p accept (accept z.q) a b c d
  refine ⟨j+(a.length+b.length+c.length+d.length+5+1),by omega,(Sum.inr (accept z.q,(5:Fin 6)) : Stage n),lift.append (.next join post),rfl⟩

private def value (p : Program n) (s : Fin n) (accept : Fin n → Bool) (limit : Nat → Nat) (w : Word) : Bool :=
  ((clock p (limit w.length) (ready s w 0 0)).map (fun z => accept z.1.q)).getD false

theorem of_standard {lang : Word → Prop} (h : StandardP lang) : InP model lang := by
  obtain ⟨n,p,s,accept,c,d,machine⟩ := h
  let bound := fun m => c*(m+1)^d
  let spec : Contract (k:=3) (normRoutine p s accept) := {
    output := fun w => outputWord (value p s accept bound w)
    limit := fun w => w.length+8*bound w.length+6
    terminates := fun w => by
      obtain ⟨z,t,r,ht,_⟩ := machine w
      obtain ⟨j,budget,done⟩ := normalize_run p s accept r
      refine ⟨j,by dsimp [bound] at ht ⊢; omega,?_⟩
      simpa [value,run_clock r _ ht,bound] using done }
  refine ⟨program _ spec,?_,?_⟩
  · exact program_poly _ spec (fun m => m+8*bound m+6)
      (polyBounded_add (polyBounded_add polyBounded_id (polyBounded_mul (polyBounded_const 8)
        (polyBounded_powBound c d))) (polyBounded_const 6)) (by intro; exact Nat.le_refl _)
  · intro w
    obtain ⟨z,t,r,ht,eq⟩ := machine w
    rw [program_output]
    change _ ↔ outputWord (value p s accept bound w)=[true]
    simp only [value,bound,run_clock r _ ht,Option.map_some,Option.getD_some]
    cases b : accept z.q <;> simp_all [outputWord]

private abbrev Check (n : Nat) := Sum (Fin n) (Fin 4)
private def states (n : Nat) := (Names.fin n).sum (Names.fin 4)

private def tagTable (p : Program n) : Machine Cell (Check n)
  | .inl q,a => match p q a with
    | none => some (.inr 0,.moveRight)
    | some (v,act) => some (.inl v,act)
  | .inr stage,a => match stage.val with
    | 0 => if a=some true then some (.inr 1,.moveRight) else some (.inr 3,.write a)
    | 1 => some (.inr (if a=none then 2 else 3),.write a)
    | _ => none

private def embed (c : Config n) : Cfg Cell (Check n) := ⟨.inl c.q,c.head,c.left,c.right⟩

private theorem runSegment {p : Program n} {c z t} (r : Run p c t z) :
    CleanProjection.Segment (tagTable p) (embed c) t (embed z) := by
  induction r with
  | stop => exact .refl _
  | @advance c d z t s _ ih =>
    apply CleanProjection.Segment.next _ ih
    obtain ⟨q,a,l,rs⟩ := c
    cases h : p q a with
    | none => simp [step,h] at s
    | some v => obtain ⟨u,act⟩ := v; cases act <;> simp [step,h] at s <;> subst d <;> simp [embed,step,tagTable,h]

private def accepted : Check n → Bool
  | .inl _ => false
  | .inr k => decide (k.val=2)

private theorem inspect {p : Program n} {q : Fin n} {y : Word} {l r : Nat}
    (stop : p q none=none) :
    ∃ z j, j≤3 ∧ Run (tagTable p) (embed (ready q y l r)) j z ∧ (accepted z.q=true ↔ y=[true]) := by
  have first : step (tagTable p) (embed (ready q y l r))=
      some ⟨.inr 0,(y.map some++List.replicate r none).headD none,none::List.replicate l none,
        (y.map some++List.replicate r none).tail⟩ := by simp [step,embed,ready,tagTable,stop,show (default : Cell)=none by rfl]
  cases y with
  | nil =>
    cases r <;> exact ⟨_,2,by decide,.advance first (.advance rfl (.stop rfl)),by change false=true ↔ ([]:Word)=[true]; decide⟩
  | cons a rest =>
    cases a with
    | false => exact ⟨_,2,by decide,.advance first (.advance rfl (.stop rfl)),by change false=true ↔ _; simp⟩
    | true =>
      cases rest with
      | nil => cases r <;> exact ⟨_,3,by decide,.advance first (.advance rfl (.advance rfl (.stop rfl))),by change true=true ↔ ([true]:Word)=[true]; decide⟩
      | cons b rest => exact ⟨_,3,by decide,.advance first (.advance rfl (.advance rfl (.stop rfl))),by change false=true ↔ _; simp⟩

private theorem with_end {p : Machine Cell Q} {c d z t j}
    (seg : CleanProjection.Segment p c t d) (endR : Run p d j z) : Run p c (t+j) z := by
  induction seg with
  | refl => simpa using endR
  | next h _ ih => rw [Nat.succ_add]; exact .advance h (ih endR)

theorem to_standard {lang : Word → Prop} (h : InP model lang) : StandardP lang := by
  obtain ⟨p,⟨c,d,bound⟩,dec⟩ := h
  let ns := states p.states
  let tick := polyBounded_add (polyBounded_powBound c d) (polyBounded_const 3)
  obtain ⟨c',d',hb⟩ := tick
  refine ⟨ns.all.length,numbered ns (tagTable p.machine),ns.number (.inl p.entry),
    (fun q => accepted ns.all[q.val]),c',d',?_⟩
  intro w
  obtain ⟨q,l,r,run⟩ := p.runs w 0 0
  have hstop : p.machine q none=none := by
    have eq : step p.machine (ready q (p.result w).1 l r)=none := by
      have terminal {a b k} (h : Run p.machine a k b) : step p.machine b=none := by
        induction h with | stop s => exact s | advance _ _ ih => exact ih
      exact terminal run
    cases h : p.machine q none with
    | none => rfl
    | some v => obtain ⟨s,act⟩ := v; cases act <;> simp [step,ready,h] at eq
  obtain ⟨z,j,hj,ending,verdict⟩ := inspect (y:=(p.result w).1) (l:=l) (r:=r) hstop
  have result := number_run ns (with_end (runSegment run) ending)
  have cap := bound w
  change (p.result w).2≤_ at cap
  refine ⟨_,_,result,Nat.le_trans (by dsimp; omega) (hb w.length),?_⟩
  change _ ↔ accepted ns.all[(ns.number z.q).val]=true
  rw [ns.lookup]; exact (dec w).trans verdict.symm

theorem p_iff (lang : Word → Prop) : InP model lang ↔ StandardP lang :=
  ⟨to_standard,of_standard⟩

theorem np_iff (lang : Word → Prop) : NP model tpair lang ↔ StandardNP lang := by
  constructor
  · rintro ⟨c,d,v,h,dec⟩; exact ⟨c,d,v,to_standard h,dec⟩
  · rintro ⟨c,d,v,h,dec⟩; exact ⟨c,d,v,of_standard h,dec⟩

end OmegaCodex.Computation.StandardTapeClasses
