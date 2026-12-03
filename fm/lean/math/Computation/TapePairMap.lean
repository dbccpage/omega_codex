import Computation.StackSubroutine
namespace OmegaCodex.Computation.TapePairMap

open BinaryTMClock TMSequencing PolyTimeClasses BinaryStackTape StackRoutines StackTransfers StackSubroutine

def i0 (k : Nat) : Fin (k+6) := ⟨0,by omega⟩
def i4 (k : Nat) : Fin (k+6) := ⟨4,by omega⟩
def i5 (k : Nat) : Fin (k+6) := ⟨5,by omega⟩

private def splitOp (k : Nat) : Table (Fin 6) (k+6) := fun q =>
  match q.val with
  | 0 => .pop (i0 k) 5 1 2
  | 1 => .pop (i0 k) 5 3 5
  | 2 => .pop (i0 k) 5 5 4
  | 3 => .push (i5 k) false 0
  | 4 => .push (i5 k) true 0
  | _ => .stop

private def splitting (k : Nat) := table (Names.fin 6) 0 (splitOp k)
def frame (x y tmp : Word) (tail : List Word) := x::[]::[]::[]::y::tmp::tail

private theorem split_done (k : Nat) (w acc : Word) (tail : List Word) :
    ∃ t, t≤3*w.length+1 ∧ (splitting k).Done (frame w [] acc tail)
      (frame (dec w).2 [] ((dec w).1.reverse++acc) tail) t := by
  let op := splitOp k
  match w with
  | [] => exact ⟨1,by decide,(5:Fin 6),.next (.empty (pre:=[]) rfl rfl) (.refl _ _),rfl⟩
  | [a] =>
    cases a <;> exact ⟨2,by decide,(5:Fin 6),.next (.pop (pre:=[]) rfl rfl)
      (.next (.empty (pre:=[]) rfl rfl) (.refl _ _)),rfl⟩
  | a::b::w =>
    by_cases eq : a=b
    · subst b
      obtain ⟨t,ht,q,r,stop⟩ := split_done k w (a::acc) tail
      refine ⟨t+3,by simp; omega,q,?_,stop⟩
      cases a <;> simpa [frame,op,splitting,dec,List.append_assoc] using
        (Trace.next (op:=op) (Action.pop (pre:=[]) (q:=0) (w:=_::w) rfl rfl)
          (.next (Action.pop (pre:=[]) (w:=w) rfl rfl)
            (.next (Action.push (pre:=[w,[],[],[],[]]) (post:=tail) rfl rfl) r)))
    · cases a <;> cases b <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true]
      all_goals first | contradiction | exact ⟨2,by simp; omega,(5:Fin 6),.next (.pop (pre:=[]) rfl rfl)
        (.next (.pop (pre:=[]) rfl rfl) (.refl _ _)),rfl⟩

def parse (k : Nat) := seq (splitting k) (seq (reverseOnto false (i0 k) (i4 k))
    (reverseOnto false (i5 k) (i0 k)))

private theorem src0 (k : Nat) (y tmp : Word) (tail) : Slot (i0 k) (fun w => frame w y tmp tail) :=
  ⟨[],[]::[]::[]::y::tmp::tail,rfl,fun _ => rfl⟩

private theorem src4 (k : Nat) (x tmp : Word) (tail) : Slot (i4 k) (fun y => frame x y tmp tail) :=
  ⟨[x,[],[],[]],tmp::tail,rfl,fun _ => rfl⟩

private theorem src5 (k : Nat) (x y : Word) (tail) : Slot (i5 k) (fun tmp => frame x y tmp tail) :=
  ⟨[x,[],[],[],y],tail,rfl,fun _ => rfl⟩

theorem parse_done (k : Nat) (w : Word) (tail : List Word) :
    ∃ t, t≤7*w.length+5 ∧ (parse k).Done (frame w [] [] tail)
      (frame (dec w).1 (dec w).2.reverse [] tail) t := by
  obtain ⟨t,ht,split⟩ := split_done k w [] tail
  let x := (dec w).1
  let y := (dec w).2
  have keep := transfer_done false (i0 k) (i4 k) (fun s d => frame s d x.reverse tail)
    (fun d => src0 k d x.reverse tail) (fun s => src4 k s x.reverse tail) y []
  have restore := transfer_done false (i5 k) (i0 k) (fun s d => frame d y.reverse s tail)
    (fun d => src5 k d y.reverse tail) (fun s => src0 k y.reverse s tail) x.reverse []
  simp only [copyBits,Bool.false_eq_true,if_false,List.append_nil,List.reverse_reverse,List.length_reverse] at keep restore split
  have all := seq_done split (seq_done keep restore)
  refine ⟨_,?_,all⟩
  have bound := dec_length w
  dsimp [x,y]; omega

def joinPair (k : Nat) := seq (reverseOnto true (i0 k) (i5 k))
  (seq (reverseOnto false (i4 k) (i0 k))
    (seq (push (i0 k) false) (seq (push (i0 k) true) (reverseOnto false (i5 k) (i0 k)))))

theorem join_done (k : Nat) (x y : Word) (tail : List Word) :
    ∃ t, t≤7*x.length+2*y.length+10 ∧ (joinPair k).Done
      (frame x y.reverse [] tail) (frame (tpair x y) [] [] tail) t := by
  have double := transfer_done true (i0 k) (i5 k) (fun s d => frame s y.reverse d tail)
    (fun d => src0 k y.reverse d tail) (fun s => src5 k s y.reverse tail) x []
  let saved := (dbl x).reverse
  have yy := transfer_done false (i4 k) (i0 k) (fun s d => frame d s saved tail)
    (fun d => src4 k d saved tail) (fun s => src0 k s saved tail) y.reverse []
  have zero := push_done [] ([]::[]::[]::[]::saved::tail) y false (i0 k) rfl
  have one := push_done [] ([]::[]::[]::[]::saved::tail) (false::y) true (i0 k) rfl
  have xx := transfer_done false (i5 k) (i0 k) (fun s d => frame d [] s tail)
    (fun d => src5 k d [] tail) (fun s => src0 k [] s tail) saved (true::false::y)
  simp only [copyBits,Bool.false_eq_true,if_false,if_true,List.reverse_reverse,saved,
    List.append_nil,List.length_reverse,dbl_length] at double yy xx
  have all := seq_done double (seq_done yy (seq_done zero (seq_done one xx)))
  exact ⟨_,by omega,all⟩

private def mapped (p : CleanProgram) := seq (parse 0) (seq (call p 2) (joinPair 0))

private def contract (p : CleanProgram) : Contract (k:=5) (mapped p) where
  output w := tpair (p.result (dec w).1).1 (dec w).2
  limit w := 100*((p.result (dec w).1).2+w.length+1)
  terminates w := by
    obtain ⟨a,ha,split⟩ := parse_done 0 w []
    obtain ⟨b,hb,run⟩ := call_done p (dec w).1 2 [(dec w).2.reverse,[]]
    obtain ⟨c,hc,join⟩ := join_done 0 (p.result (dec w).1).1 (dec w).2 []
    have all := seq_done split (seq_done run join)
    refine ⟨_,?_,all⟩
    have hx := dec_length w
    have hs := model.size_law p (dec w).1
    change (p.result (dec w).1).1.length≤(p.result (dec w).1).2+(dec w).1.length at hs
    omega

def pmap (p : CleanProgram) := program (mapped p) (contract p)

theorem pmap_out (p : CleanProgram) (x y : Word) :
    model.out (pmap p) (tpair x y)=tpair (model.out p x) y := by
  rw [pmap,program_output]; simp [contract,dec_tpair]; rfl

theorem pmap_poly (p : CleanProgram) (hp : PolyProg model p) : PolyProg model (pmap p) := by
  obtain ⟨c,d,h⟩ := hp
  apply program_poly _ (contract p) (fun n => 100*(c*(n+1)^d+n+1))
    (polyBounded_mul (polyBounded_const 100) (polyBounded_add
      (polyBounded_add (polyBounded_powBound c d) polyBounded_id) (polyBounded_const 1)))
  intro w
  have hs := h (dec w).1
  change (p.result (dec w).1).2≤_ at hs
  have bound := powBound_mono c d (dec_length w).1
  dsimp [contract]; omega

/-- Two ordinary binary input words occupy adjacent stacks on the tape.
One blank separates them. The four empty work stacks contribute a constant
number of trailing blanks. The machine produces the contiguous binary pair. -/
private def pairRoutine := seq (reverseOnto false (1:Fin 6) 4) (joinPair 0)
private def pairLabels := phaseNames pairRoutine.names 6
def pairMachine := numbered pairLabels (machine pairRoutine.code)
def pairEntry := pairLabels.number (Phase.home pairRoutine.entry)

theorem pair_run (x y : Word) :
    ∃ q lo hi t, t≤1200*(x.length+y.length+1)^2 ∧
      TMProjection.Run pairMachine
        ⟨pairEntry,none,[],x.map some++none::(y.map some++List.replicate 5 none)⟩
        t (ready q (tpair x y) lo hi) := by
  have shift := transfer_done false (1:Fin 6) 4 (fun src dst => [x,src,[],[],dst,[]])
    (fun d => ⟨[x],[[],[],d,[]],rfl,fun _ => rfl⟩)
    (fun s => ⟨[x,s,[],[]],[[]],rfl,fun _ => rfl⟩) y []
  simp only [copyBits,Bool.false_eq_true,if_false,List.append_nil] at shift
  obtain ⟨j,hj,join⟩ := join_done 0 x y []
  obtain ⟨q,path,halt⟩ := seq_done shift join
  let size := x.length+y.length
  have work : 2*y.length+1+1+j≤12*(size+1) := by dsimp [size]; omega
  let M := size+6+12*(size+1)
  have len : (pack [x,y,[],[],[],[]]).length=size+6 := by simp [pack,size]; omega
  obtain ⟨t,l,tc,raw⟩ := simulate path M (by change (pack [x,y,[],[],[],[]]).length+_≤M; unfold M; omega) 0 0
  have stop : TuringRewriting.step (machine pairRoutine.code) (atHome q (frame (tpair x y) [] [] []) l 0)=none := by
    simp [TuringRewriting.step,atHome,machine,pairRoutine,halt]
  have tape := number_run pairLabels (CleanProjection.finish raw stop)
  refine ⟨pairLabels.number (.home q),l,6,t,?_,?_⟩
  · have line : 5*M+4≤100*(size+1) := by dsimp [M]; omega
    have both := Nat.mul_le_mul work line
    rw [Nat.mul_mul_mul_comm] at both
    change t≤1200*(size+1)^2; rw [Nat.pow_two]; omega
  · simpa [pairMachine,pairEntry,pairRoutine,atHome,rename,frame,pack,ready,List.append_assoc] using tape

end OmegaCodex.Computation.TapePairMap
