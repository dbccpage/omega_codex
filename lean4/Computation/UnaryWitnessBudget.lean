import Computation.StackCounting
import Computation.TapePairMap
namespace OmegaCodex.Computation.UnaryWitnessBudget

open PolyTimeClasses BinaryStackTape StackRoutines StackTransfers StackCounting

/-- Input, scratch, remaining credits, unit template, reversed witness,
product accumulator, and temporary template. -/
abbrev layout (x tmp credit unit y prod aux : Word) : List Word :=
  [x,tmp,credit,unit,y,prod,aux]

theorem s0 (t c n y p a) : Slot (0:Fin 7) (fun x => layout x t c n y p a) :=
  ⟨[],[t,c,n,y,p,a],rfl,fun _ => rfl⟩
theorem s1 (x c n y p a) : Slot (1:Fin 7) (fun t => layout x t c n y p a) :=
  ⟨[x],[c,n,y,p,a],rfl,fun _ => rfl⟩
theorem s2 (x t n y p a) : Slot (2:Fin 7) (fun c => layout x t c n y p a) :=
  ⟨[x,t],[n,y,p,a],rfl,fun _ => rfl⟩
theorem s3 (x t c y p a) : Slot (3:Fin 7) (fun n => layout x t c n y p a) :=
  ⟨[x,t,c],[y,p,a],rfl,fun _ => rfl⟩
theorem s4 (x t c n p a) : Slot (4:Fin 7) (fun y => layout x t c n y p a) :=
  ⟨[x,t,c,n],[p,a],rfl,fun _ => rfl⟩
theorem s5 (x t c n y a) : Slot (5:Fin 7) (fun p => layout x t c n y p a) :=
  ⟨[x,t,c,n,y],[a],rfl,fun _ => rfl⟩
theorem s6 (x t c n y p) : Slot (6:Fin 7) (fun a => layout x t c n y p a) :=
  ⟨[x,t,c,n,y,p],[],rfl,fun _ => rfl⟩

private def fill := countInto (3:Fin 7) 6 5
private def multiply := seq (loop (2:Fin 7) fill) (reverseOnto false 5 2)
def mulTicks (r n : Nat) := r*(5*n+5)+2*(r*n)+3

private theorem multiply_done (x y : Word) (r n : Nat) :
    multiply.Done (layout x [] (tokens r) (tokens n) y [] [])
      (layout x [] (tokens (r*n)) (tokens n) y [] []) (mulTicks r n) := by
  have count (j a : Nat) : (loop (2:Fin 7) fill).Done
      (layout x [] (tokens j) (tokens n) y (tokens a) [])
      (layout x [] [] (tokens n) y (tokens (j*n+a)) []) (j*(5*n+5)+1) := by
    induction j generalizing a with
    | zero => simpa [tokens] using loop_empty 2 fill (s2 x [] (tokens n) y (tokens a) [])
    | succ j ih =>
      have body := count_into (3:Fin 7) 6 5 (fun src tmp dst => layout x [] (tokens j) src y dst tmp)
        (fun t p => s3 x [] (tokens j) y p t) (fun n p => s6 x [] (tokens j) n y p)
        (fun n a => s5 x [] (tokens j) n y a) (tokens n) (tokens a)
      simp only [tokens,List.length_replicate,List.replicate_append_replicate] at body
      have tail := ih (n+a)
      have all := loop_cons 2 fill (s2 x [] (tokens n) y (tokens a) []) true (tokens j) body tail
      simpa only [tokens,List.replicate_succ,Nat.succ_mul,Nat.add_assoc] using
        (show (loop (2:Fin 7) fill).Done _ _ ((j+1)*(5*n+5)+1) from
          (show 5*n+3+(j*(5*n+5)+1)+2=(j+1)*(5*n+5)+1 by rw [Nat.succ_mul j (5*n+5)]; omega) ▸ all)
  have full := count r 0
  have move := transfer_done false (5:Fin 7) 2 (fun src dst => layout x [] dst (tokens n) y src [])
    (fun d => s5 x [] d (tokens n) y []) (fun p => s2 x [] (tokens n) y p []) (tokens (r*n)) []
  simp only [tokens,copyBits,Bool.false_eq_true,if_false,List.reverse_replicate,List.append_nil,List.length_replicate] at move
  simp only [Nat.add_zero] at full
  have all := seq_done full move
  simpa only [tokens,List.replicate_zero,multiply,mulTicks,show r*(5*n+5)+1+1+(2*(r*n)+1)=r*(5*n+5)+2*(r*n)+3 by omega] using all

private def power (d : Nat) := times multiply d

def powerTicks (c n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => powerTicks c n d + 1 + mulTicks (c*n^d) n

private theorem power_done (x y : Word) (c n d : Nat) :
    (power d).Done (layout x [] (tokens c) (tokens n) y [] [])
      (layout x [] (tokens (c*n^d)) (tokens n) y [] []) (powerTicks c n d) := by
  induction d with
  | zero => simpa [power,times,powerTicks] using skip_done (k:=7) (layout x [] (tokens c) (tokens n) y [] [])
  | succ d ih =>
    simpa [power,times,powerTicks,Nat.pow_succ,Nat.mul_assoc] using
      seq_done ih (multiply_done x y (c*n^d) n)

private def seed (c : Nat) := times (push (2:Fin 7) true) c
private theorem seed_done (x n y : Word) (c : Nat) :
    (seed c).Done (layout x [] [] n y [] []) (layout x [] (tokens c) n y [] []) (2*c) := by
  induction c with
  | zero => exact skip_done _
  | succ c ih =>
    have put := push_done [x,[]] [n,y,[],[]] (tokens c) true (2:Fin 7) rfl
    simpa [seed,times,tokens,Nat.mul_succ,List.replicate_succ] using seq_done ih put

def prepare (c d : Nat) := seq (countInto (0:Fin 7) 1 3) (seq (push (3:Fin 7) true)
    (seq (seed c) (power d)))

def prepareTicks (c d n : Nat) := 5*n+2*c+powerTicks c (n+1) d+7

theorem prepare_done (c d : Nat) (x y : Word) :
    (prepare c d).Done (layout x [] [] [] y [] [])
      (layout x [] (tokens (c*(x.length+1)^d)) (tokens (x.length+1)) y [] [])
      (prepareTicks c d x.length) := by
  have copy := count_into (0:Fin 7) 1 3 (fun x t n => layout x t [] n y [] [])
    (fun t n => s0 t [] n y [] []) (fun x n => s1 x [] n y [] []) (fun x t => s3 x t [] y [] []) x []
  simp only [List.append_nil] at copy
  have one := push_done [x,[],[]] [y,[],[]] (tokens x.length) true (3:Fin 7) rfl
  have all := seq_done copy (seq_done one (seq_done (seed_done x (tokens (x.length+1)) y c) (power_done x y c (x.length+1) d)))
  simpa only [prepare,prepareTicks,show 5*x.length+3+1+(1+1+(2*c+1+powerTicks c (x.length+1) d))=
    5*x.length+2*c+powerTicks c (x.length+1) d+7 by omega] using all

theorem prepare_poly (c d : Nat) : PolyBounded (prepareTicks c d) := by
  have one := polyBounded_add polyBounded_id (polyBounded_const 1)
  have powerBound (j : Nat) : PolyBounded (fun n => powerTicks c (n+1) j) := by
    induction j with
    | zero => exact polyBounded_const 0
    | succ j ih =>
      have r := polyBounded_powBound c j
      have mulBound := polyBounded_add (polyBounded_add (polyBounded_mul r
        (polyBounded_add (polyBounded_mul (polyBounded_const 5) one) (polyBounded_const 5)))
        (polyBounded_mul (polyBounded_const 2) (polyBounded_mul r one))) (polyBounded_const 3)
      exact polyBounded_add (polyBounded_add ih (polyBounded_const 1)) mulBound
  exact polyBounded_add (polyBounded_add (polyBounded_add (polyBounded_mul (polyBounded_const 5)
    polyBounded_id) (polyBounded_const (2*c))) (powerBound d)) (polyBounded_const 7)

end OmegaCodex.Computation.UnaryWitnessBudget
