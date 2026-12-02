import computation.BinaryTMClock
import computation.PolyTimeClasses

namespace OmegaCodex.Computation.TMProjection

open TuringRewriting BinaryTMClock PolyTimeClasses

/-- A completed computation records each enabled transition exactly once. -/
inductive Run {Q : Type} (m : Machine Cell Q) : Cfg Cell Q → Nat → Cfg Cell Q → Prop
  | stop {c} : step m c=none → Run m c 0 c
  | advance {c d z k} : step m c=some d → Run m d k z → Run m c (k+1) z

theorem run_clock {m : Program n} {c z k} (r : Run m c k z) :
    ∀ t, k≤t → clock m t c=some (z,k) := by
  induction r with
  | stop h => intro t _; cases t <;> simp [clock,h]
  | @advance c d z k h _ ih =>
    intro t ht; cases t with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ t => simp [clock,h,ih t (by omega)]

/-- Initial move, first symbol, two remembered-bit moves, two comparison
states, and a two-state eraser. The alphabet is blank, zero and one. -/
def fstMachine : Program 8 := fun q a =>
  match q.val,a with
  | 0,_ => some (1,.moveRight)
  | 1,some b => some ((if b then 3 else 2),.write none)
  | 2,_ => some (4,.moveRight)
  | 3,_ => some (5,.moveRight)
  | 4,some false | 5,some true => some (1,.moveRight)
  | 4,some true | 5,some false => some (6,.write none)
  | 6,_ => some (7,.moveRight)
  | 7,some _ => some (6,.write none)
  | _,_ => none

private def scan (q : Fin 8) (left : List Cell) (word : List Bool) : Config 8 :=
  ⟨q,(word.map some).headD none,left,(word.map some).tail⟩

private def readLeft (left : List Cell) := left.reverse.filterMap id

private theorem eraseRun (left : List Cell) (w : List Bool) :
    ∃ z, Run fstMachine (scan 7 left w) (2*w.length) z ∧ output z=readLeft left := by
  induction w generalizing left with
  | nil =>
    exact ⟨_,.stop rfl,by simp [output,scan,readLeft]⟩
  | cons b w ih =>
    obtain ⟨z,r,hr⟩ := ih (none::left)
    refine ⟨z,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      exact Run.advance (d:=⟨6,none,left,w.map some⟩) rfl (Run.advance rfl r)
    · simpa [readLeft] using hr

private theorem scanRun (left : List Cell) (w : List Bool) :
    ∃ z k, Run fstMachine (scan 1 left w) k z ∧ k ≤ 3*w.length ∧
      output z=readLeft left ++ (dec w).1 := by
  match w with
  | [] => exact ⟨_,0,.stop rfl,by decide,by simp [output,scan,readLeft,dec]⟩
  | [b] =>
    cases b <;>
      refine ⟨_,2,Run.advance (d:=⟨_,none,left,[]⟩) rfl (Run.advance rfl (.stop rfl)),by decide,?_⟩ <;>
      simp [output,readLeft,dec] <;> rfl
  | a::b::rest =>
    have yes {k : Nat} {z : Config 8} (bit : Bool) (r : Run fstMachine (scan 1 (some bit::none::left) rest) k z) :
        Run fstMachine (scan 1 left (bit::bit::rest)) (k+3) z := by
      cases bit <;>
        exact Run.advance rfl (Run.advance rfl (Run.advance rfl r))
    have no {k : Nat} {z : Config 8} (first second : Bool) (hn : first≠second)
        (r : Run fstMachine (scan 7 (none::none::left) rest) k z) :
        Run fstMachine (scan 1 left (first::second::rest)) (k+4) z := by
      cases first <;> cases second <;> first
        | exact False.elim (hn rfl)
        | exact Run.advance rfl (Run.advance rfl (Run.advance rfl (Run.advance rfl r)))
    by_cases h : a=b
    · subst b
      obtain ⟨z,k,r,bound,hr⟩ := scanRun (some a::none::left) rest
      refine ⟨z,k+3,yes a r,by simp only [List.length_cons]; omega,?_⟩
      simpa [dec,readLeft,List.append_assoc] using hr
    · obtain ⟨z,r,hr⟩ := eraseRun (none::none::left) rest
      refine ⟨z,2*rest.length+4,no a b h r,by simp only [List.length_cons]; omega,?_⟩
      simpa [dec,h,readLeft] using hr
termination_by w.length

/-- One fixed machine terminates on every binary string. Its clock and its
readout refer to the DER-187 TM0, including for malformed pairs. -/
theorem fst_all (w : List Bool) :
    ∃ z k, clock fstMachine (3*w.length+1) (initial 0 w)=some (z,k) ∧
      k≤3*w.length+1 ∧ output z=(dec w).1 := by
  obtain ⟨z,k,r,hk,hr⟩ := scanRun [none] w
  have path : Run fstMachine (initial 0 w) (k+1) z := Run.advance rfl r
  exact ⟨z,k+1,run_clock path _ (by omega),by omega,by simpa [readLeft] using hr⟩

theorem fst_pair (x y : List Bool) :
    ∃ z k, clock fstMachine (3*(tpair x y).length+1) (initial 0 (tpair x y))=some (z,k) ∧
      k≤3*(tpair x y).length+1 ∧ output z=x := by
  simpa only [dec_tpair] using fst_all (tpair x y)

end OmegaCodex.Computation.TMProjection
