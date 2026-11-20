import Computation.TuringRewriting

namespace OmegaCodex.Computation.BinaryTMClock

open TuringRewriting

abbrev Cell := Option Bool
abbrev Config (n : Nat) := Cfg Cell (Fin n)
abbrev Program (n : Nat) := Machine Cell (Fin n)

def initial (q : Fin n) (word : List Bool) : Config n := ⟨q,none,[],word.map some⟩

/-- Read every marked cell in tape order. Blanks are ignored. -/
def output (c : Config n) := (c.left.reverse ++ c.head :: c.right).filterMap id

theorem output_initial (q : Fin n) (w : List Bool) : output (initial q w) = w := by
  simp [output,initial]

private def count (cs : List Cell) := (cs.filterMap id).length
private def occupied : Cell → Nat | none => 0 | some _ => 1

private theorem count_cons (x : Cell) (xs) : count (x::xs) = occupied x + count xs := by
  cases x <;> simp [count,occupied,Nat.add_comm]

private theorem output_length (c : Config n) :
    (output c).length = count c.left + occupied c.head + count c.right := by
  unfold output; rw [List.filterMap_append,List.length_append,List.filterMap_reverse,List.length_reverse]
  change count c.left + count (c.head::c.right) = _
  rw [count_cons,Nat.add_assoc]

theorem step_size {p : Program n} {c d : Config n} (h : step p c = some d) :
    (output d).length ≤ (output c).length+1 := by
  rw [output_length,output_length]
  rcases c with ⟨q,head,left,right⟩
  cases hp : p q head with
  | none => simp [step,hp] at h
  | some act =>
    rcases act with ⟨next,instr⟩
    cases instr with
    | write b =>
      simp [step,hp] at h; subst d; cases b <;> simp [occupied] <;> omega
    | moveLeft =>
      have blank : occupied (default : Cell) = 0 := rfl
      cases left <;> simp [step,hp] at h <;> subst d <;>
        simp only [count_cons] <;> omega
    | moveRight =>
      have blank : occupied (default : Cell) = 0 := rfl
      cases right <;> simp [step,hp] at h <;> subst d <;>
        simp only [count_cons] <;> omega

/-- A timeout is distinct from a halted word of any length, including empty.
A halted configuration costs zero further transitions. -/
def clock (p : Program n) : Nat → Config n → Option (Config n × Nat)
  | 0,c => (step p c).elim (some (c,0)) (fun _ => none)
  | t+1,c => (step p c).elim (some (c,0)) (fun d =>
    (clock p t d).map fun (z,k) => (z,k+1))

theorem clock_sound (p : Program n) (t : Nat) (c z : Config n) (k : Nat)
    (h : clock p t c = some (z,k)) :
    k ≤ t ∧ step p z = none ∧ (output z).length ≤ (output c).length+k := by
  induction t generalizing c z k with
  | zero =>
    cases hs : step p c <;> simp [clock,hs] at h
    obtain ⟨rfl,rfl⟩ := h; exact ⟨Nat.le_refl _,hs,by omega⟩
  | succ t ih =>
    cases hs : step p c with
    | none =>
      simp [clock,hs] at h; obtain ⟨rfl,rfl⟩ := h
      exact ⟨Nat.zero_le _,hs,by omega⟩
    | some d =>
      cases hr : clock p t d with
      | none => simp [clock,hs,hr] at h
      | some pair =>
        rcases pair with ⟨z',k'⟩
        simp [clock,hs,hr] at h; obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hk,hz,hl⟩ := ih d z' k' hr
        have hd := step_size hs
        exact ⟨by omega,hz,by omega⟩

theorem binary_size_law (p : Program n) (q : Fin n) (w : List Bool) (t : Nat)
    (z : Config n) (k : Nat) (h : clock p t (initial q w) = some (z,k)) :
    (output z).length ≤ w.length + k := by
  simpa only [output_initial] using (clock_sound p _ _ _ _ h).2.2

end OmegaCodex.Computation.BinaryTMClock
