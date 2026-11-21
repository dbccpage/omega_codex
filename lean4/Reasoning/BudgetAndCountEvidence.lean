/-! Eight-round service, finite sign tails, relabellings and wire time on the declared fixtures. -/
set_option exponentiation.threshold 400

namespace Reasoning.BudgetAndCountEvidence

def queues (cap : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | q, x :: xs =>
    let next := q + x - cap
    next :: queues cap next xs

/-- OWE-3730. At most one of the waiting demands is served each round. -/
theorem total_budget :
    (List.range 8).sum = 28 ∧ queues 1 0 (List.range 8) = [0,0,1,3,6,10,15,21] ∧
    (List.range 8).sum - (queues 1 0 (List.range 8)).getLast! = 7 := by decide

/-- OWE-3731. The minimum constant natural service rate for this eight-round task is one. -/
theorem bounded_budget :
    let a := [0,1,2,3,0,0,0,0]
    queues 1 0 a = [0,0,1,3,2,1,0,0] ∧ (queues 0 0 a).getLast! = 6 ∧
    (∀ cap, (queues cap 0 a).getLast! = 0 → 1 ≤ cap) ∧ a.max? = some 3 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro cap h
  cases cap with
  | zero => contradiction
  | succ => omega

/-- OWE-3943. List all maps from n ordered indices to a single binary step result. -/
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).map (false :: ·) ++ (bits n).map (true :: ·)

def witnessCount (n : Nat) := (bits n).countP (fun row => row.contains false && row.contains true)

theorem indexed_steps :
    ([1,2,3].map fun n => ((bits n).length,witnessCount n)) = [(2,0),(4,2),(8,6)] := by decide

/-- OWE-4042. Enumerating independent positions counts each labelled row once. -/
def ternaryRows := (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c => (List.range 3).map fun d => (a,b,c,d)

theorem half_turn :
    ternaryRows.length = 81 ∧ ternaryRows.countP (fun (a,b,c,d) => (a,b,c,d) == (c,d,a,b)) = 9 := by decide

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def tail (n k : Nat) := ((List.range (n+1)).filter (k ≤ ·)).map (choose n) |>.sum

/-- OWE-4190. Inclusive, one-sided fair sign-test tails. -/
theorem sign_tails :
    32 * tail 5 5 = 2^5 ∧ 16 * tail 7 6 = 2^7 ∧ 256 * tail 8 7 = 9*2^8 := by decide

/-- OWE-4209. Burnside counts the term swap separately for even multiplicity totals. -/
def twoTerm (t : Nat) := (choose (t+7) 7 + (if t%2 = 0 then choose (t/2+3) 3 else 0))/2
def roundCount (n : Nat) := (if n = 0 then 1 else n) + (if n ≥ 2 then twoTerm (n-2) else 0)
theorem small_rounds : (List.range 9).map roundCount = [1,1,3,7,24,65,176,403,876] := by decide

/-- OWE-4224. After zero failures, (99/100)^n crosses 1/20 between 298 and 299 trials. -/
theorem bernoulli_cutoff :
    20 * 99^298 > (100:Nat)^298 ∧ 20 * 99^299 < (100:Nat)^299 := by decide

/-- OWE-4229. Pairing the first and third existential moves makes them precede x2. -/
def game (x1 x2 x3 x4 x5 : Bool) := x3 = x2 ∧ x5 = x4 ∧ x1 = false
theorem alternation_changes_value :
    (∃ a, ∀ b, ∃ c, ∀ d, ∃ e, game a b c d e) ∧
    ¬ (∃ a c, ∀ b d, ∃ e, game a b c d e) := by
  constructor
  · exact ⟨false, fun b => ⟨b, fun d => ⟨d,rfl,rfl,rfl⟩⟩⟩
  · rintro ⟨a,c,h⟩
    obtain ⟨_,h0,_,_⟩ := h false false
    obtain ⟨_,h1,_,_⟩ := h true false
    exact Bool.noConfusion (h0.symm.trans h1)

/-- OWE-4238. The supplied witness squares to three modulo eleven. -/
theorem fin11_square : (5 : Fin 11) * 5 = 3 := by decide

/-- OWE-4240. Exact wire time in milliseconds, rounded to nearest, under 8N1. -/
theorem uart_time :
    let bytes := 827*4+8
    let baud := 115200
    bytes = 3316 ∧ (bytes * 10 * 1000 + baud/2) / baud = 288 := by decide

end Reasoning.BudgetAndCountEvidence
