/-! Auditable finite readouts, signed measures and original counterexamples. -/
namespace Reasoning.FiniteAuditControls

def bs := [false,true]
def fairZ := [(false,false),(true,true)]
def marginal (i : Bool) := fairZ.countP fun a => a.1 == i
def joint (i j : Bool) := fairZ.count (i,j)

/-- Counts use denominator two. At each positive cell the ratio
p(i,j)/(p(i)p(j)) is 2; both cells contribute half a bit. -/
theorem fair_bit_information :
    fairZ.length = 2 ∧ (∀ a, marginal a = 1) ∧
    (∀ a b : Bool, joint a b = if a = b then 1 else 0) ∧
    (fairZ.map (fun (a,b) => Nat.log2 (2*joint a b / (marginal a*marginal b)))).sum = 2 := by decide

def newToken (state : List String) := "w" ++ toString state.length
def insertToken (state : List String) (name : String) :=
  if name ∈ state then state else state ++ [name]

theorem supplied_name_collision :
    newToken ["w1"] = "w1" ∧ insertToken ["w1"] (newToken ["w1"]) = ["w1"] ∧
    insertToken ["z"] (newToken ["z"]) = ["z","w1"] := by decide

inductive Role where
  | registration | distinction | residual | observation | evaluation | reaccess | receipt
  deriving DecidableEq
def roles := [Role.registration,.distinction,.residual,.observation,.evaluation,.reaccess,.receipt]
inductive Outcome where | allowed | scopeViolation deriving DecidableEq
def change (a b : Role) (adapter : Bool) :=
  if a = b ∨ adapter then Outcome.allowed else Outcome.scopeViolation

theorem missing_adapter :
    (∀ a b : Role, a ≠ b → change a b false = .scopeViolation) ∧
    (roles.flatMap fun a => roles.map fun b => change a b false).count .scopeViolation = 42 := by
  refine ⟨?_,by decide⟩
  intro a b h
  simp [change,h]

/-- LGGR counts each trace once using the AND of its two localPass verdicts. -/
abbrev Triple := Bool × Bool × Bool
def localPass (v : Triple) := v.1 && v.2.1
def ngd (v : Triple) := localPass v && !v.2.2
def lrgr (v : Triple) := !localPass v && !v.2.2

theorem failure_partition (ts : List Triple) :
    ts.length = ts.countP (·.2.2) + ts.countP ngd + ts.countP lrgr := by
  induction ts with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,b,c⟩ := v
    cases a <;> cases b <;> cases c <;>
      simp [List.countP_cons,ngd,lrgr,localPass] <;> omega

theorem count_gap (ts : List Triple) : ts.length - ts.countP (·.2.2) = ts.countP ngd + ts.countP lrgr := by
  have := failure_partition ts
  omega

def traces := bs.flatMap fun a => bs.flatMap fun b => bs.map fun c => (a,b,c)
def signed4 (t : Triple) : Int := if t.1 == t.2.1 && t.2.1 == t.2.2 then -1 else 1
def marg4 (f : Triple → Bool × Bool) (a b : Bool) :=
  ((traces.filter fun t => f t == (a,b)).map signed4).sum

theorem odd_triangle :
    (traces.map signed4).sum = 4 ∧
    (∀ a b : Bool, let w : Int := if a == b then 0 else 2
      marg4 (fun t => (t.1,t.2.1)) a b = w ∧ marg4 (fun t => t.2) a b = w ∧
      marg4 (fun t => (t.1,t.2.2)) a b = w) ∧
    (∀ a b c : Bool, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a)) := by decide

/-- Extreme binary marginals force a point mass. Affinity at the midpoint
would equate two mixtures which have different mass at (++). -/
theorem incompatible_diagonals :
    let plusMass := fun (a b : Bool) => if a && b then 1 else 0
    plusMass true true + plusMass false false ≠ plusMass true false + plusMass false true ∧
    ((1:Int)+(-1) = 1+(-1)) ∧ ((1:Int)+(-1) = -1+1) := by decide

/-- With probabilities measured in common denominator units D, both opposite
corner decompositions of the midpoint would give the same doubled mass. -/
theorem no_affine_section (D : Nat) (positive : 0 < D)
    (corner : Bool → Bool → Nat) (pp : corner true true = D)
    (pm : corner true false = 0) (mp : corner false true = 0) (mm : corner false false = 0) :
    ¬ ∃ doubled, doubled = corner true true + corner false false ∧
      doubled = corner true false + corner false true := by
  rintro ⟨v,h1,h2⟩
  omega

def permCount : Nat → Nat | 0 => 1 | n+1 => (n+1)*permCount n

theorem permutation_starts :
    let cells := (List.range 6).map fun i => (i+1)*permCount (i+1)
    cells = [1,4,18,96,600,4320] ∧ cells.sum = 5039 := by decide

/-- Ordered leaves correspond to the children of intermediate states 0,0.
A zero full-horizon mean still allows opposite conditional drifts. -/
theorem terminal_mean : ([1,1,-1,-1] : List Int).sum = 4*0 ∧
    (1:Int)+1 - 2*0 = 2 ∧ (-1:Int)+(-1) - 2*0 = -2 := by decide

end Reasoning.FiniteAuditControls
