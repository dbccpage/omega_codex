import Std

namespace Reasoning.GradeOne.FiniteReadouts

-- The input is an unnormalised real three-qubit ray in binary basis order.
def hyperdet (a : Fin 8 → Int) : Int :=
  let sq := fun x : Int => x*x
  sq (a 0*a 7) + sq (a 1*a 6) + sq (a 2*a 5) + sq (a 4*a 3)
    - 2*(a 0*a 7*(a 3*a 4+a 5*a 2+a 6*a 1) +
         a 3*a 4*(a 5*a 2+a 6*a 1) + a 5*a 2*a 6*a 1)
    + 4*(a 0*a 6*a 5*a 3 + a 7*a 1*a 2*a 4)

def ghz (i : Fin 8) : Int := if i=0 ∨ i=7 then 1 else 0
def wRay (i : Fin 8) : Int := if i=1 ∨ i=2 ∨ i=4 then 1 else 0
def normSq (a : Fin 8 → Int) := ((List.finRange 8).map fun i => a i*a i).sum

-- OWE-4689
theorem three_tangle :
    16*(hyperdet ghz)^2 = (normSq ghz)^4 ∧ normSq ghz=2 ∧
    hyperdet wRay=0 ∧ normSq wRay=3 := by decide

/-- One entry of KρK† for a real diagonal Kraus operator, evaluated after
clearing its common denominator. Each component of a Gaussian entry scales alike. -/
def diagonalEntry (k₀ k₁ : Int) (i j : Bool) (x : Int) :=
  (if i then k₁ else k₀)*x*(if j then k₁ else k₀)

-- OWE-4704
theorem kraus_entry (p r q x : Int) (triple : p*p+r*r=q*q) (i j : Bool) :
    diagonalEntry q p i j x + diagonalEntry 0 r i j x =
      (if i=j then q*q else p*q)*x := by
  cases i <;> cases j <;> simp only [diagonalEntry,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false,Int.zero_mul,Int.mul_zero,Int.add_zero]
  · ac_rfl
  · ac_rfl
  · ac_rfl
  · rw [← triple, Int.add_mul]
    ac_rfl

def dampingNumerator (p : Int) : Nat → Int
  | 0 => 1
  | n+1 => p * dampingNumerator p n

-- OWE-4704
theorem coherence_power (p q : Int) (n : Nat) :
    (dampingNumerator p n = p^n ∧ dampingNumerator q n = q^n) ∧
    dampingNumerator 3 3 = 27 ∧ dampingNumerator 5 3 = 125 ∧ (3:Int)^2+4^2=5^2 := by
  have h (x : Int) (j : Nat) : dampingNumerator x j = x^j := by
    induction j with
    | zero => simp [dampingNumerator]
    | succ k ih => rw [dampingNumerator, ih, Int.pow_succ, Int.mul_comm]
  exact ⟨⟨h p n,h q n⟩,by decide⟩

-- OWE-4708
theorem first_odd_threshold :
    ((List.range 8).filter fun d => d % 2 == 1 && 1000 < 10^((d+1)/2)) = [7] := by decide

-- OWE-4777
theorem wrapped_context :
    let reveal := fun (c pop tag : Nat) => pop+c*tag
    reveal ((1+2)%3) 4 1 = 4 ∧ reveal 1 (reveal 2 4 1) 1 = 7 := by decide

-- OWE-4780
theorem conjugate_product :
    let num : Int := 5*5 - 5*(2*2)
    let den : Int := 10*10
    num*20 = den ∧ den > 0 := by decide

def staggered (s i : Nat) : Int :=
  (if i%2=0 then 1 else -1)*(if s.testBit i then 1 else -1)
def scaledMoment (k : Nat) := ((List.range 16).map fun s =>
  (((List.range 4).map (staggered s)).sum)^k).sum

-- OWE-4790
theorem centered_cumulants :
    scaledMoment 1 = 0 ∧ scaledMoment 3 = 0 ∧
    4*scaledMoment 2 = 16*4^2 ∧
    32*(16*scaledMoment 4 - 3*(scaledMoment 2)^2) = -(16^2*4^4) := by decide

-- For r=1/q, clearing q^4 leaves this positive denominator.
def lambdaDen (q : Nat) := 4*q*(1+2*q)*(1+4*q+8*q*q)

-- OWE-4793
theorem two_coefficients : lambdaDen 192 = 87426958080 ∧ lambdaDen 10 = 706440 := by decide

-- OWE-4797
theorem coefficient_and_complement :
    lambdaDen 192 = 87426958080 ∧ (4:Nat)^4-3^4=175 ∧ (4:Nat)^4=256 := by decide

def gaussNorm (r i : Int) := r*r+i*i

-- OWE-4813
theorem interfering_readout (a b c d : Int) :
    gaussNorm (a+c) (b+d) = gaussNorm a b + gaussNorm c d + 2*(a*c+b*d) ∧
    gaussNorm (1+(-1)) 0 ≠ gaussNorm 1 0 + gaussNorm (-1) 0 := by
  constructor
  · simp only [gaussNorm, Int.add_mul, Int.mul_add]
    rw [Int.mul_comm c a, Int.mul_comm d b]
    omega
  · decide

def occupation (mask slice site : Nat) := (site%2 == 0) ^^ mask.testBit slice

def checkerboardSign (m : Nat) : Int :=
  let count := [(0,0,1),(0,2,3),(1,1,2),(1,3,0)].map fun (t,x,y) =>
    if occupation m t x == occupation m ((t+1)%2) x then 0
    else ((List.range 4).filter fun k => min x y < k && k < max x y && occupation m t k).length
  if count.sum % 2 = 0 then 1 else -1

-- OWE-4687
theorem two_merons :
    (List.range 4).map checkerboardSign = [1,-1,-1,1] ∧
    (([1,2].map checkerboardSign).filter (· < 0)).length = 2 ∧
    ((List.range 4).map checkerboardSign).sum = 0 := by decide

/-- The CAR sign of a hop uses the occupied sites strictly between its endpoints. -/
def hopping (s L i : Nat) : Option (Nat × Int) :=
  let j := (i+1)%L
  if s.testBit i == s.testBit j then none else
    let between := ((List.range L).filter fun k => min i j < k && k < max i j && s.testBit k).length
    let sign : Int := if between%2=0 then 1 else -1
    some ((s ^^^ (2^i)) ^^^ (2^j), if (i%2==0) == s.testBit i then sign else -sign)

def ringChecks (L : Nat) :=
  let rows := (List.range (2^L)).map fun s =>
    let moves := (List.range L).filterMap (hopping s L)
    let targets := moves.map Prod.fst
    let dens := ((List.range L).map (staggered s)).sum
    (decide targets.Nodup && !targets.contains s, dens*dens, (moves.map fun x => x.2*x.2).sum)
  (rows.all fun x => x.1, (rows.map fun x => x.2.1).sum, (rows.map fun x => x.2.2).sum)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
-- OWE-4789
theorem atomic_moments :
    (List.range 4).map checkerboardSign = [1,-1,-1,1] ∧
    ringChecks 4 = (true,64,32) ∧ ringChecks 6 = (true,384,192) ∧
    ringChecks 8 = (true,2048,1024) := by decide

end Reasoning.GradeOne.FiniteReadouts
