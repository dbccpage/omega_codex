namespace Reasoning.GradeTwo.ChordSquareCensus

structure Edges (n : Nat) where
  e01 : Fin n
  e13 : Fin n
  e32 : Fin n
  e20 : Fin n
  e03 : Fin n
  deriving DecidableEq

def flux (w : Edges n) : Fin n × Fin n :=
  (w.e01 + w.e13 - w.e03, w.e03 + w.e32 + w.e20)

def potential (a b c d : Fin n) : Edges n := ⟨b - a, d - b, c - d, a - c, d - a⟩

def reconstruct (a c e f1 f2 : Fin n) : Edges n :=
  ⟨a, f1 + e - a, c, f2 - (e + c), e⟩

def support (w : Edges n) : Nat :=
  [w.e01, w.e13, w.e32, w.e20, w.e03].countP (fun k => k.val != 0)

def predicted (f1 f2 : Fin n) : Nat :=
  if f1.val = 0 ∧ f2.val = 0 then 0
  else if f1.val = 0 ∨ f2.val = 0 ∨ (f1 + f2).val = 0 then 1 else 2

def repairRepresentative (f1 f2 : Fin n) : Edges n :=
  let zero := f1 - f1
  if f1.val = 0 then ⟨zero, zero, f2, zero, zero⟩
  else if f2.val = 0 then ⟨f1, zero, zero, zero, zero⟩
  else if (f1 + f2).val = 0 then ⟨zero, zero, zero, zero, f2⟩
  else ⟨f1, zero, f2, zero, zero⟩

def allAssignments (n : Nat) (check : Fin n → Fin n → Fin n → Fin n → Fin n → Bool) : Bool :=
  let sites := List.finRange n
  sites.all fun a => sites.all fun b => sites.all fun c => sites.all fun d => sites.all (check a b c d)

def coordinateCensus (n : Nat) : Bool :=
  allAssignments n (fun a b c d e =>
    let w : Edges n := ⟨a,b,c,d,e⟩
    let (f1, f2) := flux w
    decide (reconstruct a c e f1 f2 = w) && decide (predicted f1 f2 ≤ support w)) &&
  allAssignments n (fun a c e f1 f2 => decide (flux (reconstruct a c e f1 f2) = (f1,f2)))

def potentialAndPriceCensus (n : Nat) : Bool :=
  let sites := List.finRange n
  (sites.all fun a => sites.all fun b => sites.all fun c => sites.all fun d =>
    let (f1, f2) := flux (potential a b c d)
    f1.val == 0 && f2.val == 0) &&
  (sites.all fun a => sites.all fun c => sites.all fun e =>
    let zero := a - a
    decide (reconstruct a c e zero zero = potential zero a (e + c) e)) &&
  (sites.all fun f1 => sites.all fun f2 =>
    let w := repairRepresentative f1 f2
    decide (flux w = (f1,f2)) && support w == predicted f1 f2)

theorem coordinates_two : coordinateCensus 2 = true := by decide +kernel
theorem coordinates_three : coordinateCensus 3 = true := by decide +kernel
theorem coordinates_four : coordinateCensus 4 = true := by decide +kernel

theorem potential_and_price_census :
    potentialAndPriceCensus 2 = true ∧ potentialAndPriceCensus 3 = true ∧
      potentialAndPriceCensus 4 = true := by decide +kernel

def priceCounts (n : Nat) : List Nat :=
  let pairs := (List.finRange n).flatMap fun a => (List.finRange n).map (predicted a)
  [0,1,2].map fun price => pairs.count price

theorem support_price_counts :
    priceCounts 2 = [1,3,0] ∧ priceCounts 3 = [1,6,2] ∧ priceCounts 4 = [1,9,6] := by decide

end Reasoning.GradeTwo.ChordSquareCensus
