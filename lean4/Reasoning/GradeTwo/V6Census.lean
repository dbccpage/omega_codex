import Lean

namespace Reasoning.GradeTwo.V6Census

def isPrime (n : Nat) : Bool :=
  n >= 2 && (List.range' 2 (n - 2)).all (fun k => n % k != 0)

def mobius (n : Nat) : Int :=
  let primes := (List.range' 2 (n - 1)).filter (fun p => isPrime p && n % p == 0)
  if primes.any (fun p => n % (p * p) == 0) then 0 else (-1) ^ primes.length

def ramanujanRow (mu : Array Int) (n : Nat) : List Int :=
  (List.range n).map fun a =>
    let common := n.gcd a
    ((List.range' 1 common).filter (fun d => common % d == 0)).foldl
      (fun (total : Int) (d : Nat) => total + (d : Int) * mu[(n / d : Nat)]!) 0

def diverse (row : List Int) : Bool :=
  let positives := (row.map Int.natAbs).filter (· != 0)
  match positives with
  | [] => false
  | first :: rest => rest.any (· != first)

def refused (row : List Int) : Bool :=
  let magnitudes := (row.map Int.natAbs).filter (· != 0)
  let count (v : Int) := row.count v
  (magnitudes.any (fun m => count m > count (-(m : Int)))) &&
    (magnitudes.any (fun m => count m < count (-(m : Int))))

def census (start length : Nat) : Nat × Nat :=
  let mu := ((List.range 61).map mobius).toArray
  ((List.range' start length).map (ramanujanRow mu)).foldl
    (fun (d, r) row => (d + (if diverse row then 1 else 0), r + (if refused row then 1 else 0))) (0, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem bounded_v6_census : census 1 60 = (54, 29) := by decide +kernel

theorem three_refuses :
    ramanujanRow ((List.range 4).map mobius).toArray 3 = [2, -1, -1] ∧ refused [2, -1, -1] = true := by
  decide +kernel

end Reasoning.GradeTwo.V6Census
