import Reasoning.GradeTwo.V6Census

namespace Reasoning.GradeTwo.V6Cyclotomic

open V6Census

/-- Integer polynomials stored from the constant coefficient upward. -/
abbrev Poly := Array Int

private def product (p q : Poly) : Poly :=
  (List.range p.size).foldl (init := Array.replicate (p.size + q.size - 1) 0) fun out i =>
    (List.range q.size).foldl (init := out) fun coeffs j =>
      coeffs.modify (i+j) (· + p[i]! * q[j]!)

private def cancelLead (q : Poly) (r : Poly) (i : Nat) (a : Int) : Poly :=
  (List.range q.size).foldl (init := r) fun coeffs j => coeffs.modify (i+j) (· - a * q[j]!)

/-- Monic division, visiting every possible quotient term in descending degree. -/
private def divideMonic (p q : Poly) : Poly × Poly :=
  let width := p.size + 1 - q.size
  ((List.range width).reverse).foldl (init := (Array.replicate width 0, p)) fun (quotient, rem) i =>
    let lead := rem[i+q.size-1]!
    (quotient.set! i lead, cancelLead q rem i lead)

private def binomial (n : Nat) : Poly := (Array.replicate (n+1) 0 |>.set! 0 (-1)).set! n 1

private def properFactors (table : Array Poly) (n : Nat) : Poly :=
  (List.range' 1 (n-1)).foldl (init := #[1]) fun out d =>
    if n % d = 0 then product out table[d]! else out

def cyclotomicTable (bound : Nat) : Array Poly :=
  (List.range' 1 bound).foldl (init := #[#[1]]) fun table n =>
    table.push (divideMonic (binomial n) (properFactors table n)).1

private def cyclicPowers (n : Nat) (units : List Nat) (a : Nat) : Poly :=
  units.foldl (init := Array.replicate n 0) fun coeffs j => coeffs.modify ((a*j) % n) (· + 1)

private def reduceRepresentative (p phi : Poly) : Option Int :=
  let (q, remainder) := divideMonic p phi
  let c := remainder[0]!
  if (product q phi).modify 0 (· + c) == p then some c else none

/-- Require the monic factors to multiply back to `X^n - 1` and test every residue. -/
def checkRow (table : Array Poly) (mu : Array Int) (n : Nat) : Bool :=
  let phi := table[n]!
  let units := (List.range n).filter (fun j => n.gcd j == 1)
  let powers := cyclicPowers n units
  let divisors := (List.range' 1 n).filter (fun d => n % d == 0)
  let representatives := divisors.foldl (init := Array.replicate (n+1) none) fun rows d =>
    let p := powers d
    rows.set! d (some (p, reduceRepresentative p phi))
  phi[phi.size-1]! == 1 && product (properFactors table n) phi == binomial n &&
    ((ramanujanRow mu n).zipIdx).all (fun (c, a) =>
      match representatives[n.gcd a]! with
      | some (p, some value) => value == c && powers a == p
      | _ => false)

def checkBlock (start length : Nat) : Bool :=
  let table := cyclotomicTable (start+length-1)
  let mu := ((List.range (start+length)).map mobius).toArray
  (List.range' start length).all (checkRow table mu)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 400000 in
theorem first_ten_cyclotomic_rows : checkBlock 1 10 = true := by decide +kernel

end Reasoning.GradeTwo.V6Cyclotomic
