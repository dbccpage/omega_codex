import WitnessedDifference.FiniteHermitianization

namespace Reasoning.PhaseAndAmplitude
open WitnessedDifference.FiniteHermitianization

/-- Central-coordinate group law and phase on |x⟩, prior to reduction mod p.
The shift is q, the frequency is r, and h represents the inverse of two. -/
def central (h q r z u v w : Int) := z+w+h*(q*v-r*u)
def phase (h q r z x : Int) := z-r*x-h*q*r

theorem schroedinger_difference (h q r z u v w x : Int) :
    phase h u v w x + phase h q r z (x+u) -
      phase h (q+u) (r+v) (central h q r z u v w) x = (h+h-1)*r*u := by
  unfold phase central
  int_ring

theorem prime_characters (p h c q r z u v w x : Int) (half : h+h-1 = p) :
    p ∣ c*(phase h u v w x + phase h q r z (x+u) -
      phase h (q+u) (r+v) (central h q r z u v w) x) ∧
    ((x+u)+q)%p = (x+(q+u))%p := by
  constructor
  · rw [schroedinger_difference,half]
    exact ⟨c*r*u,by simp only [Int.mul_comm,Int.mul_left_comm]⟩
  · rw [Int.add_assoc,Int.add_comm u q]

/-- Rational normalization data for a(x)=c(1+x), c²=3/7. Coefficients are
in ascending powers. The derivative of the amplitude divided by c is
one, and its second derivative is zero. -/
def derivative (p : List Q) : List Q :=
  (p.drop 1).zipIdx.map fun (a,n) => Q.ofInt (Int.ofNat (n+1))*a
def product (a b : List Q) : List Q :=
  match a with
  | [] => []
  | c::cs => (b.map (c*·)).zipWithAll (fun x y => x.getD 0 + y.getD 0) (0 :: product cs b)

def atPoint (x : Q) (p : List Q) := p.foldr (fun c r => c+x*r) 0

theorem harmonic_normalization :
    let amp : List Q := [1,1]
    let primitive : List Q := [0,3/7,3/7,1/7]
    derivative (derivative amp) = [] ∧ atPoint 1 amp ≠ atPoint 0 amp ∧
    derivative primitive = [3/7,6/7,3/7] ∧ atPoint 1 primitive-atPoint 0 primitive = 1 ∧
    let phase : List Q := []
    let density : List Q := derivative primitive
    derivative phase = [] ∧ product (derivative phase) (derivative phase) = [] ∧
    atPoint 1 (derivative (product density (derivative phase))) = 0 ∧
    (derivative (product density (derivative phase))).all (· == 0) = true := by decide +kernel

/-- Scale the off-diagonal imaginary coordinate by two before taking the
determinant. These entries give the actual quadratic form value at (1,-2). -/
theorem qubit_witness :
    let a : Q := 1
    let b : Q := 1/2
    let d : Q := 0
    (a*d-b*b = -1/4) ∧ a*1*1+b*1*(-2)+b*(-2)*1+d*(-2)*(-2) = -1 := by decide +kernel

theorem invisible_coordinate (t : Q) :
    (1:Q)*0-((1/2)*(1/2)+t*t) = -1/4 - t*t := by
  rw [show (1/2:Q)*(1/2) = 1/4 by decide +kernel,Q.mul_zero]
  rw [show (-1 / 4 : Q) = -(1/4) by decide +kernel]
  rat_ring

end Reasoning.PhaseAndAmplitude
