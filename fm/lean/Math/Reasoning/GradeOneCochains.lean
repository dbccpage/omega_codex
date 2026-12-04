import WitnessedDifference.Obstruction

namespace Reasoning.GradeOneCochains
set_option maxRecDepth 8000

open WitnessedDifference.Obstruction

/-- Weights, defects, and signed dual flows are in units of 1/60. A potential is
given by integer coordinates in units 1/(60*d), with d positive.
The weighted residual below is consequently measured in units 1/(3600*d). -/
structure Edge where
  tail : Nat
  head : Nat
  weight : Int
  defect : Int
  flow : Int
  deriving Repr

def gradient (f : Nat → Int) (e : Edge) := f e.head - f e.tail

def cost (es : List Edge) (d : Int) (f : Nat → Int) :=
  sumOver es (fun e => e.weight * qabs (e.defect*d - gradient f e))

def dual (es : List Edge) := sumOver es (fun e => e.flow * e.defect)

theorem scaled_pairing (es : List Edge) (d : Int) :
    sumOver es (fun e => e.flow * (e.defect*d)) = dual es * d := by
  induction es with
  | nil => simp [dual]
  | cons e es ih => simp only [sumOver_cons, dual, Int.add_mul, Int.mul_assoc] at ih ⊢; rw [ih]

theorem certificate (es : List Edge)
    (cycle : ∀ f, sumOver es (fun e => e.flow * gradient f e) = 0)
    (cap : ∀ e ∈ es, -e.weight ≤ e.flow ∧ e.flow ≤ e.weight) (d : Int) (f : Nat → Int) :
    dual es * d ≤ cost es d f := by
  rw [← scaled_pairing]
  exact dual_certificate_lower_bound es Edge.flow Edge.weight (fun e => e.defect*d) gradient cycle cap f

/-- The homogeneous coordinates allow every finite tuple of rational potentials.
Here (a,b) denotes a/b with b positive. The last equality clears denominators. -/
theorem common_denominator (xs : List (Int × Int)) (pos : ∀ q ∈ xs, 0 < q.2) :
    ∃ d : Int, 0 < d ∧ ∀ q ∈ xs, ∃ k : Int, k*q.2 = q.1*(60*d) := by
  induction xs with
  | nil => exact ⟨1, by decide, fun _ h => by cases h⟩
  | cons q qs ih =>
    have hq := pos q List.mem_cons_self
    obtain ⟨d, hd, all⟩ := ih (fun j hj => pos j (List.mem_cons_of_mem q hj))
    refine ⟨d*q.2, Int.mul_pos hd hq, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨j.1*(60*d), by simp only [Int.mul_assoc]⟩
    · obtain ⟨k,hk⟩ := all j hj
      refine ⟨k*q.2, ?_⟩
      calc (k*q.2)*j.2 = (k*j.2)*q.2 := by rw [Int.mul_assoc, Int.mul_comm q.2, ← Int.mul_assoc]
           _ = j.1*(60*(d*q.2)) := by rw [hk]; simp only [Int.mul_assoc]

def k9 : List Edge := [
  ⟨0,1,30,0,30⟩,
  ⟨0,2,60,30,60⟩,
  ⟨0,3,20,0,10⟩,
  ⟨0,4,30,-30,-30⟩,
  ⟨0,5,60,0,-30⟩,
  ⟨0,6,20,30,20⟩,
  ⟨0,7,30,0,0⟩,
  ⟨0,8,60,-30,-60⟩,
  ⟨1,2,20,0,-20⟩,
  ⟨1,3,30,30,30⟩,
  ⟨1,4,60,0,-40⟩,
  ⟨1,5,20,-30,-20⟩,
  ⟨1,6,30,0,30⟩,
  ⟨1,7,60,30,60⟩,
  ⟨1,8,20,0,-10⟩,
  ⟨2,3,60,0,0⟩,
  ⟨2,4,20,30,20⟩,
  ⟨2,5,30,0,30⟩,
  ⟨2,6,60,-30,-60⟩,
  ⟨2,7,20,0,20⟩,
  ⟨2,8,30,30,30⟩,
  ⟨3,4,30,0,0⟩,
  ⟨3,5,60,30,60⟩,
  ⟨3,6,20,0,10⟩,
  ⟨3,7,30,-30,-30⟩,
  ⟨3,8,60,0,0⟩,
  ⟨4,5,20,0,-20⟩,
  ⟨4,6,30,30,30⟩,
  ⟨4,7,60,0,-40⟩,
  ⟨4,8,20,-30,-20⟩,
  ⟨5,6,60,0,0⟩,
  ⟨5,7,20,30,20⟩,
  ⟨5,8,30,0,0⟩,
  ⟨6,7,30,0,-30⟩,
  ⟨6,8,60,30,60⟩,
  ⟨7,8,20,0,0⟩]

theorem k9_circulation (f : Nat → Int) :
    sumOver k9 (fun e => e.flow * gradient f e) = 0 := by
  simp only [k9, sumOver_cons, sumOver_nil, gradient, Int.mul_sub]
  omega

theorem k9_capacity : ∀ e ∈ k9, -e.weight ≤ e.flow ∧ e.flow ≤ e.weight := by
  exact List.all_eq_true.mp (show k9.all (fun e => decide (-e.weight ≤ e.flow ∧ e.flow ≤ e.weight)) = true from by decide) |> fun h e he => of_decide_eq_true (h e he)

theorem k9_optimum :
    cost k9 1 (fun _ => 0) * 12 = 61*3600 ∧
    ∀ d : Int, 0 < d → ∀ f : Nat → Int, 61*(3600*d) ≤ 12 * cost k9 d f := by
  refine ⟨by decide, ?_⟩
  intro d _ f
  have bound := certificate k9 k9_circulation k9_capacity d f
  have price : dual k9 = 18300 := by decide
  rw [price] at bound
  omega

def torus6 : List Edge := [
  ⟨0,1,30,20,30⟩,
  ⟨0,6,30,0,-30⟩,
  ⟨1,2,15,0,0⟩,
  ⟨1,7,30,0,30⟩,
  ⟨2,3,30,0,0⟩,
  ⟨2,8,30,0,-30⟩,
  ⟨3,4,15,0,0⟩,
  ⟨3,9,30,0,-15⟩,
  ⟨4,5,30,0,-15⟩,
  ⟨4,10,30,0,-15⟩,
  ⟨5,0,15,0,15⟩,
  ⟨5,11,30,-12,-30⟩,
  ⟨6,7,15,0,-15⟩,
  ⟨6,12,30,0,-30⟩,
  ⟨7,8,30,20,30⟩,
  ⟨7,13,15,0,-15⟩,
  ⟨8,9,15,0,0⟩,
  ⟨8,14,30,0,0⟩,
  ⟨9,10,30,0,0⟩,
  ⟨9,15,15,0,-15⟩,
  ⟨10,11,15,0,15⟩,
  ⟨10,16,30,-12,-30⟩,
  ⟨11,6,30,0,-15⟩,
  ⟨11,17,15,0,0⟩,
  ⟨12,13,30,0,15⟩,
  ⟨12,18,30,0,-30⟩,
  ⟨13,14,15,0,15⟩,
  ⟨13,19,30,0,-15⟩,
  ⟨14,15,30,20,30⟩,
  ⟨14,20,30,0,-15⟩,
  ⟨15,16,15,0,15⟩,
  ⟨15,21,30,-12,0⟩,
  ⟨16,17,30,0,15⟩,
  ⟨16,22,30,0,-30⟩,
  ⟨17,12,15,0,15⟩,
  ⟨17,23,30,0,0⟩,
  ⟨18,19,15,0,0⟩,
  ⟨18,24,30,0,-30⟩,
  ⟨19,20,30,0,0⟩,
  ⟨19,25,15,0,-15⟩,
  ⟨20,21,15,0,15⟩,
  ⟨20,26,30,-12,-30⟩,
  ⟨21,22,30,20,30⟩,
  ⟨21,27,15,0,-15⟩,
  ⟨22,23,15,0,0⟩,
  ⟨22,28,30,0,0⟩,
  ⟨23,18,30,0,0⟩,
  ⟨23,29,15,0,0⟩,
  ⟨24,25,30,0,0⟩,
  ⟨24,30,30,0,-30⟩,
  ⟨25,26,15,0,15⟩,
  ⟨25,31,30,-12,-30⟩,
  ⟨26,27,30,0,0⟩,
  ⟨26,32,30,0,-15⟩,
  ⟨27,28,15,0,0⟩,
  ⟨27,33,30,0,-15⟩,
  ⟨28,29,30,20,30⟩,
  ⟨28,34,30,0,-30⟩,
  ⟨29,24,15,0,0⟩,
  ⟨29,35,30,0,30⟩,
  ⟨30,31,15,0,15⟩,
  ⟨30,0,30,-12,-15⟩,
  ⟨31,32,30,0,-15⟩,
  ⟨31,1,15,0,0⟩,
  ⟨32,33,15,0,0⟩,
  ⟨32,2,30,0,-30⟩,
  ⟨33,34,30,0,0⟩,
  ⟨33,3,15,0,-15⟩,
  ⟨34,35,15,0,0⟩,
  ⟨34,4,30,0,-30⟩,
  ⟨35,30,30,20,30⟩,
  ⟨35,5,15,0,0⟩]


theorem torus6_circulation (f : Nat → Int) :
    sumOver torus6 (fun e => e.flow * gradient f e) = 0 := by
  simp only [torus6, sumOver_cons, sumOver_nil, gradient, Int.mul_sub]
  omega

theorem torus6_capacity : ∀ e ∈ torus6, -e.weight ≤ e.flow ∧ e.flow ≤ e.weight := by
  exact List.all_eq_true.mp (show torus6.all (fun e => decide (-e.weight ≤ e.flow ∧ e.flow ≤ e.weight)) = true from by decide) |> fun h e he => of_decide_eq_true (h e he)

theorem torus6_optimum :
    cost torus6 1 (fun i => if i = 15 ∨ i = 30 then 12 else 0) * 20 = 29*3600 ∧
    ∀ d : Int, 0 < d → ∀ f : Nat → Int, 29*(3600*d) ≤ 20 * cost torus6 d f := by
  refine ⟨by decide, ?_⟩
  intro d _ f
  have bound := certificate torus6 torus6_circulation torus6_capacity d f
  have price : dual torus6 = 5220 := by decide
  rw [price] at bound
  omega

end Reasoning.GradeOneCochains
