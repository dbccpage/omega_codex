import WitnessedDifference.DiscreteNoetherLadder

namespace Reasoning.GradeTwo.NoetherLadderCensus

open WitnessedDifference.DiscreteNoetherLadder

def coordinates : List Int := [-2, -1, 0, 1, 2]
def points : List P := coordinates.flatMap fun a => coordinates.map fun b => (a, b)
def directions : List P := [(1, 0), (0, 1), (2, -1)]
def stridedPoints : List P := (points.zipIdx.filter fun (_, i) => i % 2 == 0).map Prod.fst

theorem exact_dual_evaluation (c : Int) (a b v : P) :
    (central c).evalD (fun i => ⟨slots a b i, first v i⟩) =
      ⟨(central c).eval (slots a b), -2 * dot (psub b a) v - 2 * c * dot a v⟩ ∧
    D₂ (central c) a b v = 2 * dot (psub b a) v := by
  refine ⟨?_, d2_central c a b v⟩
  rw [evalD_eq]
  change Dual.mk _ (D₁ (central c) a b v) = _
  rw [d1_central]

theorem generated_eight_point_histories (c : Int) (a b : P) (edge : Fin 7) :
    let q := solve c a b
    charge (central c) rot (q edge.val) (q (edge.val + 1)) = 2 * (a.1 * b.2 - a.2 * b.1) :=
  (solve_charge_const c a b edge.val).trans (central_charge c a b)

def anisotropicFailures : Nat :=
  points.foldl (fun count a => count + points.countP
    (fun b => D₁ aniso a b (rot a) + D₂ aniso a b (rot b) != 0)) 0

def arbitraryChargeMoves : Nat :=
  stridedPoints.foldl (fun count a => count + stridedPoints.foldl (fun middle b =>
    middle + stridedPoints.countP (fun d => charge (central 0) rot a b != charge (central 0) rot b d)) 0) 0

theorem declared_grid_counts :
    points.length = 25 ∧ coordinates.length * points.length ^ 2 * directions.length = 9375 ∧
    points.length ^ 2 = 625 ∧ coordinates.length * points.length ^ 2 = 3125 ∧
    stridedPoints.length ^ 3 = 2197 := by decide

theorem moving_charge_and_invariance_census :
    anisotropicFailures = 400 ∧ arbitraryChargeMoves = 1528 := by
  decide +kernel

end Reasoning.GradeTwo.NoetherLadderCensus
