import WitnessedDifference.DyadicPresentation

/-! Signed dyadic actions. Quantizing individual steps incurs less than one coarse tick
per step, independently of sign and of the chosen path. -/
namespace WitnessedDifference.ActionPhaseRefinement

def floorTotal (D : Int) (cost : List Int) : Int := ((cost.map (· / D)).sum) * D

theorem error_eq_remainders (D : Int) (cost : List Int) :
    cost.sum - floorTotal D cost = (cost.map (· % D)).sum := by
  induction cost with
  | nil => simp [floorTotal]
  | cons a t ih =>
    change a+t.sum - (a/D + (t.map (· / D)).sum)*D = a%D + (t.map (· % D)).sum
    rw [Int.add_mul]
    have eq := Int.emod_add_ediv_mul a D
    unfold floorTotal at ih
    omega

theorem accumulated_rounding (D : Int) (pos : 0 < D) (cost : List Int) :
    0 ≤ cost.sum - floorTotal D cost ∧
    cost.sum - floorTotal D cost ≤ (cost.length : Int) * (D-1) := by
  rw [error_eq_remainders]
  induction cost with
  | nil => simp
  | cons a t ih =>
    have hl := Int.emod_nonneg a (Int.ne_of_gt pos)
    have hu := Int.emod_lt_of_pos a pos
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul,
      Int.one_mul]
    exact ⟨Int.add_nonneg hl ih.1, by omega⟩

theorem refinement_preserves_phase (k : Int) (N : Int) :
    (2*k) % (2*N) = 2*(k%N) :=
  Int.mul_emod_mul_of_pos k N (by decide)

theorem join_cost (D : Int) (left right : List Int) :
    floorTotal D (left ++ right) = floorTotal D left + floorTotal D right := by
  simp [floorTotal, Int.add_mul]

end WitnessedDifference.ActionPhaseRefinement
