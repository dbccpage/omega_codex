/-! Exact scalar recovery in integer units with unrounded half-integer outputs. -/

namespace FiberMinimax

/-- `center` encodes twice a prediction and `radius` twice its error allowance. -/
def Within (value center radius : Int) : Prop :=
  2 * value - center ≤ radius ∧ center - 2 * value ≤ radius

theorem midpoint_within {lo hi value : Int} (low : lo ≤ value) (high : value ≤ hi) :
    Within value (lo + hi) (hi - lo) := by
  unfold Within
  exact ⟨by omega, by omega⟩

theorem endpoints_force_radius {lo hi center radius : Int}
    (low : Within lo center radius) (high : Within hi center radius) :
    hi - lo ≤ radius := by
  unfold Within at low high
  omega

theorem attained_minimax {S O : Type} (report : S → O) (value : S → Int)
    (lo hi : O → Int) (radius : Int)
    (low : ∀ s, lo (report s) ≤ value s)
    (high : ∀ s, value s ≤ hi (report s))
    (width : ∀ s, hi (report s) - lo (report s) ≤ radius)
    (first last : S) (same : report first = report last)
    (attains : value last - value first = radius) :
    (∀ s, Within (value s) (lo (report s) + hi (report s)) radius) ∧
    (∀ (decode : O → Int) (allowance : Int),
      (∀ s, Within (value s) (decode (report s)) allowance) → radius ≤ allowance) := by
  constructor
  · intro s
    obtain ⟨left, right⟩ := midpoint_within (low s) (high s)
    exact ⟨Int.le_trans left (width s), Int.le_trans right (width s)⟩
  · intro decode allowance fits
    have highFits := fits last
    rw [← same] at highFits
    exact attains ▸ endpoints_force_radius (fits first) highFits

#print axioms midpoint_within
#print axioms endpoints_force_radius
#print axioms attained_minimax

end FiberMinimax
