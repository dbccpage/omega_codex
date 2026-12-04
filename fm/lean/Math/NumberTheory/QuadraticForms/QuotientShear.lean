import Std

namespace QuotientShear

/-- The first column of the unimodular matrix ((t,-1),(1,0)) is (t,1). -/
def visibleGram (t : Int) := t * t + 1

/-- Determinant of the full Gram matrix ((t²+1,-t),(-t,1)). -/
theorem fullGram (t : Int) : visibleGram t * 1 - (-t) * (-t) = 1 := by
  unfold visibleGram
  grind

/-- Increasing the parameter by its visible Gram determinant preserves its class mod 5. -/
def parameter : Nat → Int
  | 0 => 2
  | n + 1 => parameter n + visibleGram (parameter n)

private theorem gramFactor (u : Int) :
    visibleGram ((5*u+2) + visibleGram (5*u+2)) =
      visibleGram (5*u+2) * 5 * (5*u*u+6*u+2) := by
  unfold visibleGram
  grind

/-- At every step the visible Gram determinant acquires another factor of 5,
    while the full determinant in fullGram stays one. -/
theorem powerFive (n : Nat) :
    ∃ u h : Int, parameter n = 5*u+2 ∧ visibleGram (parameter n) = (5:Int)^(n+1)*h := by
  induction n with
  | zero => exact ⟨0, 1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u, h, hu, hh⟩ := ih
    refine ⟨5*u*u+5*u+1, h*(5*u*u+6*u+2), ?_, ?_⟩
    · rw [parameter, hu]
      unfold visibleGram
      grind
    · rw [parameter, hu, gramFactor, ← hu, hh, Int.pow_succ (5:Int) (n+1)]
      grind

#print axioms fullGram
#print axioms powerFive
end QuotientShear
