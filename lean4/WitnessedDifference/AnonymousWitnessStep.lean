import Init

namespace WitnessedDifference.AnonymousWitnessStep

/-- Commuting with every transposition is required of a deterministic named-site update
that uses only equality and treats all names alike. -/
def swap {V : Type} [DecidableEq V] (a b x : V) : V :=
  if x=a then b else if x=b then a else x

theorem swap_twice {V : Type} [DecidableEq V] (a b x : V) :
    swap a b (swap a b x) = x := by
  by_cases e : a=b
  · subst b
    by_cases h : x=a <;> simp [swap,h]
  · by_cases h : x=a
    · subst x; simp [swap,Ne.symm e]
    · by_cases g : x=b
      · subst x; simp [swap,Ne.symm e]
      · simp [swap,h,g]

def Commutes {V : Type} [DecidableEq V] (step : V → V) :=
  ∀ a b x, step (swap a b x) = swap a b (step x)

theorem fixed_of_third_site {V : Type} [DecidableEq V] (step : V → V) (anon : Commutes step)
    (third : ∀ x y : V, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y) (x : V) : step x=x := by
  by_cases e : step x=x
  · exact e
  · obtain ⟨z,zx,zy⟩ := third x (step x) (Ne.symm e)
    have move := anon (step x) z x
    rw [show swap (step x) z x = x by simp [swap, Ne.symm e, Ne.symm zx],
      show swap (step x) z (step x) = z by simp [swap]] at move
    exact False.elim (zy move.symm)

def run {V : Type} (step : V → V) (x : V) : Nat → V
  | 0 => x
  | k+1 => step (run step x k)

theorem no_new_observation {V R : Type} [DecidableEq V] (step : V → V) (anon : Commutes step)
    (third : ∀ x y : V, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y) (obs : V → R) (x : V) (k : Nat) :
    obs (run step x k) = obs x := by
  have eq : run step x k = x := by
    induction k with
    | zero => rfl
    | succ k ih => exact (fixed_of_third_site step anon third _).trans ih
  exact congrArg obs eq

theorem bool_escape_ends (step : Bool → Bool) (x : Bool) :
    step (step x)=x ∨ step (step x)=step x := by
  cases x <;> cases f : step false <;> cases t : step true <;> simp [f,t]

end WitnessedDifference.AnonymousWitnessStep
