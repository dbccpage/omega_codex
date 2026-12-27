/-! Exact integer repair laws for Woland. W-RUN does not execute these laws. -/
set_option autoImplicit false
namespace OmegaEngine.Moscow.Woland

universe u
variable {α : Type u}

def aggregate (contribution : α → Int) : List α → Int
  | [] => 0
  | x :: xs => contribution x + aggregate contribution xs

def replaceFirst [DecidableEq α] (old fresh : α) : List α → List α
  | [] => []
  | x :: xs => if x = old then fresh :: xs else x :: replaceFirst old fresh xs

theorem aggregate_replaceFirst [DecidableEq α]
    (contribution : α → Int) (old fresh : α) :
    ∀ state, old ∈ state →
      aggregate contribution (replaceFirst old fresh state) =
        aggregate contribution state + (contribution fresh - contribution old) := by
  intro state
  induction state with
  | nil => simp
  | cons head tail ih =>
      by_cases h : head = old
      · subst head
        simp [replaceFirst, aggregate]
        omega
      · simp only [replaceFirst, h, ↓reduceIte, List.mem_cons]
        intro hmem
        rcases hmem with hhead | htail
        · exact (h hhead.symm).elim
        · simp only [aggregate]
          rw [ih htail]
          omega

def replacementDelta (contribution : α → Int) (old fresh : α) : Int :=
  contribution fresh - contribution old

theorem replacementDelta_self (contribution : α → Int) (x : α) :
    replacementDelta contribution x x = 0 := by simp [replacementDelta]

theorem replacementDelta_telescopes (contribution : α → Int) (a b c : α) :
    replacementDelta contribution a b + replacementDelta contribution b c =
      replacementDelta contribution a c := by
  simp [replacementDelta]; omega

theorem aggregate_replaceFirst_eq_delta [DecidableEq α]
    (contribution : α → Int) (old fresh : α) (state : List α)
    (present : old ∈ state) :
    aggregate contribution (replaceFirst old fresh state) =
      aggregate contribution state + replacementDelta contribution old fresh := by
  exact aggregate_replaceFirst contribution old fresh state present

theorem integer_delta_large_control :
    (2 ^ 53 : Int) + 1 - 2 ^ 53 = 1 := by decide

end OmegaEngine.Moscow.Woland
