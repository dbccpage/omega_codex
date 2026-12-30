import ExpV2Mid

-- Export-IR v2 fixture: census controls behind several imported declarations.

namespace ExpV2Top
/-- custom axiom behind `hidden2` (module Mid) and `hidden1` (module Base) -/
theorem hidden3 (n : Nat) : n = n + 0 := ExpV2Mid.hidden2 n
/-- shadowed standard names: `Fake.propext`, `Fake.Classical.choice` -/
theorem shadowed : True ∧ True := ⟨Fake.propext, Fake.Classical.choice⟩
/-- `sorryAx` -/
theorem withSorry : 1 = 2 := sorry
/-- native decision: auxiliary `_native` axiom -/
theorem nativeDec : 10 < 20 := by decide +native
/-- genuine standard axioms -/
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
/-- constructive: no axioms -/
theorem constructive : 1 + 1 = 2 := rfl
def constructiveDef : Nat := 3
end ExpV2Top
