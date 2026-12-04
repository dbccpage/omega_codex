/-! Decoding a complete finite table, or exhibiting two rows that forbid a decoder. -/
namespace Reasoning.FiniteTable
variable {X A B : Type} [DecidableEq A] [DecidableEq B]

def pairs (xs : List X) : List (X × X) := xs.flatMap fun x => xs.map fun y => (x,y)

def collision? (xs : List X) (p : X → A) (q : X → B) :=
  (pairs xs).find? fun z => decide (p z.1 = p z.2 ∧ q z.1 ≠ q z.2)

def lookup (xs : List X) (p : X → A) (q : X → B) (a : A) : Option B :=
  ((xs.find? fun x => decide (p x = a))).map q

inductive Verdict (p : X → A) (q : X → B) where
  | decoded (d : A → Option B) (replays : ∀ x, d (p x) = some (q x))
  | collision (x y : X) (same : p x = p y) (different : q x ≠ q y)

def inspect (xs : List X) (complete : ∀ x, x ∈ xs) (p : X → A) (q : X → B) : Verdict p q :=
  match h : collision? xs p q with
  | some z =>
    have ok := List.find?_some (p := fun t : X × X => decide (p t.1 = p t.2 ∧ q t.1 ≠ q t.2)) h
    have witness := of_decide_eq_true ok
    .collision z.1 z.2 witness.1 witness.2
  | none => .decoded (lookup xs p q) (by
      intro x
      unfold lookup
      cases found : xs.find? (fun y => decide (p y = p x)) with
      | none => exact False.elim (List.find?_eq_none.mp found x (complete x) (by simp))
      | some y =>
        have same : p y = p x := of_decide_eq_true (List.find?_some (p := fun t => decide (p t = p x)) found)
        have inside : (y,x) ∈ pairs xs := List.mem_flatMap.mpr
          ⟨y, complete y, List.mem_map.mpr ⟨x,complete x,rfl⟩⟩
        have ng := List.find?_eq_none.mp h (y,x) inside
        have agree : q y = q x := by
          by_cases e : q y = q x
          · exact e
          · exact False.elim (ng (decide_eq_true ⟨same,e⟩))
        exact congrArg some agree)

/-- A finite carrier is supplied by an exhaustive list. Equality is decidable only on the two report types. -/
theorem finite_table_dichotomy (xs : List X) (complete : ∀ x, x ∈ xs) (p : X → A) (q : X → B) :
    (∃ d : A → Option B, ∀ x, d (p x) = some (q x)) ∨
    ∃ x y, p x = p y ∧ q x ≠ q y := by
  cases inspect xs complete p q with
  | decoded d h => exact .inl ⟨d,h⟩
  | collision x y h e => exact .inr ⟨x,y,h,e⟩

omit [DecidableEq A] [DecidableEq B] in
theorem collision_excludes_decoder (p : X → A) (q : X → B) {x y}
    (same : p x = p y) (different : q x ≠ q y) :
    ¬ ∃ d : A → Option B, ∀ z, d (p z) = some (q z) := by
  rintro ⟨d,h⟩
  exact different (Option.some.inj ((h x).symm.trans ((congrArg d same).trans (h y))))

end Reasoning.FiniteTable
