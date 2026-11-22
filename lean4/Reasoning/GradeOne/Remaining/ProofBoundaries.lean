namespace Reasoning.GradeOne.Remaining.ProofBoundaries

-- OWE-4281: one original term, the identity context, and an opaque shell.
inductive Term where | atom | shell (x : Term)
inductive Rewrites : Term → Term → Prop where
  | loop : Rewrites .atom .atom
  | lift {x y} : Rewrites x y → Rewrites (.shell x) (.shell y)

private theorem selfStep (x : Term) : Rewrites x x := by
  induction x with
  | atom => exact .loop
  | shell _ ih => exact .lift ih

theorem unary_loop : (∀ (C : Unit → Unit) (x y : Unit), x = y → C x = C y) ∧
    ¬ ∃ x : Term, ∀ y, ¬ Rewrites x y :=
  ⟨fun _ _ _ h => congrArg _ h, fun ⟨x,h⟩ => h x (selfStep x)⟩

-- OWE-4420
theorem modulus_squared : 1*1+2*2 = 5 ∧ (5:Nat)^2 ≠ 5 ∧
    (1:Int)^2-1^2 = 0 ∧ (1+1:Nat)^2 ≠ 1^2+1^2 ∧ 1^2+0^2 < 1^2+1^2 := by decide

-- OWE-4603
def addVec : List Int → List Int → List Int := List.zipWith (· + ·)
def dot (x y : List Int) : Int := (x.zipWith (· * ·) y).sum

theorem dot_truncates : dot [1] (addVec [1] []) ≠ dot [1] [1] + dot [1] [] := by decide

-- OWE-4604
theorem length_truncates : (addVec [1] []).length ≠ ([1] : List Int).length := by decide

-- OWE-4610
theorem zero_power : (0:Nat)^0+0^0+0^0 = 3 ∧ (0:Nat)^0+0^0+0^0 ≠ 0 := by decide

-- OWE-4703: residuals of the identity step at every tick of a nonzero history.
theorem identity_history : ∀ t : Fin 4, (fun _ : Fin 4 => (1:Int)) t -
    (fun _ : Fin 4 => (1:Int)) (t+1) = 0 ∧
    (fun _ : Fin 4 => (1:Int)) t - (fun _ : Fin 4 => (1:Int)) (t-1) = 0 := by decide

-- OWE-4711
theorem scaled_mass : (2:Nat)*1+3*1 = 5 ∧ 2*0+3*0 = 0 ∧ 5 ≠ 1 ∧
    ∀ i m : Fin 4, ¬ ((if i.val < 2 then m.val+1 else 0)=1 ∧
    (if i.val < 2 then 0 else m.val+1)=1) := by decide

-- OWE-4712: three pair constraints. Multiply every LP entry by two.
theorem fractional_cover : (1:Nat)+1 = 2 ∧ 1+1+1 = 3 ∧
    ∀ a b c : Bool, ((a || b) && (a || c) && (b || c)) = true →
      3 < 2 * (a.toNat + b.toNat + c.toNat) := by decide

-- OWE-4845
theorem cancelling_cardinal_errors :
    let w := [0]; let d := [1]; let b := [0]
    let survivors := w.filter (!d.contains ·)
    ((survivors ++ b).eraseDups).length = w.length - d.length + b.length ∧
    ¬ (∀ x ∈ d, x ∈ w) ∧ 0 ∈ survivors ∧ 0 ∈ b := by decide

-- OWE-6356: in the shipped accounting a one-tensor order has no merge steps.
theorem singleton_order : ([] : List Nat).sum = 0 ∧ ([] : List Nat).foldl max 0 = 0 ∧
    ([2] : List Nat).prod > 1 := by decide

-- OWE-4595: on the source carrier, arbitrary complement involution yields double-negation elimination.
theorem complement_involution_requires_dne
    (h : ∀ s : Unit → Prop, (fun x => ¬ ¬ s x) = s) (p : Prop) : ¬ ¬ p → p := by
  have eq := congrFun (h (fun _ => p)) ()
  exact Eq.mp eq

-- OWE-4601: the cover used to invoke connectedness is precisely pointwise decidability.
theorem complement_cover_iff {α : Type} (s : α → Prop) :
    (∀ x, s x ∨ ¬s x) ↔ (fun x => s x ∨ ¬s x) = (fun _ => True) := by
  constructor
  · intro h
    funext x
    exact propext ⟨fun _ => trivial, fun _ => h x⟩
  · intro h x
    exact (congrFun h x).mpr trivial

-- All predicates are open on the discrete singleton, so each predicate and its complement are open.
theorem singleton_connected (u v : Unit → Prop) (covers : ∀ x, u x ∨ v x) :
    (∀ x, u x) ∨ (∀ x, v x) := by
  rcases covers () with h|h
  · exact Or.inl (fun x => by cases x; exact h)
  · exact Or.inr (fun x => by cases x; exact h)

theorem singleton_clopens_require_em
    (classify : ∀ s : Unit → Prop, (∀ x, ¬s x) ∨ (∀ x, s x)) (p : Prop) : p ∨ ¬p := by
  rcases classify (fun _ => p) with h|h
  · exact Or.inr (h ())
  · exact Or.inl (h ())

end Reasoning.GradeOne.Remaining.ProofBoundaries
