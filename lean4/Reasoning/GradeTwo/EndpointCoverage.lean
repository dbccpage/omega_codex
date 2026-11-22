import Reasoning.GradeTwo.IntervalBounds

namespace Reasoning.GradeTwo.EndpointCoverage

open IntervalBounds Lean.Grind
open WitnessedDifference.FiniteHermitianization WitnessedDifference.ConstructiveRationalHost

inductive Adjacent : List Q → Q → Q → Prop where
  | head (a b : Q) (tail : List Q) : Adjacent (a :: b :: tail) a b
  | tail (x : Q) {xs : List Q} {a b : Q} : Adjacent xs a b → Adjacent (x :: xs) a b

theorem bracket_or_endpoint (first x : Q) (rest : List Q)
    (sorted : (first :: rest).Pairwise (· < ·)) (floor : first ≤ x)
    (ceiling : ∃ high ∈ first :: rest, x ≤ high) :
    x ∈ first :: rest ∨ ∃ a b, Adjacent (first :: rest) a b ∧ a < x ∧ x < b ∧
      ∀ y ∈ first :: rest, y ≤ a ∨ b ≤ y := by
  induction rest generalizing first with
  | nil =>
    obtain ⟨high, member, upper⟩ := ceiling
    have eq : high = first := List.mem_singleton.mp member
    subst high
    exact Or.inl (List.mem_singleton.mpr (Std.le_antisymm upper floor))
  | cons next rest ih =>
    by_cases here : x = first
    · exact Or.inl (List.mem_cons.mpr (Or.inl here))
    by_cases atNext : x = next
    · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl atNext)))
    have strict : first < x := Std.lt_iff_le_and_not_ge.mpr
      ⟨floor, fun h => here (Std.le_antisymm h floor)⟩
    obtain ⟨orderedHead, orderedTail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨orderedNext, _⟩ := List.pairwise_cons.mp orderedTail
    by_cases beforeNext : x ≤ next
    · have upper : x < next := Std.lt_iff_le_and_not_ge.mpr
        ⟨beforeNext, fun h => atNext (Std.le_antisymm beforeNext h)⟩
      refine Or.inr ⟨first, next, .head first next rest, strict, upper, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl (Std.le_refl _)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr (Std.le_refl _)
        · exact Or.inr (Std.le_of_lt (orderedNext y hy))
    · have nextBelow : next ≤ x := Std.le_of_lt (Std.not_le.mp beforeNext)
      obtain ⟨high, inList, upper⟩ := ceiling
      have highTail : high ∈ next :: rest := by
        rcases List.mem_cons.mp inList with rfl | h
        · exact ((Std.not_le.mpr strict) upper).elim
        · exact h
      rcases ih next orderedTail nextBelow ⟨high, highTail, upper⟩ with h | ⟨a, b, pair, ha, hb, outside⟩
      · exact Or.inl (List.mem_cons_of_mem first h)
      · refine Or.inr ⟨a, b, .tail first pair, ha, hb, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rcases outside next (List.mem_cons.mpr (Or.inl rfl)) with h | h
          · exact Or.inl (Std.le_trans (Std.le_of_lt (orderedHead next (List.mem_cons.mpr (Or.inl rfl)))) h)
          · exact ((Std.not_le.mpr hb) (Std.le_trans h nextBelow)).elim
        · exact outside y hy

def midpoint (a b : Q) : Q := (a+b)/2

theorem midpoint_inside (a b : Q) (h : a < b) : a < midpoint a b ∧ midpoint a b < b := by
  let half : Q := (2 : Q)⁻¹
  have pos : 0 < half := by decide +kernel
  have halves : half+half = 1 := by decide +kernel
  have twice (x : Q) : (x+x)*half = x := by
    rw [Q.add_mul, Q.mul_comm x half, ← Q.add_mul, halves, Q.one_mul]
  change a < (a+b)*half ∧ (a+b)*half < b
  have low := OrderedRing.mul_lt_mul_of_pos_right (OrderedAdd.add_lt_right a h) pos
  have high := OrderedRing.mul_lt_mul_of_pos_right (OrderedAdd.add_lt_left h b) pos
  exact ⟨by simpa only [twice] using low, by simpa only [twice] using high⟩

theorem matched_gap_membership (a b x y lo hi : Q) (ax : a < x) (xb : x < b)
    (ay : a < y) (yb : y < b) (lower : lo ≤ a ∨ b ≤ lo) (upper : hi ≤ a ∨ b ≤ hi) :
    inReport lo hi x ↔ inReport lo hi y := by
  have compare (v w : Q) (av : a < v) (wb : w < b) (order : v ≤ w) :
      inReport lo hi v ↔ inReport lo hi w := by
    apply membership_constant_between_endpoints lo hi v w order
    · exact lower.elim (fun h => Or.inl (Std.lt_of_le_of_lt h av))
        (fun h => Or.inr (Std.lt_of_lt_of_le wb h))
    · exact upper.elim (fun h => Or.inl (Std.lt_of_le_of_lt h av))
        (fun h => Or.inr (Std.lt_of_lt_of_le wb h))
  rcases Std.le_total (a := x) (b := y) with h | h
  · exact compare x y ax yb h
  · exact (compare y x ay xb h).symm

/-- A reading with nonempty support has the same signature as a listed endpoint or midpoint. -/
theorem nonempty_signature_representative {State : Type} (lo hi : State → Q)
    (endpoints : List Q) (sorted : endpoints.Pairwise (· < ·))
    (listed : ∀ s, lo s ∈ endpoints ∧ hi s ∈ endpoints) (x : Q)
    (nonempty : ∃ s, inReport (lo s) (hi s) x) :
    ∃ value, (value ∈ endpoints ∨ ∃ a b, Adjacent endpoints a b ∧ value = midpoint a b) ∧
      ∀ s, inReport (lo s) (hi s) x ↔ inReport (lo s) (hi s) value := by
  obtain ⟨s, lower, upper⟩ := nonempty
  cases endpoints with
  | nil => exact (List.not_mem_nil (listed s).1).elim
  | cons first rest =>
    have floor : first ≤ x := by
      rcases List.mem_cons.mp (listed s).1 with same | later
      · exact same ▸ lower
      · exact Std.le_trans (Std.le_of_lt ((List.pairwise_cons.mp sorted).1 _ later)) lower
    rcases bracket_or_endpoint first x rest sorted floor ⟨hi s, (listed s).2, upper⟩ with endpoint|
        ⟨a, b, gap, ax, xb, outside⟩
    · exact ⟨x, Or.inl endpoint, fun _ => Iff.rfl⟩
    · have middle := midpoint_inside a b (Std.lt_trans ax xb)
      exact ⟨midpoint a b, Or.inr ⟨a, b, gap, rfl⟩, fun t =>
        matched_gap_membership a b x _ _ _ ax xb middle.1 middle.2
          (outside _ (listed t).1) (outside _ (listed t).2)⟩

end Reasoning.GradeTwo.EndpointCoverage
