import WitnessedDifference.FourIntervalGluing

namespace WitnessedDifference.IntervalCandidateSearch

open FourIntervalGluing

/-- A candidate suffices for every assignment of integer endpoints to
    four nonempty closed intervals. The four diagonal bounds are given. -/
def Sound (select : Fin 4 → Fin 4 → Bool) : Prop :=
  ∀ lo hi : Fin 4 → Int,
    (∀ i, lo i ≤ hi i) →
    (∀ i j, select i j = true → lo i ≤ hi j) →
    ∃ z : Int, ∀ i, lo i ≤ z ∧ z ≤ hi i

theorem sound_iff_all_cross (select : Fin 4 → Fin 4 → Bool) :
    Sound select ↔ ∀ i j, i ≠ j → select i j = true := by
  constructor
  · intro sound i j different
    cases h : select i j with
    | true => rfl
    | false =>
      obtain ⟨diagonal, cross, none⟩ := each_cross_inequality_is_needed i j different
      exfalso
      apply none
      apply sound _ _ diagonal
      intro a b picked
      by_cases same : a = b
      · subst b
        exact diagonal a
      · apply cross a b same
        by_cases ai : a = i
        · right
          intro bj
          subst a
          subst b
          rw [h] at picked
          contradiction
        · exact Or.inl ai
  · intro all lo hi diagonal selected
    have cross (i j : Fin 4) (h : i ≠ j) : lo i ≤ hi j :=
      selected i j (all i j h)
    obtain ⟨z, h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩ :=
      four_closed_helly (lo 0) (lo 1) (lo 2) (lo 3) (hi 0) (hi 1) (hi 2) (hi 3)
        (diagonal 0) (diagonal 1) (diagonal 2) (diagonal 3)
        ⟨cross 0 1 (by decide), cross 1 0 (by decide)⟩
        ⟨cross 0 2 (by decide), cross 2 0 (by decide)⟩
        ⟨cross 0 3 (by decide), cross 3 0 (by decide)⟩
        ⟨cross 1 2 (by decide), cross 2 1 (by decide)⟩
        ⟨cross 1 3 (by decide), cross 3 1 (by decide)⟩
        ⟨cross 2 3 (by decide), cross 3 2 (by decide)⟩
    refine ⟨z, fun i => ?_⟩
    have hv := i.isLt
    have cases4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases cases4 with h | h | h | h
    · have eq : i = 0 := Fin.ext h
      subst i
      exact ⟨h0l, h0u⟩
    · have eq : i = 1 := Fin.ext h
      subst i
      exact ⟨h1l, h1u⟩
    · have eq : i = 2 := Fin.ext h
      subst i
      exact ⟨h2l, h2u⟩
    · have eq : i = 3 := Fin.ext h
      subst i
      exact ⟨h3l, h3u⟩

def orderedCross : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun i => (List.finRange 4).filterMap fun j =>
    if i = j then none else some (i, j)

/-- Bit positions agree with the Python search receipt and the Rust oracle. -/
theorem ordered_cross_encoding :
    orderedCross = [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3),
      (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)] := by decide

def select (mask : Nat) (i j : Fin 4) : Bool :=
  orderedCross.zipIdx.any fun ((a, b), bit) => i == a && j == b && mask.testBit bit

def passes (mask : Nat) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => (i == j) || select mask i j

theorem passes_iff_sound (mask : Nat) : passes mask = true ↔ Sound (select mask) := by
  rw [sound_iff_all_cross]
  simp only [passes, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, beq_iff_eq, true_implies]
  constructor
  · intro h i j different
    exact (h i j).resolve_left different
  · intro h i j
    by_cases same : i = j
    · exact Or.inl same
    · exact Or.inr (h i j same)

def survivors : List Nat := (List.range (2 ^ orderedCross.length)).filter passes

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem unique_survivor : survivors = [4095] := by decide

/-- The finite enumeration and universal soundness statement agree on the
    entire twelve-bit candidate domain. -/
theorem bounded_sound_iff_unique (mask : Nat) (inRange : mask < 4096) :
    Sound (select mask) ↔ mask = 4095 := by
  have size : (2 ^ orderedCross.length : Nat) = 4096 := by
    rw [ordered_cross_encoding]
    decide
  have member : mask ∈ List.range (2 ^ orderedCross.length) :=
    List.mem_range.mpr (size.symm ▸ inRange)
  have surviving : mask ∈ survivors ↔ passes mask = true := by
    simp [survivors, member]
  rw [← passes_iff_sound, ← surviving, unique_survivor, List.mem_singleton]

#print axioms sound_iff_all_cross
#print axioms ordered_cross_encoding
#print axioms passes_iff_sound
#print axioms unique_survivor
#print axioms bounded_sound_iff_unique

end WitnessedDifference.IntervalCandidateSearch
