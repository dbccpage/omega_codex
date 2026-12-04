/-!
Batch 01 cochain, cycle, retraction, and two-point floor statements.

These are the ledger rows, not a renaming of a nearby theorem. The triangle
Hodge fixture in `FiniteStructures` stays a fixture. The integer minimax row
uses the source hypothesis `a + b = 2 * m`.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.Cochains

def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

theorem absInt_nonneg (a : Int) : 0 ≤ absInt a := by
  unfold absInt
  split <;> omega

theorem absInt_eq_zero (a : Int) : absInt a = 0 ↔ a = 0 := by
  unfold absInt
  constructor
  · intro h
    split at h <;> omega
  · intro h
    subst h
    split <;> omega

def cycleD1 (h1 h2 h3 : Int) : Int :=
  h1 + h2 - h3

def openD0 (x0 x1 x2 : Int) : Int × Int × Int :=
  (x1 - x0, x2 - x1, x2 - x0)

/-- `LGGR-PVII-C-10`: coboundaries are closed, `(1,1,1)` is not, and `(1,1,2)` is exact. -/
theorem d1_d0_and_exactness :
    (∀ x0 x1 x2 : Int, cycleD1 (x1 - x0) (x2 - x1) (x2 - x0) = 0) ∧
    cycleD1 1 1 1 = 1 ∧
    openD0 0 1 2 = (1, 1, 2) := by
  refine ⟨?_, by decide, by decide⟩
  intro _ _ _
  unfold cycleD1
  omega

def repairL1 (h1 h2 h3 x0 x1 x2 : Int) : Int :=
  absInt (h1 - (x1 - x0)) + absInt (h2 - (x2 - x1)) + absInt (h3 - (x2 - x0))

/-- `LGGR-PVII-C-09`: the dual `(1,1,-1)` certifies repair distance `1`, attained at `(0,1,2)`. -/
theorem triangle_repair_distance_one :
    (∀ x0 x1 x2 : Int, (1 : Int) * (x1 - x0) + 1 * (x2 - x1) + (-1) * (x2 - x0) = 0) ∧
    ((1 : Int) * 1 + 1 * 1 + (-1) * 1 = 1) ∧
    (∀ x0 x1 x2 : Int, repairL1 1 1 1 x0 x1 x2 ≥ 1) ∧
    repairL1 1 1 1 0 1 2 = 1 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro _ _ _
    omega
  · intro x0 x1 x2
    unfold repairL1
    generalize ha : (1 : Int) - (x1 - x0) = a
    generalize hb : (1 : Int) - (x2 - x1) = b
    generalize hc : (1 : Int) - (x2 - x0) = c
    have hcirc : a + b - c = 1 := by
      rw [← ha, ← hb, ← hc]
      omega
    have ha := absInt_nonneg a
    have hb := absInt_nonneg b
    have hc := absInt_nonneg c
    have hne : absInt a + absInt b + absInt c ≠ 0 := by
      intro hz
      have ea : a = 0 := (absInt_eq_zero a).mp (by omega)
      have eb : b = 0 := (absInt_eq_zero b).mp (by omega)
      have ec : c = 0 := (absInt_eq_zero c).mp (by omega)
      have : (1 : Int) = 0 := by
        have h0 := hcirc
        rw [ea, eb, ec] at h0
        omega
      exact absurd this (by decide)
    omega

/-- `LGGR-PVIII-C-09`: an open chain is closed, exact, and has repair cost `0`. -/
theorem open_chain_exactness (h1 h2 : Int) :
    ((0 : Int) = 0) ∧
    ((h1 - 0, (h1 + h2) - h1) = (h1, h2)) ∧
    (absInt (h1 - (h1 - 0)) + absInt (h2 - ((h1 + h2) - h1)) = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact Prod.ext (by omega) (by omega)
  · have hA : h1 - (h1 - 0) = 0 := by omega
    have hB : h2 - ((h1 + h2) - h1) = 0 := by omega
    rw [hA, hB]
    unfold absInt
    rfl

/-- `LGGR-PVIII-C-10`: nonzero chord circulation forces repair distance at least `1`. -/
theorem cycle_closure_obstruction (h1 h2 h3 : Int) (hc : h1 + h2 - h3 ≠ 0) :
    cycleD1 h1 h2 h3 ≠ 0 ∧
    (∀ x0 x1 x2 : Int, (1 : Int) * (x1 - x0) + 1 * (x2 - x1) + (-1) * (x2 - x0) = 0) ∧
    (∀ x0 x1 x2 : Int, repairL1 h1 h2 h3 x0 x1 x2 ≥ 1) := by
  refine ⟨hc, ?_, ?_⟩
  · intro _ _ _
    omega
  · intro x0 x1 x2
    unfold repairL1
    generalize haEq : h1 - (x1 - x0) = a
    generalize hbEq : h2 - (x2 - x1) = b
    generalize hcEq : h3 - (x2 - x0) = c
    have hcirc : a + b - c = h1 + h2 - h3 := by
      rw [← haEq, ← hbEq, ← hcEq]
      omega
    have ha := absInt_nonneg a
    have hb := absInt_nonneg b
    have hc0 := absInt_nonneg c
    have hne : absInt a + absInt b + absInt c ≠ 0 := by
      intro hz
      have ea : a = 0 := (absInt_eq_zero a).mp (by omega)
      have eb : b = 0 := (absInt_eq_zero b).mp (by omega)
      have ec : c = 0 := (absInt_eq_zero c).mp (by omega)
      have hzero : h1 + h2 - h3 = 0 := by
        have h0 := hcirc
        rw [ea, eb, ec] at h0
        omega
      exact hc hzero
    omega

/-- `LGGR-PVII-C-11`: a left-inverse chain retraction pulls repairs back to the source. -/
theorem retraction_pulls_back_repairs
    {α β γ δ : Type} (Ds : δ → α) (Dt : γ → β) (F1 : α → β) (G1 : β → α) (G0 : γ → δ)
    (h_left : ∀ h : α, G1 (F1 h) = h)
    (h_comm : ∀ y : γ, G1 (Dt y) = Ds (G0 y))
    (h : α) (hrep : ∃ y : γ, Dt y = F1 h) :
    ∃ x : δ, Ds x = h := by
  obtain ⟨y, hy⟩ := hrep
  refine ⟨G0 y, ?_⟩
  rw [← h_comm y, hy, h_left h]

/-- Non-injective images have no left inverse. Used by the chord-drop reading of the same row. -/
theorem collision_blocks_left_inverse {α β : Type} (F : α → β) (ha hb : α)
    (hne : ha ≠ hb) (hcol : F ha = F hb) :
    ¬ ∃ G : β → α, ∀ h, G (F h) = h := by
  intro ⟨G, hG⟩
  apply hne
  rw [← hG ha, ← hG hb, hcol]

theorem absInt_of_nonneg {a : Int} (h : 0 ≤ a) : absInt a = a := by
  unfold absInt
  split
  · rfl
  · omega

theorem absInt_of_nonpos {a : Int} (h : a ≤ 0) : absInt a = -a := by
  unfold absInt
  split
  · omega
  · rfl

/-- `LGGR-PVII-C-12` at the source integer strength, including midpoint attainment. -/
theorem observer_fiber_two_point_minimax (a b z m : Int) (hab : a ≤ b) (hmid : a + b = 2 * m) :
    absInt (a - z) + absInt (b - z) ≥ b - a ∧
    (2 * absInt (a - z) ≥ b - a ∨ 2 * absInt (b - z) ≥ b - a) ∧
    2 * absInt (a - m) = b - a ∧
    2 * absInt (b - m) = b - a := by
  have hgap : b - a = 2 * (b - m) := by omega
  have hsym : m - a = b - m := by omega
  have ha_m : a - m ≤ 0 := by omega
  have hb_m : 0 ≤ b - m := by omega
  have habs_a : absInt (a - m) = m - a := by
    rw [absInt_of_nonpos ha_m]
    omega
  have habs_b : absInt (b - m) = b - m := absInt_of_nonneg hb_m
  have hmid_a : 2 * absInt (a - m) = b - a := by
    rw [habs_a, hsym, ← hgap]
  have hmid_b : 2 * absInt (b - m) = b - a := by
    rw [habs_b, ← hgap]
  have hsum : absInt (a - z) + absInt (b - z) ≥ b - a := by
    by_cases hza : z ≤ a
    · have ha : absInt (a - z) = a - z := absInt_of_nonneg (by omega)
      have hb0 : absInt (b - z) = b - z := absInt_of_nonneg (by omega)
      rw [ha, hb0]
      omega
    · by_cases hzb : z ≤ b
      · have hle : a - z ≤ 0 := by
          have hlt : a < z := (Int.not_le).mp hza
          omega
        have ha : absInt (a - z) = z - a := by
          rw [absInt_of_nonpos hle]
          omega
        have hb0 : absInt (b - z) = b - z := absInt_of_nonneg (by omega)
        rw [ha, hb0]
        omega
      · have hle : a - z ≤ 0 := by
          have hlt : a < z := (Int.not_le).mp hza
          omega
        have ha : absInt (a - z) = z - a := by
          rw [absInt_of_nonpos hle]
          omega
        have hleb : b - z ≤ 0 := by
          have hlt : b < z := (Int.not_le).mp hzb
          omega
        have hb0 : absInt (b - z) = z - b := by
          rw [absInt_of_nonpos hleb]
          omega
        rw [ha, hb0]
        omega
  refine ⟨hsum, ?_, hmid_a, hmid_b⟩
  by_cases h1 : 2 * absInt (a - z) ≥ b - a
  · exact Or.inl h1
  · by_cases h2 : 2 * absInt (b - z) ≥ b - a
    · exact Or.inr h2
    · have hle : absInt (a - z) + absInt (b - z) ≤ b - a - 1 := by omega
      have hnot : ¬ absInt (a - z) + absInt (b - z) ≥ b - a := by omega
      exact absurd hsum hnot

/-- `LGGR-PVII-C-13`: scaled packing identity and the constructive contextual-fraction bound. -/
theorem contextual_fraction_packing_mass_identity
    (S m N U R Gamma : Int) (hU : U = S + N) (hR : R = m * N) (hpack : Gamma ≥ U - R) :
    U - R = S - (m * N - N) ∧ S - Gamma ≤ m * N - N := by
  constructor <;> omega

end WitnessedDifference.LggrRecovery.Batch01.Cochains
