import WitnessedDifference.AreaSpectrumLadder

/-!
Calibrated area comparison for OWE-10702, on one piercing. The label is twice
the spin. Each reported natural number is **nine times the squared reading**.
Both rival functions land in this exact grid. Strict monotonicity compares hits
of the same orientation. A miss retains the spin label but always reads zero.
-/

namespace WitnessedDifference.SpinAreaReadings

open AreaSpectrumLadder (area2)

inductive Piercing where
  | miss
  | hit (orientation : Bool)
  deriving DecidableEq

def reverse : Piercing → Piercing
  | .miss => .miss
  | .hit b => .hit (!b)

abbrev Reading := Piercing → Nat → Nat

structure ReadingTerms (read : Reading) : Prop where
  miss : ∀ n, read .miss n = 0
  zero : ∀ b, read (.hit b) 0 = 0
  positive : ∀ b n, 0 < n → 0 < read (.hit b) n
  increasing : ∀ b i j, i < j → read (.hit b) i < read (.hit b) j
  orientation : ∀ p n, read (reverse p) n = read p n
  halfSpin : ∀ b, read (.hit b) 1 = 9

private def onHit (f : Nat → Nat) : Reading
  | .miss, _ => 0
  | .hit _, n => f (area2 n)

/-- When C=j(j+1), this stores 9 times C/(3/4). -/
def rootSquared : Reading := onHit (3 * ·)

/-- This stores 9 times (C/(3/4))². -/
def linearSquared : Reading := onHit fun k => k*k

private theorem onHit_terms (f : Nat → Nat) (atZero : f 0 = 0) (atThree : f 3 = 9)
    (inc : ∀ i j, i < j → f i < f j) : ReadingTerms (onHit f) where
  miss _ := rfl
  zero _ := atZero
  positive _ n pos := by
    have h := inc 0 (area2 n) (AreaSpectrumLadder.area2_strict_mono 0 n pos)
    change 0 < f (area2 n)
    simpa only [atZero] using h
  increasing _ i j h := inc _ _ (AreaSpectrumLadder.area2_strict_mono i j h)
  orientation p n := by cases p <;> rfl
  halfSpin _ := atThree

theorem root_terms : ReadingTerms rootSquared :=
  onHit_terms _ rfl rfl fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)

theorem linear_terms : ReadingTerms linearSquared :=
  onHit_terms _ rfl rfl fun i j h =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right i (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_left h (by omega))

/-- At spin one the squared readings are 24/9 and 64/9. -/
theorem calibrated_pair : ReadingTerms rootSquared ∧ ReadingTerms linearSquared ∧
    rootSquared (.hit true) 2 = 24 ∧ linearSquared (.hit true) 2 = 64 :=
  ⟨root_terms, linear_terms, rfl, rfl⟩

/-- Additional proposed measurement terms. A squared reading factors through
a common flux response to four times the Casimir. The independent flux channel
must support additive composition over all natural signal levels, including
levels that do not occur as spin Casimirs. -/
def AdditiveFlux (read : Reading) : Prop :=
  ∃ f : Nat → Nat, (∀ x y, f (x+y) = f x + f y) ∧
    ∀ b n, read (.hit b) n = f (area2 n)

private theorem additive_units (f : Nat → Nat) (add : ∀ x y, f (x+y) = f x + f y) :
    ∀ k, f k = k * f 1 := by
  intro k
  induction k with
  | zero =>
    have h := add 0 0
    simp only [Nat.zero_add, Nat.zero_mul] at *
    omega
  | succ k ih =>
    rw [add k 1, ih, Nat.succ_mul]

/-- The choice of units follows from additivity and the spin-half calibration. -/
theorem additive_flux_selects (read : Reading) (terms : ReadingTerms read)
    (flux : AdditiveFlux read) : ∀ p n, read p n = rootSquared p n := by
  obtain ⟨f, add, hit⟩ := flux
  have units := additive_units f add
  have calibration := terms.halfSpin true
  rw [hit] at calibration
  change f 3 = 9 at calibration
  rw [units 3] at calibration
  have unit : f 1 = 3 := by omega
  intro p n
  cases p with
  | miss => exact terms.miss n
  | hit b =>
    rw [hit, units, unit]
    exact Nat.mul_comm _ _

/-- The proposed terms can be realized on the stated grid. -/
theorem root_has_additive_flux : AdditiveFlux rootSquared :=
  ⟨(3 * ·), Nat.mul_add 3, fun _ _ => rfl⟩

/-- Basic crossing, order and calibration terms cannot supply the flux law. -/
theorem linear_lacks_additive_flux : ¬ AdditiveFlux linearSquared := by
  intro h
  have collision := additive_flux_selects _ linear_terms h (.hit true) 2
  change 64 = 24 at collision
  contradiction

/-- Response in ninths of a squared reading. Natural subtraction is the
positive part, so changing the signal begins strictly above the cutoff. -/
def delayedSquared (N : Nat) : Reading :=
  onHit fun k => 3*k + (k-area2 N)*(k-area2 N)

theorem delayed_terms (N : Nat) (hN : 1 ≤ N) : ReadingTerms (delayedSquared N) := by
  have cover : 3 ≤ area2 N := by
    by_cases h : N = 1
    · subst N; decide
    · have hinc := AreaSpectrumLadder.area2_strict_mono 1 N (by omega)
      change 3 < area2 N at hinc
      omega
  apply onHit_terms
  · simp
  · simp [Nat.sub_eq_zero_of_le cover]
  · intro i j hij
    have mono := Nat.sub_le_sub_right (Nat.le_of_lt hij) (area2 N)
    have square := Nat.mul_le_mul mono mono
    omega

theorem finite_calibration_boundary (N : Nat) (hN : 1 ≤ N) :
    ReadingTerms (delayedSquared N) ∧
    (∀ p n, n ≤ N → delayedSquared N p n = rootSquared p n) ∧
    (∀ b, rootSquared (.hit b) (N+1) < delayedSquared N (.hit b) (N+1)) := by
  refine ⟨delayed_terms N hN, ?_, ?_⟩
  · intro p n hn
    have le : area2 n ≤ area2 N := by
      by_cases h : n = N
      · rw [h]
        exact Nat.le_refl _
      · exact Nat.le_of_lt (AreaSpectrumLadder.area2_strict_mono n N (by omega))
    cases p <;> simp [delayedSquared, rootSquared, onHit, Nat.sub_eq_zero_of_le le]
  · intro b
    have inc := AreaSpectrumLadder.area2_strict_mono N (N+1) (by omega)
    have d : 0 < area2 (N+1) - area2 N := by omega
    have sq := Nat.mul_pos d d
    change 3 * area2 (N+1) < 3 * area2 (N+1) + _
    omega

/-- A concrete positive cutoff even for an empty, unsorted, or repeated panel. -/
private def panelBound : List Nat → Nat
  | [] => 1
  | n::ns => max n (panelBound ns)

private theorem panel_bound (panel : List Nat) :
    1 ≤ panelBound panel ∧ ∀ n ∈ panel, n ≤ panelBound panel := by
  induction panel with
  | nil => exact ⟨Nat.le_refl 1, by simp⟩
  | cons m ms ih =>
    change 1 ≤ max m (panelBound ms) ∧ _
    refine ⟨Nat.le_trans ih.1 (Nat.le_max_right ..), ?_⟩
    intro n h
    rcases List.mem_cons.mp h with h | h
    · subst n
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih.2 n h) (Nat.le_max_right ..)

/-- Any finite list of labelled crossing calibrations leaves a common rival;
the missed label is returned above every doubled spin on that panel. -/
theorem finite_panel_cannot_select (panel : List Nat) :
    ∃ (other : Reading) (fresh : Nat), ReadingTerms other ∧
      (∀ n ∈ panel, n < fresh ∧ ∀ p, other p n = rootSquared p n) ∧
      (∀ b, rootSquared (.hit b) fresh < other (.hit b) fresh) := by
  obtain ⟨pos, bound⟩ := panel_bound panel
  obtain ⟨terms, agrees, exceeds⟩ := finite_calibration_boundary (panelBound panel) pos
  exact ⟨_, _, terms, fun n h => ⟨Nat.lt_succ_of_le (bound n h), fun p => agrees p n (bound n h)⟩,
    exceeds⟩

#print axioms finite_calibration_boundary
#print axioms finite_panel_cannot_select

#print axioms calibrated_pair
#print axioms additive_flux_selects
#print axioms root_has_additive_flux
#print axioms linear_lacks_additive_flux

end WitnessedDifference.SpinAreaReadings
