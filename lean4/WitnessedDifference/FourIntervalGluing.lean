import WitnessedDifference.RepairMassBridge

namespace WitnessedDifference.FourIntervalGluing

open WitnessedDifference.RepairMassBridge

def maxInt (x y : Int) : Int := if x ≤ y then y else x

def median (x y z : Int) : Int :=
  if x ≤ y then (if y ≤ z then y else if x ≤ z then z else x)
  else (if x ≤ z then x else if y ≤ z then z else y)

theorem median_mem (i : MinimumInterval) (x y z : Int)
    (hx : i.Contains x) (hy : i.Contains y) : i.Contains (median x y z) := by
  cases i with
  | all => trivial
  | closed lo hi =>
    change lo ≤ x ∧ x ≤ hi at hx
    change lo ≤ y ∧ y ≤ hi at hy
    change lo ≤ median x y z ∧ median x y z ≤ hi
    refine ⟨?_, ?_⟩ <;> unfold median <;>
      split <;> split <;> (try split) <;> omega

theorem median_swap (x y z : Int) : median x y z = median x z y := by
  unfold median
  repeat split <;> omega

theorem median_rotate (x y z : Int) : median x y z = median y z x := by
  unfold median
  repeat split <;> omega

theorem triple_helly (a b c : MinimumInterval)
    (ab : ∃ z, a.Contains z ∧ b.Contains z)
    (ac : ∃ z, a.Contains z ∧ c.Contains z)
    (bc : ∃ z, b.Contains z ∧ c.Contains z) :
    ∃ z, a.Contains z ∧ b.Contains z ∧ c.Contains z := by
  obtain ⟨x, hax, hbx⟩ := ab
  obtain ⟨y, hay, hcy⟩ := ac
  obtain ⟨z, hbz, hcz⟩ := bc
  refine ⟨median x y z, median_mem a x y z hax hay, ?_, ?_⟩
  · rw [median_swap]
    exact median_mem b x z y hbx hbz
  · rw [median_rotate]
    exact median_mem c y z x hcy hcz

/-- Three supplied split charts can share one overlap value when all three
    pairs have simultaneous individual minima. Their internal vertices remain
    separate in the declared chart model. -/
theorem pairwise_joint_attainment_gives_three (a b c : SplitCycle)
    (ab : JointAttainment a b) (ac : JointAttainment a c)
    (bc : JointAttainment b c) :
    ∃ z pa qa pb qb pc qc,
      a.boundary z pa qa ∧ b.boundary z pb qb ∧ c.boundary z pc qc ∧
      a.cost pa qa = a.minimum ∧ b.cost pb qb = b.minimum ∧ c.cost pc qc = c.minimum := by
  have toOverlap (x y : SplitCycle) (joint : JointAttainment x y) :
      ∃ z, x.interval.Contains z ∧ y.interval.Contains z :=
    (interval_witness_exact _ _).mp ((joint_attainment_iff_intersection _ _).mp joint)
  obtain ⟨z, az, bz, cz⟩ := triple_helly a.interval b.interval c.interval
    (toOverlap a b ab) (toOverlap a c ac) (toOverlap b c bc)
  obtain ⟨pa, qa, hpa, hca⟩ := (split_boundary_minimum a z).2
  obtain ⟨pb, qb, hpb, hcb⟩ := (split_boundary_minimum b z).2
  obtain ⟨pc, qc, hpc, hcc⟩ := (split_boundary_minimum c z).2
  exact ⟨z, pa, qa, pb, qb, pc, qc, hpa, hpb, hpc,
    hca.trans ((split_minimum_interval a z).mpr az),
    hcb.trans ((split_minimum_interval b z).mpr bz),
    hcc.trans ((split_minimum_interval c z).mpr cz)⟩

/-- The twelve directed cross-inequalities describe all six pairwise overlaps. -/
theorem four_closed_helly
    (a b c d A B C D : Int)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D)
    (hab : a ≤ B ∧ b ≤ A) (hac : a ≤ C ∧ c ≤ A) (had : a ≤ D ∧ d ≤ A)
    (hbc : b ≤ C ∧ c ≤ B) (hbd : b ≤ D ∧ d ≤ B) (hcd : c ≤ D ∧ d ≤ C) :
    ∃ x : Int, a ≤ x ∧ x ≤ A ∧ b ≤ x ∧ x ≤ B ∧
      c ≤ x ∧ x ≤ C ∧ d ≤ x ∧ x ≤ D := by
  refine ⟨maxInt (maxInt a b) (maxInt c d), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold maxInt <;> split <;> split <;> split <;> omega

def omittedLower (i k : Fin 4) : Int := if k = i then 1 else 0
def omittedUpper (j k : Fin 4) : Int := if k = j then 0 else 1

/-- Within the displayed grammar, every cross-inequality has a counterexample
    when it alone is omitted. -/
theorem each_cross_inequality_is_needed :
    ∀ i j : Fin 4, i ≠ j →
      (∀ k, omittedLower i k ≤ omittedUpper j k) ∧
      (∀ k l, k ≠ l → (k ≠ i ∨ l ≠ j) → omittedLower i k ≤ omittedUpper j l) ∧
      ¬ ∃ x : Int, ∀ k, omittedLower i k ≤ x ∧ x ≤ omittedUpper j k := by
  intro i j different
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases h : k = i <;> by_cases g : k = j <;> simp_all [omittedLower, omittedUpper]
  · intro k l diff kept
    by_cases h : k = i <;> by_cases g : l = j <;> simp_all [omittedLower, omittedUpper]
  · intro ⟨x, h⟩
    have hi := h i
    have hj := h j
    have aa : omittedLower i i = 1 := by simp [omittedLower]
    have bb : omittedUpper j j = 0 := by simp [omittedUpper]
    rw [aa] at hi
    rw [bb] at hj
    omega

/-- Pairwise satisfiable links on three supplied binary values can conflict
    when required together. -/
theorem three_binary_links_can_conflict :
    (∃ a b c : Bool, a = b ∧ b = c) ∧
    (∃ a b c : Bool, a = b ∧ a ≠ c) ∧
    (∃ a b c : Bool, b = c ∧ a ≠ c) ∧
    ¬ ∃ a b c : Bool, a = b ∧ b = c ∧ a ≠ c := by
  refine ⟨⟨false, false, false, rfl, rfl⟩,
    ⟨false, false, true, rfl, by decide⟩,
    ⟨true, false, false, rfl, by decide⟩, ?_⟩
  rintro ⟨a, b, c, ab, bc, ac⟩
  exact ac (ab.trans bc)

end WitnessedDifference.FourIntervalGluing
