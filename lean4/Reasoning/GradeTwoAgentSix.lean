import Reasoning.GradeOne.FiniteGraphs

namespace Reasoning.GradeTwoAgentSix

/-- The remaining questions supply two comparable answer rows on the same carrier. -/
def sameAnswers {X A : Type} (questions : List (X → A)) (x y : X) : Prop :=
  ∀ q ∈ questions, q x = q y

def refine {X R A : Type} (report : X → R) (questions : List (X → A))
    (x y : X) : Prop :=
  match questions with
  | [] => report x = report y
  | q :: rest => q x = q y ∧ refine report rest x y

theorem refine_is_kernel_meet {X R A : Type} (report : X → R)
    (questions : List (X → A)) (x y : X) :
    refine report questions x y ↔ report x = report y ∧ sameAnswers questions x y := by
  induction questions with
  | nil => simp [refine, sameAnswers]
  | cons q rest ih =>
    simp only [refine, ih, sameAnswers, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h, hr, ht⟩
      exact ⟨hr, h, ht⟩
    · rintro ⟨hr, h, ht⟩
      exact ⟨h, hr, ht⟩

theorem refine_is_coarsest {X R A : Type} (report : X → R) (questions : List (X → A))
    (candidate : X → X → Prop)
    (retains : ∀ x y, candidate x y → report x = report y)
    (answers : ∀ x y, candidate x y → sameAnswers questions x y) :
    ∀ x y, candidate x y → refine report questions x y := by
  intro x y h
  exact (refine_is_kernel_meet report questions x y).mpr ⟨retains x y h, answers x y h⟩

private def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- First-row expansion of xI − H in the computational basis, with one open bond.
    Its rows are (a,h,h,0), (h,b,0,h), (h,0,b,h), (0,h,h,a). -/
def isingCharPoly (x coupling field : Int) : Int :=
  let a := x + coupling
  let b := x - coupling
  let h := field
  a * det3 b 0 h 0 b h h h a - h * det3 h 0 h h b h 0 h a
    + h * det3 h b h h 0 h 0 h a

theorem ising_char_poly_factorization (x coupling field : Int) :
    isingCharPoly x coupling field =
      (x ^ 2 - coupling ^ 2) * (x ^ 2 - coupling ^ 2 - 4 * field ^ 2) := by
  have fourSq : 4 * field ^ 2 =
      field * field + field * field + field * field + field * field := by
    rw [Int.pow_succ, Int.pow_succ]
    simp only [Int.pow_zero, Int.one_mul]
    omega
  rw [fourSq]
  simp only [isingCharPoly, det3, Int.pow_succ, Int.pow_zero, Int.one_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.zero_mul, Int.mul_zero,
    Int.sub_zero, Int.zero_sub, Int.mul_neg, Int.add_zero]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

/-- Each remaining depth r has clips 0 through r, plus two distinct boundary outputs
    in the total Moore machine. -/
def counterLiveCount : Nat → Nat
  | 0 => 1
  | d + 1 => counterLiveCount d + (d + 2)

def counterStates (d : Nat) : List (Nat × Nat) :=
  (List.range (d + 1)).flatMap fun r => (List.range (r + 1)).map fun c => (r, c)

theorem counter_live_count (d : Nat) : (counterStates d).length = counterLiveCount d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [counterStates, List.range_succ, counterLiveCount] at ih ⊢
    omega

private theorem counter_twice (d : Nat) :
    2 * counterLiveCount d = (d + 1) * (d + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [counterLiveCount, Nat.mul_add]
    rw [ih]
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem counter_moore_state_count (d : Nat) :
    (counterStates d).length + 2 = (d + 1) * (d + 2) / 2 + 2 := by
  rw [counter_live_count]
  have h := counter_twice d
  omega

/-- Exact image of the consistent backgrounds under one supplied intervention. -/
def counterfactualAnswers {U V : Type} (background : List U)
    (consistent : U → Bool) (rerun : U → V) : List V :=
  (background.filter consistent).map rerun

theorem counterfactual_membership {U V : Type} (background : List U)
    (consistent : U → Bool) (rerun : U → V) (value : V) :
    value ∈ counterfactualAnswers background consistent rerun ↔
      ∃ u ∈ background, consistent u = true ∧ rerun u = value := by
  simp only [counterfactualAnswers, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, hc⟩, hv⟩
    exact ⟨u, hu, hc, hv⟩
  · rintro ⟨u, hu, hc, hv⟩
    exact ⟨u, ⟨hu, hc⟩, hv⟩

def preconditionValues (lo hi preLo preHi : Nat) : List Nat :=
  (List.range (hi + 1)).filter fun x => decide (lo ≤ x ∧ preLo ≤ x ∧ x ≤ preHi)

theorem precondition_exact (lo hi preLo preHi x : Nat) :
    x ∈ preconditionValues lo hi preLo preHi ↔ lo ≤ x ∧ x ≤ hi ∧ preLo ≤ x ∧ x ≤ preHi := by
  simp only [preconditionValues, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hl, hpl, hph⟩
    exact ⟨hl, Nat.le_of_lt_succ h, hpl, hph⟩
  · rintro ⟨hl, hh, hpl, hph⟩
    exact ⟨Nat.lt_succ_of_le hh, hl, hpl, hph⟩

theorem shown_from_complete_cases (lo hi preLo preHi c postLo postHi : Nat)
    (cases : List Nat) (complete : ∀ x, x ∈ cases ↔ x ∈ preconditionValues lo hi preLo preHi)
    (hold : ∀ x ∈ cases, postLo ≤ x + c ∧ x + c ≤ postHi) :
    ∀ x, lo ≤ x → x ≤ hi → preLo ≤ x → x ≤ preHi → postLo ≤ x + c ∧ x + c ≤ postHi := by
  intro x hl hh hp hq
  exact hold x ((complete x).mpr ((precondition_exact lo hi preLo preHi x).mpr ⟨hl, hh, hp, hq⟩))

theorem refuted_from_one_case (lo hi preLo preHi c postLo postHi x : Nat)
    (inPre : x ∈ preconditionValues lo hi preLo preHi)
    (fails : ¬ (postLo ≤ x + c ∧ x + c ≤ postHi)) :
    ¬ (∀ x, lo ≤ x → x ≤ hi → preLo ≤ x → x ≤ preHi → postLo ≤ x + c ∧ x + c ≤ postHi) := by
  intro shown
  obtain ⟨hl, hh, hp, hq⟩ := (precondition_exact lo hi preLo preHi x).mp inPre
  exact fails (shown x hl hh hp hq)

theorem missing_case_refuses_shown (lo hi preLo preHi x : Nat) (cases : List Nat)
    (inPre : x ∈ preconditionValues lo hi preLo preHi) (missing : x ∉ cases) :
    ¬ (∀ y, y ∈ cases ↔ y ∈ preconditionValues lo hi preLo preHi) :=
  fun complete => missing ((complete x).mpr inPre)

theorem separation_blocks_identification {X Profile : Type}
    (profile : X → Profile) (i j : X) (separation : profile i ≠ profile j) :
    ¬ (profile i = profile j) := separation

/-- Each link carries a test index or one of the four closed obligation kinds. -/
structure ReleaseRow (testCount : Nat) where
  tests : List (Fin testCount)
  held : List (Fin 4)
  frontier : Bool

def releaseRowValid {testCount : Nat} (row : ReleaseRow testCount) : Bool :=
  (!row.tests.isEmpty || !row.held.isEmpty) &&
    (row.frontier == row.tests.isEmpty)

def releaseValid {testCount : Nat} (rows : List (ReleaseRow testCount))
    (selfCertified grantsAuthority : Bool) : Bool :=
  (!selfCertified && !grantsAuthority) && rows.all releaseRowValid

theorem release_valid_iff {testCount : Nat} (rows : List (ReleaseRow testCount))
    (selfCertified grantsAuthority : Bool) :
    releaseValid rows selfCertified grantsAuthority = true ↔
      selfCertified = false ∧ grantsAuthority = false ∧
        ∀ row ∈ rows, (row.tests ≠ [] ∨ row.held ≠ []) ∧
          row.frontier = row.tests.isEmpty := by
  simp [releaseValid, releaseRowValid, Bool.and_eq_true, List.all_eq_true,
    and_assoc]

open GradeOne.FiniteGraphs in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem diamond_chord_defect_census :
    let costs := forestCosts 4 [⟨0,1,0,1⟩, ⟨1,2,0,1⟩, ⟨0,2,-1,1⟩, ⟨1,3,0,1⟩, ⟨2,3,1,1⟩]
    costs.length = 8 ∧ costs.all (fun c => 0 < c) = true := by decide +kernel

open GradeOne.FiniteGraphs in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem prism_chord_defect_census :
    let costs := forestCosts 6 [⟨0,1,0,1⟩, ⟨1,2,0,1⟩, ⟨0,2,0,1⟩, ⟨3,4,0,1⟩, ⟨4,5,0,1⟩,
      ⟨3,5,0,1⟩, ⟨0,3,1,1⟩, ⟨1,4,-1,1⟩, ⟨2,5,0,1⟩]
    costs.length = 75 ∧ costs.all (fun c => 0 < c) = true := by decide +kernel

end Reasoning.GradeTwoAgentSix
