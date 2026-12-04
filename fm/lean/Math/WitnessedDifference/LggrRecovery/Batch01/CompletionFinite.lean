/-!
`LGGR-PIV-M2`, `LGGR-PIV-M3`, `LGGR-PIV-M4`, and `LGGR-PIV-M5` on finite data.

The thread theorem pulls one last-stage element back along a finite list of maps.
The stage formula is the integer identity `3 x_n + 1 = (-2)^n`. No 2-adic limit
is constructed. The cofiltered citation in the M2 row is outside these theorems.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.CompletionFinite

structure Thread (α : Type) where
  states : List α
  nonempty : states ≠ []

/-- The pulled-back thread as a bare list. The cons case matches the recursive
list, so later proofs never rewrite under `List.head`. -/
def buildList {α : Type} : List (α → α) → α → List α
  | [], x => [x]
  | f :: fs, x =>
    match buildList fs x with
    | [] => []
    | y :: ys => f y :: y :: ys

def Compat {α : Type} : List (α → α) → List α → Prop
  | [], [_] => True
  | f :: fs, a :: b :: rest => a = f b ∧ Compat fs (b :: rest)
  | _, _ => False

theorem buildList_ne_nil {α : Type} (maps : List (α → α)) (x : α) :
    buildList maps x ≠ [] := by
  induction maps with
  | nil => simp [buildList]
  | cons f fs ih =>
    cases h : buildList fs x with
    | nil => exact absurd h ih
    | cons y ys => simp [buildList, h]

def build {α : Type} (maps : List (α → α)) (x : α) : Thread α :=
  ⟨buildList maps x, buildList_ne_nil maps x⟩

theorem build_getLast {α : Type} (maps : List (α → α)) (x : α) :
    (build maps x).states.getLast? = some x := by
  induction maps with
  | nil => simp [build, buildList]
  | cons f fs ih =>
    cases h : buildList fs x with
    | nil => exact absurd h (buildList_ne_nil fs x)
    | cons y ys =>
      simp [build, buildList, h, List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem build_length {α : Type} (maps : List (α → α)) (x : α) :
    (build maps x).states.length = maps.length + 1 := by
  induction maps with
  | nil => simp [build, buildList]
  | cons f fs ih =>
    cases h : buildList fs x with
    | nil => exact absurd h (buildList_ne_nil fs x)
    | cons y ys =>
      have hlen : ys.length = fs.length := by
        have hprev : (y :: ys).length = fs.length + 1 := by
          simpa [build, h] using ih
        simp [List.length_cons] at hprev
        omega
      simp [build, buildList, h, hlen]

theorem build_compat {α : Type} (maps : List (α → α)) (x : α) :
    Compat maps (build maps x).states := by
  induction maps with
  | nil => simp [build, buildList, Compat]
  | cons f fs ih =>
    cases h : buildList fs x with
    | nil => exact absurd h (buildList_ne_nil fs x)
    | cons y ys =>
      have ih' : Compat fs (y :: ys) := by
        simpa [build, h] using ih
      have hs : (build (f :: fs) x).states = f y :: y :: ys := by
        simp [build, buildList, h]
      rw [hs]
      show f y = f y ∧ Compat fs (y :: ys)
      exact ⟨rfl, ih'⟩

/-- `LGGR-PIV-M2`. One last-stage element pulls back along a finite list of maps. -/
theorem finite_chain_thread {α : Type} (maps : List (α → α)) (last : α) :
    ∃ th : List α, Compat maps th ∧ th.getLast? = some last ∧
      th.length = maps.length + 1 := by
  refine ⟨(build maps last).states, build_compat maps last,
    build_getLast maps last, build_length maps last⟩

def xAt : Nat → Int
  | 0 => 0
  | n + 1 => xAt n - (-2 : Int) ^ n

theorem sub_three_mul (a : Int) : a - 3 * a = a * (-2) := by
  have h1 : a - 3 * a = a * 1 - 3 * a := by rw [Int.mul_one]
  have h2 : a * 1 - 3 * a = a * 1 - a * 3 := by rw [Int.mul_comm (3 : Int) a]
  have h3 : a * 1 - a * 3 = a * (1 - 3) := by rw [← Int.mul_sub]
  have h4 : (1 : Int) - 3 = -2 := by decide
  rw [h1, h2, h3, h4]

theorem xAt_step (n : Nat) : xAt (n + 1) - xAt n = - ((-2 : Int) ^ n) := by
  simp [xAt]
  omega

theorem two_pow_dvd_neg_two_pow (n : Nat) : (2 : Int) ^ n ∣ (-2 : Int) ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨-k, ?_⟩
    rw [Int.pow_succ, Int.pow_succ, hk, Int.mul_assoc, Int.mul_assoc]
    have hcoef : (2 : Int) * (-k) = k * (-2) := by
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm]
    rw [hcoef]

theorem finite_stage_closed_form : ∀ n : Nat, 3 * xAt (n + 1) + 1 = (-2 : Int) ^ (n + 1)
  | 0 => by simp [xAt]
  | n + 1 => by
    have ih := finite_stage_closed_form n
    have hstep : xAt (n + 2) = xAt (n + 1) - (-2 : Int) ^ (n + 1) := by simp [xAt]
    rw [hstep, Int.mul_sub]
    have hre : 3 * xAt (n + 1) - 3 * ((-2 : Int) ^ (n + 1)) + 1
        = (3 * xAt (n + 1) + 1) - 3 * ((-2 : Int) ^ (n + 1)) := by omega
    rw [hre, ih]
    rw [sub_three_mul ((-2 : Int) ^ (n + 1)), ← Int.pow_succ]

/-- `LGGR-PIV-M3` and `LGGR-PIV-M4`. -/
theorem finite_stage_solution (n : Nat) :
    3 * xAt (n + 1) + 1 = (-2 : Int) ^ (n + 1) ∧
      (2 : Int) ^ n ∣ xAt (n + 1) - xAt n := by
  refine ⟨finite_stage_closed_form n, ?_⟩
  rw [xAt_step]
  obtain ⟨k, hk⟩ := two_pow_dvd_neg_two_pow n
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg, hk]

theorem nat_lt_two_pow (k : Nat) : k < 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : k + 1 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt ih
    have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) := by
      rw [Nat.pow_succ 2 (k + 1), Nat.mul_comm (2 ^ (k + 1)) 2, Nat.two_mul]
      exact Nat.lt_add_of_pos_left (Nat.two_pow_pos (k + 1))
    exact Nat.lt_of_le_of_lt hk hlt

theorem dvd_natAbs_lt_zero (a d : Int) (_hd : 0 < d) (h : d ∣ a) (hlt : a.natAbs < d.natAbs) :
    a = 0 := by
  obtain ⟨k, hk⟩ := h
  have hmul : d.natAbs * k.natAbs = a.natAbs := by
    simpa [hk] using (Int.natAbs_mul d k).symm
  cases hkabs : k.natAbs with
  | zero =>
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp hkabs
    simp [hk, hk0]
  | succ n =>
    have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hge : d.natAbs ≤ d.natAbs * (n + 1) := by
      have := Nat.mul_le_mul_left d.natAbs h1
      simpa using this
    rw [hkabs] at hmul
    have hlow : d.natAbs ≤ a.natAbs := by
      rw [← hmul]
      exact hge
    omega

/-- `LGGR-PIV-M5`: no integer is `0` modulo every power of two in the equation `3x+1`. -/
theorem no_integral_global_lift :
    ¬ ∃ x : Int, ∀ n : Nat, 1 ≤ n → (2 : Int) ^ n ∣ 3 * x + 1 := by
  intro ⟨x, hx⟩
  have hne : 3 * x + 1 ≠ 0 := by
    intro hz
    omega
  let n := (3 * x + 1).natAbs + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hdiv := hx n hn
  have hnat : (3 * x + 1).natAbs < 2 ^ n := nat_lt_two_pow _
  have hlt : (3 * x + 1).natAbs < ((2 : Int) ^ n).natAbs := by
    simp [Int.natAbs_pow]
    exact hnat
  have hd : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
  exact hne (dvd_natAbs_lt_zero _ _ hd hdiv hlt)

end WitnessedDifference.LggrRecovery.Batch01.CompletionFinite
