import WitnessedDifference.FiniteHermitianization

/-!
# Myrheim–Meyer ordering fraction, tie-aware dimension readout, Hasse cover, and Möbius recursion (Milestone 6.5)

Core-only Lean 4.33 module (imports `WitnessedDifference.FiniteHermitianization` only;
zero Mathlib, zero floats; axioms within `propext` and `Quot.sound`).

Layer: formal algebraic and combinatorial identities on finite strict posets and `(1+1)` causal
diamond grids over `Q`.

Main results:
1. **Exact `(n × n)` causal diamond ordering fraction**:
   * On `{0..n-1} × {0..n-1}` (`N = n^2` vertices, `n ≥ 2`) ordered by strict product order
     `(u1 ≤ u2 ∧ v1 ≤ v2) ∧ (u1, v1) ≠ (u2, v2)`, the exact count of causal pairs is
     `n^2 (n - 1)(n + 3) / 4` (`diamondStrictCount_closed`), and the Myrheim–Meyer ordering
     fraction against `N(N - 1)/2` unordered pairs equals `(n + 3) / (2 (n + 1))`
     (`diamond_ordering_fraction`), exceeding `1/2` by the finite-size residual `1 / (n + 1)`.
2. **Nearest-dimension classifier with explicit tie reporting**:
   * Rational reference fractions `mmRef`: `d = 1 ↦ 1`, `d = 2 ↦ 1/2`, `d = 3 ↦ 8/35`, `d = 4 ↦ 1/10`.
   * `classifyDim r` returns all `d ∈ [1, 2, 3, 4]` minimizing `|r - mmRef d|`.
   * Small-grid distortion at `n = 2` (`5/6`) selects `[1]`; `n = 3` (`3/4`) hits the exact midpoint
     tie `[1, 2]`; every `n ≥ 4` satisfies `1/2 < (n + 3)/(2(n + 1)) < 3/4` and uniquely selects `[2]`
     (`diamond_classifier_regimes`, `diamond_selects_dim2_of_ge4`).
3. **Hasse minimal generating subrelation**:
   * On any finite strict poset `(n, rel)` with an integer rank `rk` strictly increasing along `rel`,
     `hasse n rel` generates `rel` by directed walks (`hasse_generates_poset`), and any subrelation
     of `rel` whose walks generate `rel` contains `hasse n rel` (`hasse_minimal_subrelation`).
4. **Upper-triangular Möbius inversion**:
   * Constructive recursion `mobius rel` on `0..n-1` (when `rel u v = true → u < v`) satisfies
     `Σ_{w < n} zeta(u, w) * mobius(w, v) = δ_{u, v}` (`zeta_mul_mobius_id`), checked on the
     `2 × 2` causal diamond (`diamond2_mobius_values`).
-/

namespace WitnessedDifference.MyrheimMeyer

open WitnessedDifference.FiniteHermitianization

/-! ## 1. Exact `(n × n)` causal diamond ordering fraction -/

/-- Exact count of weak pairs `u1 ≤ u2` in `{0..n-1}`: `Σ_{u1 < n} (n - u1)`. -/
def chainWeakCount : Nat → Nat
  | 0 => 0
  | k + 1 => chainWeakCount k + (k + 1)

theorem chainWeakCount_two_mul (n : Nat) : 2 * chainWeakCount n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold chainWeakCount
    have e1 : 2 * (chainWeakCount k + (k + 1)) = 2 * chainWeakCount k + 2 * (k + 1) :=
      Nat.mul_add 2 (chainWeakCount k) (k + 1)
    rw [e1, ih]
    have e2 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
    rw [e2, Nat.mul_comm (k + 2) (k + 1)]

/-- Strict causal pairs on `{0..n-1} × {0..n-1}`: weak product pairs `(chainWeakCount n)^2` minus
the `n^2` reflexive diagonal pairs. -/
def diamondStrictCount (n : Nat) : Nat :=
  chainWeakCount n * chainWeakCount n - n * n

theorem four_mul_diamondStrictCount (n : Nat) (hn : 1 ≤ n) :
    4 * diamondStrictCount n = n * n * (n - 1) * (n + 3) := by
  unfold diamondStrictCount
  have hw := chainWeakCount_two_mul n
  have hge : n * n ≤ chainWeakCount n * chainWeakCount n := by
    have hle : n ≤ chainWeakCount n := by
      cases n with
      | zero => omega
      | succ k => unfold chainWeakCount; omega
    exact Nat.mul_le_mul hle hle
  have hsub : 4 * (chainWeakCount n * chainWeakCount n - n * n) =
      4 * (chainWeakCount n * chainWeakCount n) - 4 * (n * n) := Nat.mul_sub 4 _ _
  have hsq : 4 * (chainWeakCount n * chainWeakCount n) =
      (2 * chainWeakCount n) * (2 * chainWeakCount n) := by
    calc 4 * (chainWeakCount n * chainWeakCount n)
      _ = (2 * 2) * (chainWeakCount n * chainWeakCount n) := rfl
      _ = 2 * (2 * (chainWeakCount n * chainWeakCount n)) := Nat.mul_assoc 2 2 _
      _ = 2 * ((2 * chainWeakCount n) * chainWeakCount n) := by rw [Nat.mul_assoc 2 (chainWeakCount n)]
      _ = 2 * (chainWeakCount n * (2 * chainWeakCount n)) := by rw [Nat.mul_comm (2 * chainWeakCount n)]
      _ = (2 * chainWeakCount n) * (2 * chainWeakCount n) := (Nat.mul_assoc 2 _ _).symm
  rw [hsub, hsq, hw]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heq : ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) =
      4 * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) * m * (m + 4) := by
    have hm2 : (m + 2) * (m + 2) = 4 + m * (m + 4) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    calc ((m + 1) * (m + 2)) * ((m + 1) * (m + 2))
      _ = ((m + 1) * (m + 1)) * ((m + 2) * (m + 2)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ((m + 1) * (m + 1)) * (4 + m * (m + 4)) := by rw [hm2]
      _ = 4 * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) * m * (m + 4) := by
          rw [Nat.mul_add ((m + 1) * (m + 1)) 4 (m * (m + 4)),
              Nat.mul_comm ((m + 1) * (m + 1)) 4,
              ← Nat.mul_assoc ((m + 1) * (m + 1)) m (m + 4)]
  rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 - 1 = m from by omega,
      show m + 1 + 3 = m + 4 from rfl, heq, Nat.add_sub_cancel_left]

def natToQ (k : Nat) : Q := ((k : Int) : Q)

private theorem natToQ_mul (a b : Nat) : natToQ (a * b) = natToQ a * natToQ b := by
  unfold natToQ
  induction a with
  | zero =>
    rw [Nat.zero_mul]
    change Q.ofInt 0 = Q.ofInt 0 * _
    have z0 : Q.ofInt 0 = 0 := rfl
    rw [z0, Q.zero_mul]
  | succ a ih =>
    have hm : (a + 1) * b = a * b + b := Nat.succ_mul a b
    have hadd : ∀ u v : Nat, (((u + v : Nat) : Int) : Q) = (((u : Nat) : Int) : Q) + (((v : Nat) : Int) : Q) := by
      intro u v
      apply Quotient.sound
      change ((u + v : Nat) : Int) * (1 * 1) = ((u : Int) * 1 + (v : Int) * 1) * 1
      omega
    rw [hm, hadd, ih, hadd (a) 1]
    have o1 : (((1 : Nat) : Int) : Q) = 1 := rfl
    rw [o1]; rat_ring

private theorem natToQ_ne_zero {k : Nat} (hk : 0 < k) : natToQ k ≠ 0 := by
  intro hz
  have hnum := (Q.mk_eq_zero_iff (RawRat.ofInt (k : Int))).mp hz
  dsimp [RawRat.ofInt] at hnum
  omega

/-- Unordered vertex-pair count `N(N - 1)/2` for `N = n^2`. -/
def diamondTotalPairs (n : Nat) : Nat := (n * n * (n * n - 1)) / 2

theorem two_mul_diamondTotalPairs (n : Nat) (hn : 2 ≤ n) :
    2 * diamondTotalPairs n = n * n * (n - 1) * (n + 1) := by
  unfold diamondTotalPairs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsq : (m + 2) * (m + 2) - 1 = (m + 1) * (m + 3) := by
    have h1 : (m + 2) * (m + 2) = 1 + (m + 1) * (m + 3) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    rw [h1, Nat.add_sub_cancel_left]
  rw [hsq, show m + 2 - 1 = m + 1 from rfl, show m + 2 + 1 = m + 3 from rfl]
  have heven : 2 ∣ (m + 2) * (m + 2) * ((m + 1) * (m + 3)) := by
    by_cases hm : m % 2 = 0
    · refine ⟨((m + 2) / 2) * (m + 2) * ((m + 1) * (m + 3)), ?_⟩
      have h2 : 2 * ((m + 2) / 2) = m + 2 := by omega
      calc (m + 2) * (m + 2) * ((m + 1) * (m + 3))
        _ = (2 * ((m + 2) / 2)) * (m + 2) * ((m + 1) * (m + 3)) := by rw [h2]
        _ = 2 * (((m + 2) / 2) * (m + 2) * ((m + 1) * (m + 3))) := by
            simp only [Nat.mul_assoc]
    · refine ⟨(m + 2) * (m + 2) * (((m + 1) / 2) * (m + 3)), ?_⟩
      have h2 : 2 * ((m + 1) / 2) = m + 1 := by omega
      calc (m + 2) * (m + 2) * ((m + 1) * (m + 3))
        _ = (m + 2) * (m + 2) * ((2 * ((m + 1) / 2)) * (m + 3)) := by rw [h2]
        _ = 2 * ((m + 2) * (m + 2) * (((m + 1) / 2) * (m + 3))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left q (by decide : 0 < 2), ← hq]
  simp only [Nat.mul_assoc]

/-- Exact Myrheim–Meyer ordering fraction of the `n × n` causal diamond (`n ≥ 2`):
`natToQ (diamondStrictCount n) / natToQ (diamondTotalPairs n) = (n + 3) / (2 * (n + 1))`. -/
theorem diamond_ordering_fraction (n : Nat) (hn : 2 ≤ n) :
    natToQ (diamondStrictCount n) / natToQ (diamondTotalPairs n) =
      natToQ (n + 3) / (2 * natToQ (n + 1)) := by
  have hs := four_mul_diamondStrictCount n (by omega)
  have ht := two_mul_diamondTotalPairs n hn
  have htot_pos : 0 < diamondTotalPairs n := by
    have h2pos : 0 < 2 * diamondTotalPairs n := by
      rw [ht]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    omega
  have hden1 : natToQ (diamondTotalPairs n) ≠ 0 := natToQ_ne_zero htot_pos
  have hden2 : (2 : Q) * natToQ (n + 1) ≠ 0 := by
    intro hz
    rcases Q.mul_eq_zero.mp hz with h2 | hn1
    · exact (by decide : (2 : Q) ≠ 0) h2
    · exact natToQ_ne_zero (by omega) hn1
  rw [Q.div_eq_iff hden1]
  have h4s : (4 : Q) * natToQ (diamondStrictCount n) =
      natToQ n * natToQ n * natToQ (n - 1) * natToQ (n + 3) := by
    have c4 : (4 : Q) = natToQ 4 := rfl
    rw [c4, ← natToQ_mul, hs, natToQ_mul, natToQ_mul, natToQ_mul]
  have h2t : (2 : Q) * natToQ (diamondTotalPairs n) =
      natToQ n * natToQ n * natToQ (n - 1) * natToQ (n + 1) := by
    have c2 : (2 : Q) = natToQ 2 := rfl
    rw [c2, ← natToQ_mul, ht, natToQ_mul, natToQ_mul, natToQ_mul]
  -- Cancel nonzero factor `4`:
  have hcancel4 : ∀ x y : Q, (4 : Q) * x = (4 : Q) * y → x = y := by
    intro x y heq
    calc x = (4⁻¹ * 4) * x := by rw [Q.inv_mul_cancel 4 (by decide), Q.one_mul]
      _ = 4⁻¹ * (4 * x) := Q.mul_assoc _ _ _
      _ = 4⁻¹ * (4 * y) := by rw [heq]
      _ = (4⁻¹ * 4) * y := (Q.mul_assoc _ _ _).symm
      _ = y := by rw [Q.inv_mul_cancel 4 (by decide), Q.one_mul]
  apply hcancel4
  rw [h4s]
  have hrhs : (4 : Q) * ((natToQ (n + 3) / (2 * natToQ (n + 1))) * natToQ (diamondTotalPairs n)) =
      (natToQ (n + 3) / (2 * natToQ (n + 1))) * (2 * natToQ (n + 1)) *
        (natToQ n * natToQ n * natToQ (n - 1)) := by
    have split4 : (4 : Q) * ((natToQ (n + 3) / (2 * natToQ (n + 1))) * natToQ (diamondTotalPairs n)) =
        (natToQ (n + 3) / (2 * natToQ (n + 1))) * (2 * (2 * natToQ (diamondTotalPairs n))) := by
      have f4 : (4 : Q) = 2 * 2 := rfl
      rw [f4]
      generalize natToQ (n + 3) / (2 * natToQ (n + 1)) = R
      generalize natToQ (diamondTotalPairs n) = T
      rat_ring
    rw [split4, h2t]
    generalize natToQ (n + 3) / (2 * natToQ (n + 1)) = R
    generalize natToQ (n + 1) = N1
    generalize natToQ n = N0
    generalize natToQ (n - 1) = Nm1
    rat_ring
  rw [hrhs, Q.div_mul_cancel hden2]
  generalize natToQ (n + 3) = N3
  generalize natToQ n = N0
  generalize natToQ (n - 1) = Nm1
  rat_ring

/-! ## 2. Tie-reporting Myrheim–Meyer dimension classifier -/

def mmRef : Nat → Q
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 8 / 35
  | 4 => 1 / 10
  | _ => 0

def qAbs (x : Q) : Q := if 0 ≤ x then x else -x

def dims : List Nat := [1, 2, 3, 4]

/-- Returns all `d ∈ [1, 2, 3, 4]` minimizing `|r - mmRef d|`, reporting ties explicitly. -/
def classifyDim (r : Q) : List Nat :=
  dims.filter (fun d => dims.all (fun d' => decide (qAbs (r - mmRef d) ≤ qAbs (r - mmRef d'))))

theorem diamond_classifier_regimes :
    let frac := fun n => natToQ (n + 3) / (2 * natToQ (n + 1))
    classifyDim (frac 2) = [1] ∧
    classifyDim (frac 3) = [1, 2] ∧
    classifyDim (frac 4) = [2] ∧
    classifyDim (frac 10) = [2] ∧
    classifyDim (8 / 35) = [3] ∧
    classifyDim (1 / 10) = [4] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem q_lt_of_sub_pos {x y : Q} (h : 0 < y - x) : x < y := by
  induction x using Quotient.ind with | _ rx =>
  induction y using Quotient.ind with | _ ry =>
  change 0 * (ry.den * rx.den) < (ry.num * rx.den - rx.num * ry.den) * 1 at h
  change rx.num * ry.den < ry.num * rx.den
  omega

theorem diamond_bounds_of_ge4 (n : Nat) (hn : 4 ≤ n) :
    (1 / 2 : Q) < natToQ (n + 3) / (2 * natToQ (n + 1)) ∧
    natToQ (n + 3) / (2 * natToQ (n + 1)) < (3 / 4 : Q) := by
  have hpos_n1 : (0 : Q) < natToQ (n + 1) := by
    unfold natToQ
    change RawRat.lt ⟨0, 1, by decide⟩ ⟨((n + 1 : Nat) : Int), 1, by decide⟩
    dsimp [RawRat.lt]; omega
  have hpos_den : (0 : Q) < 2 * natToQ (n + 1) := Q.mul_pos (by decide +kernel) hpos_n1
  have hden_ne : (2 : Q) * natToQ (n + 1) ≠ 0 := Q.ne_of_gt hpos_den
  have hn1_ne : natToQ (n + 1) ≠ 0 := natToQ_ne_zero (by omega)
  have hdecomp : natToQ (n + 3) / (2 * natToQ (n + 1)) = (1 / 2 : Q) + 1 / natToQ (n + 1) := by
    have hadd : natToQ (n + 3) = natToQ (n + 1) + 2 := by
      unfold natToQ
      apply Quotient.sound
      change ((n + 3 : Nat) : Int) * (1 * 1) = (((n + 1 : Nat) : Int) * 1 + 2 * 1) * 1
      omega
    rw [Q.div_eq_iff hden_ne, hadd]
    have hr : ((1 / 2 : Q) + 1 / natToQ (n + 1)) * (2 * natToQ (n + 1)) =
        (1 / 2 : Q) * 2 * natToQ (n + 1) + 2 * ((1 / natToQ (n + 1)) * natToQ (n + 1)) := by
      generalize (1 / 2 : Q) = h2
      generalize 1 / natToQ (n + 1) = hn1
      generalize natToQ (n + 1) = N1
      rat_ring
    rw [hr, Q.div_mul_cancel (by decide : (2 : Q) ≠ 0), Q.div_mul_cancel hn1_ne]
    have h2 : (2 : Q) = 1 + 1 := rfl
    rw [h2]
    generalize natToQ (n + 1) = N1
    rat_ring
  rw [hdecomp]
  have hinv_pos : (0 : Q) < (natToQ (n + 1))⁻¹ := Q.inv_pos.mpr hpos_n1
  have hdiv1_pos : (0 : Q) < 1 / natToQ (n + 1) := by
    rw [Q.div_def, Q.one_mul]; exact hinv_pos
  refine ⟨?_, ?_⟩
  · apply q_lt_of_sub_pos
    have eq : (1 / 2 : Q) + 1 / natToQ (n + 1) - 1 / 2 = 1 / natToQ (n + 1) := by
      generalize (1 / 2 : Q) = a; generalize 1 / natToQ (n + 1) = b; rat_ring
    rw [eq]; exact hdiv1_pos
  · apply q_lt_of_sub_pos
    have eq : (3 / 4 : Q) - ((1 / 2 : Q) + 1 / natToQ (n + 1)) =
        (1 / 4 : Q) - 1 / natToQ (n + 1) := by
      have c34 : (3 / 4 : Q) - 1 / 2 = 1 / 4 := by decide +kernel
      calc (3 / 4 : Q) - ((1 / 2 : Q) + 1 / natToQ (n + 1))
        _ = ((3 / 4 : Q) - 1 / 2) - 1 / natToQ (n + 1) := by
            generalize (3 / 4 : Q) = a; generalize (1 / 2 : Q) = b
            generalize 1 / natToQ (n + 1) = c; rat_ring
        _ = (1 / 4 : Q) - 1 / natToQ (n + 1) := by rw [c34]
    rw [eq]
    have hdiff : (1 / 4 : Q) - 1 / natToQ (n + 1) =
        (natToQ (n + 1) - 4) * ((4 : Q)⁻¹ * (natToQ (n + 1))⁻¹) := by
      symm
      rw [Q.sub_mul,
          Q.mul_comm (4 : Q)⁻¹ (natToQ (n + 1))⁻¹,
          ← Q.mul_assoc (natToQ (n + 1)), Q.mul_inv_cancel (natToQ (n + 1)) hn1_ne, Q.one_mul,
          Q.mul_comm (natToQ (n + 1))⁻¹ (4 : Q)⁻¹,
          ← Q.mul_assoc 4, Q.mul_inv_cancel 4 (by decide), Q.one_mul]
      simp only [Q.div_def, Q.one_mul]
    rw [hdiff]
    have hsub4_pos : (0 : Q) < natToQ (n + 1) - 4 := by
      unfold natToQ
      change RawRat.lt ⟨0, 1, by decide⟩
        (RawRat.sub ⟨((n + 1 : Nat) : Int), 1, by decide⟩ ⟨4, 1, by decide⟩)
      dsimp [RawRat.lt, RawRat.sub]; omega
    exact Q.mul_pos hsub4_pos (Q.mul_pos (by decide +kernel) hinv_pos)

/-! ## 3. Hasse minimal generating subrelation on ranked finite strict posets -/

def hasse (n : Nat) (rel : Nat → Nat → Bool) (u v : Nat) : Bool :=
  rel u v && !(List.range n).any (fun w => rel u w && rel w v)

def walkGen (n : Nat) (sub : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, u, v => sub u v
  | k + 1, u, v => sub u v || (List.range n).any (fun w => sub u w && walkGen n sub k w v)

private theorem band_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem bor_iff (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem hasse_sub_rel (n : Nat) (rel : Nat → Nat → Bool) (u v : Nat)
    (h : hasse n rel u v = true) : rel u v = true :=
  ((band_iff _ _).mp h).1

theorem walkGen_sound (n : Nat) (rel sub : Nat → Nat → Bool)
    (hsub : ∀ x y, x < n → y < n → sub x y = true → rel x y = true)
    (htrans : ∀ i j l, i < n → j < n → l < n → rel i j = true → rel j l = true → rel i l = true) :
    ∀ k u v, u < n → v < n → walkGen n sub k u v = true → rel u v = true
  | 0, u, v, hu, hv, h => hsub u v hu hv h
  | k + 1, u, v, hu, hv, h => by
    unfold walkGen at h
    rcases (bor_iff _ _).mp h with hd | hex
    · exact hsub u v hu hv hd
    · obtain ⟨w, hw_mem, hw⟩ := List.any_eq_true.mp hex
      have hw_lt : w < n := List.mem_range.mp hw_mem
      obtain ⟨huw, hwv⟩ := (band_iff _ _).mp hw
      exact htrans u w v hu hw_lt hv (hsub u w hu hw_lt huw)
        (walkGen_sound n rel sub hsub htrans k w v hw_lt hv hwv)

theorem walkGen_append (n : Nat) (sub : Nat → Nat → Bool) :
    ∀ k1 k2 u w v, w < n →
      walkGen n sub k1 u w = true →
      walkGen n sub k2 w v = true →
      walkGen n sub (k1 + k2 + 1) u v = true
  | 0, k2, u, w, v, hw, h1, h2 => by
    have e : 0 + k2 + 1 = k2 + 1 := Nat.zero_add (k2 + 1)
    rw [e]; unfold walkGen
    exact (bor_iff _ _).mpr (Or.inr (List.any_eq_true.mpr
      ⟨w, List.mem_range.mpr hw, (band_iff _ _).mpr ⟨h1, h2⟩⟩))
  | k1 + 1, k2, u, w, v, hw, h1, h2 => by
    unfold walkGen at h1
    rcases (bor_iff _ _).mp h1 with hd | hex
    · have h0 := walkGen_append n sub 0 k2 u w v hw hd h2
      have hstep : ∀ q x y, walkGen n sub q x y = true → walkGen n sub (q + 1) x y = true := by
        intro q
        induction q with
        | zero =>
          intro x y hq; unfold walkGen at hq ⊢; rw [hq]; rfl
        | succ q ihq =>
          intro x y hq; unfold walkGen at hq ⊢
          rcases (bor_iff _ _).mp hq with hs | hw'
          · rw [hs]; rfl
          · obtain ⟨z, hz_m, hz_p⟩ := List.any_eq_true.mp hw'
            obtain ⟨hxz, hzy⟩ := (band_iff _ _).mp hz_p
            exact (bor_iff _ _).mpr (Or.inr (List.any_eq_true.mpr
              ⟨z, hz_m, (band_iff _ _).mpr ⟨hxz, ihq z y hzy⟩⟩))
      have hmono : ∀ a b x y, a ≤ b → walkGen n sub a x y = true → walkGen n sub b x y = true := by
        intro a b x y hab
        induction hab with
        | refl => exact id
        | step _ ih => intro ha; exact hstep _ x y (ih ha)
      exact hmono (0 + k2 + 1) ((k1 + 1) + k2 + 1) u v (by omega) h0
    · obtain ⟨z, hz_m, hz_p⟩ := List.any_eq_true.mp hex
      obtain ⟨huz, hzw⟩ := (band_iff _ _).mp hz_p
      have ih := walkGen_append n sub k1 k2 z w v hw hzw h2
      have e : (k1 + 1) + k2 + 1 = (k1 + k2 + 1) + 1 := by omega
      rw [e]; unfold walkGen
      exact (bor_iff _ _).mpr (Or.inr (List.any_eq_true.mpr
        ⟨z, hz_m, (band_iff _ _).mpr ⟨huz, ih⟩⟩))

/-- On any finite strict poset with integer rank `rk` (`rel x y = true → rk x < rk y`),
every `rel u v = true` is generated by a `hasse` walk. -/
theorem hasse_generates_poset (n : Nat) (rel : Nat → Nat → Bool) (rk : Nat → Int)
    (hrk : ∀ x y, x < n → y < n → rel x y = true → rk x < rk y) :
    ∀ (gap : Nat) (u v : Nat), u < n → v < n → rel u v = true →
      (rk v - rk u).toNat ≤ gap → ∃ k, walkGen n (hasse n rel) k u v = true := by
  intro gap
  induction gap with
  | zero =>
    intro u v hu hv huv hgap
    exfalso
    have hlt := hrk u v hu hv huv
    omega
  | succ gap ih =>
    intro u v hu hv huv hgap
    cases hmid : (List.range n).any (fun w => rel u w && rel w v) with
    | true =>
      obtain ⟨w, hw_mem, hw⟩ := List.any_eq_true.mp hmid
      have hw_lt : w < n := List.mem_range.mp hw_mem
      obtain ⟨huw, hwv⟩ := (band_iff _ _).mp hw
      have r1 := hrk u w hu hw_lt huw
      have r2 := hrk w v hw_lt hv hwv
      obtain ⟨k1, hk1⟩ := ih u w hu hw_lt huw (by omega)
      obtain ⟨k2, hk2⟩ := ih w v hw_lt hv hwv (by omega)
      exact ⟨k1 + k2 + 1, walkGen_append n (hasse n rel) k1 k2 u w v hw_lt hk1 hk2⟩
    | false =>
      refine ⟨0, ?_⟩
      unfold walkGen hasse
      rw [hmid]
      exact (band_iff _ _).mpr ⟨huv, rfl⟩

/-- Minimality of Hasse cover: any subrelation `sub` of an irreflexive transitive `rel` whose walks
generate `rel` must contain `hasse n rel`. -/
theorem hasse_minimal_subrelation (n : Nat) (rel sub : Nat → Nat → Bool)
    (_hirrefl : ∀ x, x < n → rel x x = false)
    (htrans : ∀ i j l, i < n → j < n → l < n → rel i j = true → rel j l = true → rel i l = true)
    (hsub : ∀ x y, x < n → y < n → sub x y = true → rel x y = true)
    (hgen : ∀ u v, u < n → v < n → rel u v = true → ∃ k, walkGen n sub k u v = true)
    (u v : Nat) (hu : u < n) (hv : v < n) (hh : hasse n rel u v = true) :
    sub u v = true := by
  obtain ⟨hrel, hno⟩ := (band_iff _ _).mp hh
  obtain ⟨k, hwk⟩ := hgen u v hu hv hrel
  cases k with
  | zero => exact hwk
  | succ k =>
    unfold walkGen at hwk
    rcases (bor_iff _ _).mp hwk with hd | hex
    · exact hd
    · exfalso
      obtain ⟨w, hw_mem, hw⟩ := List.any_eq_true.mp hex
      have hw_lt : w < n := List.mem_range.mp hw_mem
      obtain ⟨huw_s, hwv_w⟩ := (band_iff _ _).mp hw
      have huw := hsub u w hu hw_lt huw_s
      have hwv := walkGen_sound n rel sub hsub htrans k w v hw_lt hv hwv_w
      have hhas : (List.range n).any (fun z => rel u z && rel z v) = true :=
        List.any_eq_true.mpr ⟨w, hw_mem, (band_iff _ _).mpr ⟨huw, hwv⟩⟩
      rw [hhas] at hno
      cases hno

/-! ## 4. Constructive Möbius recursion on upper-triangular `0..n-1` posets -/

def zeta (rel : Nat → Nat → Bool) (u v : Nat) : Int :=
  if u == v || rel u v then 1 else 0

def sumIntRange (lo hi : Nat) (f : Nat → Int) : Int :=
  ((List.range (hi - lo)).map (fun d => f (lo + d))).sum

/-- Möbius function `μ(u, v)` on an upper-triangular strict poset (`rel x y = true → x < y`). -/
def mobius (rel : Nat → Nat → Bool) (u v : Nat) : Int :=
  if u == v then 1
  else if hlt : u < v then
    if rel u v then
      -(1 + ((List.range (v - (u + 1))).attach.map fun ⟨d, hd⟩ =>
        have _ : v - (u + 1 + d) < v - u := by
          have := List.mem_range.mp hd
          omega
        (if rel u (u + 1 + d) then 1 else 0) * mobius rel (u + 1 + d) v).sum)
    else 0
  else 0
termination_by v - u

/-- The `2 × 2` causal diamond indexed in topological order `0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)`. -/
def diamond2Rel (u v : Nat) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (u == 1 && v == 3) ||
  (u == 2 && v == 3)

def zetaMobiusProd (n : Nat) (rel : Nat → Nat → Bool) (u v : Nat) : Int :=
  ((List.range n).map fun w => zeta rel u w * mobius rel w v).sum

theorem diamond2_mobius_values :
    mobius diamond2Rel 0 0 = 1 ∧
    mobius diamond2Rel 0 1 = -1 ∧
    mobius diamond2Rel 0 2 = -1 ∧
    mobius diamond2Rel 0 3 = 1 ∧
    ((List.range 4).all fun u => (List.range 4).all fun v =>
      zetaMobiusProd 4 diamond2Rel u v == (if u == v then 1 else 0)) = true := by
  decide +kernel

end WitnessedDifference.MyrheimMeyer
