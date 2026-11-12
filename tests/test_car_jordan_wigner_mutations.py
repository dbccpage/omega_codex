"""Statement mutations of CarJordanWigner that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests.

The module imports WitnessedDifference.PauliStrings and WitnessedDifference.ClassicalCorner.
Each copy is compiled with `lake env lean`. When the build tree has no PauliStrings object file
yet (the module is not a build root), the test compiles PauliStrings once into a temporary
directory that mirrors the built WitnessedDifference objects, puts it first on LEAN_PATH and
calls `lean` with that path.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel evaluated
  the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample; all refutations are appended to the unmutated module and must compile with
  no `sorry`. This shows the mutated statement is false, independently of why the mutated proof
  script stops.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/CarJordanWigner.lean"
DEPENDENCY = ROOT / "lean4/WitnessedDifference/PauliStrings.lean"
BUILD = ROOT / ".lake/build/lib/lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "C1_symp_iff_equal": (
        "    (symp (jw n a) (jw n b) = true ↔ a ≠ b)",
        "    (symp (jw n a) (jw n b) = true ↔ a = b)",
        "jw_symp", "refute"),
    "C2_symp_drops_first_bound": (
        "theorem jw_symp : ∀ (n a b : Nat), a ≤ 2 * n → b ≤ 2 * n →",
        "theorem jw_symp : ∀ (n a b : Nat), b ≤ 2 * n →",
        "jw_symp", "refute"),
    "C3_majorana_squares_to_minus_one": (
        "theorem jw_mul_self (n a : Nat) : mul (jw n a) (jw n a) = ident n := by",
        "theorem jw_mul_self (n a : Nat) : mul (jw n a) (jw n a) = neg (ident n) := by",
        "jw_mul_self", "refute"),
    "C4_majorana_antihermitian": (
        "theorem jw_hermitian (n a : Nat) : adj (jw n a) = jw n a :=",
        "theorem jw_hermitian (n a : Nat) : adj (jw n a) = neg (jw n a) :=",
        "jw_hermitian", "refute"),
    "C5_anticomm_drops_distinct": (
        "theorem jw_anticomm (n a b : Nat) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hab : a ≠ b) :",
        "theorem jw_anticomm (n a b : Nat) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) :",
        "jw_anticomm", "refute"),
    "C6_parity_product_identity": (
        "theorem parityProd_eq : ∀ n, parityProd n = parityString n",
        "theorem parityProd_eq : ∀ n, parityProd n = ident n",
        "parityProd_eq", "refute"),
    "C7_parity_acts_trivially": (
        "    act (parityString c.length) (0, c) = (sgn (par c), c) := by",
        "    act (parityString c.length) (0, c) = (0, c) := by",
        "parity_act", "refute"),
    "C8_parity_anticomm_drops_range": (
        "theorem parity_anticomm (n a : Nat) (ha : a < 2 * n) :",
        "theorem parity_anticomm (n a : Nat) :",
        "parity_anticomm", "refute"),
    "C9_bilinear_anticommutes_with_parity": (
        "      mul (parityString n) (mul (jw n a) (jw n b)) := by",
        "      neg (mul (parityString n) (mul (jw n a) (jw n b))) := by",
        "parity_comm_bilinear", "refute"),
    "C10_even_sector_off_by_one": (
        "    ((allBits (n + 1)).filter (fun c => !par c)).length = 2 ^ n := (sector_counts n).2.1",
        "    ((allBits (n + 1)).filter (fun c => !par c)).length = 2 ^ n + 1 := (sector_counts n).2.1",
        "even_sector_card", "refute"),
    "C11_car_drops_distinct_modes": (
        "theorem car_anticommute_ne (e1 e2 : Bool) : ∀ (j k : Nat) (c : List Bool), j ≠ k →",
        "theorem car_anticommute_ne (e1 e2 : Bool) : ∀ (j k : Nat) (c : List Bool),",
        "car_anticommute_ne", "refute"),
    "C12_square_nonzero": (
        "theorem car_square_zero (e : Bool) : ∀ (j : Nat) (c : List Bool), comp (op e j) (op e j) c = none",
        "theorem car_square_zero (e : Bool) : ∀ (j : Nat) (c : List Bool), comp (op e j) (op e j) c ≠ none",
        "car_square_zero", "refute"),
    "C13_mixed_drops_mode_range": (
        "theorem car_mixed_eq (e : Bool) : ∀ (j : Nat) (c : List Bool), j < c.length →",
        "theorem car_mixed_eq (e : Bool) : ∀ (j : Nat) (c : List Bool),",
        "car_mixed_eq", "refute"),
    "C14_car_matrix_not_diagonal": (
        "      if j = k ∧ c = t then 1 else 0 := by",
        "      if j = k then 1 else 0 := by",
        "car_matrix", "refute"),
    "C15_number_projects_on_empty": (
        "    comp (op true j) (op false j) c = if c.getD j false then some (false, c) else none",
        "    comp (op true j) (op false j) c = if !c.getD j false then some (false, c) else none",
        "number_op", "refute"),
    "C16_lowering_no_cancellation": (
        "    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1 + 2",
        "    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1",
        "two_lowering", "refute"),
    "C17_gauss_drops_length": (
        "theorem lowering_gauss (n j : Nat) (c : List Bool) (hj : j < n) (hc : c.length = n) :",
        "theorem lowering_gauss (n j : Nat) (c : List Bool) (hj : j < n) :",
        "lowering_gauss", "refute"),
    "C18_transpose_flips_sign": (
        "    op false j c = some (s, d) ↔ op true j d = some (s, c)",
        "    op false j c = some (s, d) ↔ op true j d = some (!s, c)",
        "low_cre_transpose", "refute"),
    "C19_stringless_wrong_pair": (
        "    firstFailure stringless 2 = some (0, 2) ∧",
        "    firstFailure stringless 2 = some (0, 3) ∧",
        "stringless_first_failure", "decide"),
    "C20_three_modes_fail": (
        "    firstFailure (majoranas 3) 3 = none ∧ firstFailure (majoranas 4) 4 = none := by decide",
        "    firstFailure (majoranas 3) 3 = some (0, 0) ∧ firstFailure (majoranas 4) 4 = none := by decide",
        "clifford_failure_none", "decide"),
    "C21_number_trace_two": (
        "    N.mul N = N ∧ N.tr = 1 ∧ N.det = 0 := by decide",
        "    N.mul N = N ∧ N.tr = 2 ∧ N.det = 0 := by decide",
        "single_mode_car", "decide"),
    "C22_commutator_symmetric": (
        "    (P.mul J).sub (J.mul P) = ⟨0, 2, -2, 0⟩ ∧",
        "    (P.mul J).sub (J.mul P) = ⟨0, 2, 2, 0⟩ ∧",
        "superselection_countermodel", "decide"),
    "C23_two_mode_number_trace": (
        "(matMul (matT tfqmC2 4) tfqmC2 4) 4) 4 = 4 := by",
        "(matMul (matT tfqmC2 4) tfqmC2 4) 4) 4 = 3 := by",
        "two_mode_car", "decide"),
    "C24_star_hop_sign": (
        "      [some (1, 5), some (-1, 12), some (1, 9), some (1, 10), some (-1, 3), some (-1, 6)] ∧",
        "      [some (1, 5), some (1, 12), some (1, 9), some (1, 10), some (-1, 3), some (-1, 6)] ∧",
        "star_exchange", "decide"),
    "C25_naive_exchange_product": (
        "      (starHops.getD i (0, 0)).2).map Prod.fst)).foldl (· * ·) 1 = -1 := by decide",
        "      (starHops.getD i (0, 0)).2).map Prod.fst)).foldl (· * ·) 1 = 1 := by decide",
        "star_exchange", "decide"),
    "C26_y_junction_masks_reversed": (
        "    yTraj.map (fun p => 2 ^ p.1 + 2 ^ p.2) = starMasks := by decide",
        "    yTraj.map (fun p => 2 ^ p.1 + 2 ^ p.2) = starMasks.reverse := by decide",
        "y_junction_exchange", "decide"),
    "C27_gauge_removes_holonomy": (
        "      (false ^^ g3 ^^ g4) ^^ (true ^^ g4 ^^ g5) ^^ (true ^^ g5 ^^ g0)) = true := by decide",
        "      (false ^^ g3 ^^ g4) ^^ (true ^^ g4 ^^ g5) ^^ (true ^^ g5 ^^ g0)) = false := by decide",
        "star_gauge_invariant", "decide"),
    "C28_fock_sign_flipped": (
        "    twoCre 0 1 = some (-1, 3) ∧ twoCre 1 0 = some (1, 3) ∧",
        "    twoCre 0 1 = some (1, 3) ∧ twoCre 1 0 = some (1, 3) ∧",
        "fock_sign_fixtures", "decide"),
    "C29_path_drops_validity": (
        "    ValidPath (p :: r) → p.1 < p.2 → ∀ t ∈ p :: r, t.1 < t.2",
        "    p.1 < p.2 → ∀ t ∈ p :: r, t.1 < t.2",
        "path_order_preserved", "refute"),
    "C30_exchange_drops_validity": (
        "theorem path_no_exchange (a b : Nat) (r : List (Nat × Nat)) (hab : a < b)\n"
        "    (hv : ValidPath ((a, b) :: r)) : (b, a) ∉ (a, b) :: r := by",
        "theorem path_no_exchange (a b : Nat) (r : List (Nat × Nat)) (hab : a < b) :\n"
        "    (b, a) ∉ (a, b) :: r := by",
        "path_no_exchange", "refute"),
    "C31_psd_strict": (
        "    0 ≤ v0 * (v0 + v1) + v1 * (v0 + v1) := by",
        "    0 < v0 * (v0 + v1) + v1 * (v0 + v1) := by",
        "rho_psd", "refute"),
    "C32_same_kind_anticommutator_one": (
        "    val (comp (op e j) (op e k) c) t + val (comp (op e k) (op e j) c) t = 0 := by",
        "    val (comp (op e j) (op e k) c) t + val (comp (op e k) (op e j) c) t = 1 := by",
        "car_matrix_same", "refute"),
    "C33_raising_no_cancellation": (
        "    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1 + 2",
        "    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1",
        "two_raising", "refute"),
    "C34_local_parity_drops_bound": (
        "theorem localParity_eq : ∀ n j, j < n → localParity n j = zAt n j",
        "theorem localParity_eq : ∀ n j, localParity n j = zAt n j",
        "localParity_eq", "refute"),
    "C35_odd_sector_off_by_one": (
        "    ((allBits (n + 1)).filter (fun c => par c)).length = 2 ^ n := (sector_counts n).2.2",
        "    ((allBits (n + 1)).filter (fun c => par c)).length = 2 ^ n + 1 := (sector_counts n).2.2",
        "odd_sector_card", "refute"),
    "C36_mask_rule_wrong_kind": (
        "      (match carAnn m.val i.val, op false i.val (bitsLSB 4 m.val) with",
        "      (match carAnn m.val i.val, op true i.val (bitsLSB 4 m.val) with",
        "mask_rule_matches", "decide"),
    "C37_parity_squares_to_minus_one": (
        "theorem parity_sq (n : Nat) : mul (parityString n) (parityString n) = ident n := by",
        "theorem parity_sq (n : Nat) : mul (parityString n) (parityString n) = neg (ident n) := by",
        "parity_sq", "refute"),
    "C38_bilinear_drops_first_bound": (
        "theorem parity_comm_bilinear (n a b : Nat) (ha : a < 2 * n) (hb : b < 2 * n) :",
        "theorem parity_comm_bilinear (n a b : Nat) (hb : b < 2 * n) :",
        "parity_comm_bilinear", "refute"),
    "C39_pinned_sign_flipped": (
        "    op false 1 [true, true, false] = some (true, [true, false, false]) ∧",
        "    op false 1 [true, true, false] = some (false, [true, false, false]) ∧",
        "op_fixtures", "decide"),
    "C40_matrix_product_reversed": (
        "        matMul (matOf 2 (op e j.val)) (matOf 2 (op f k.val)) 4 := by decide +kernel",
        "        matMul (matOf 2 (op f k.val)) (matOf 2 (op e j.val)) 4 := by decide +kernel",
        "matOf_comp_two", "decide"),
    "C41_raising_gauss_drops_length": (
        "theorem raising_gauss (n j : Nat) (c : List Bool) (hj : j < n) (hc : c.length = n) :",
        "theorem raising_gauss (n j : Nat) (c : List Bool) (hj : j < n) :",
        "raising_gauss", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "C1_symp_iff_equal": """
example (H : ∀ (n a b : Nat), a ≤ 2 * n → b ≤ 2 * n →
    (symp (jw n a) (jw n b) = true ↔ a = b)) : False := by
  have := (H 1 0 0 (by decide) (by decide)).2 rfl
  exact absurd this (by decide)
""",
    "C2_symp_drops_first_bound": """
example (H : ∀ (n a b : Nat), b ≤ 2 * n →
    (symp (jw n a) (jw n b) = true ↔ a ≠ b)) : False := by
  have := (H 0 1 0 (by decide)).2 (by decide)
  exact absurd this (by decide)
""",
    "C3_majorana_squares_to_minus_one": """
example (H : ∀ (n a : Nat), mul (jw n a) (jw n a) = neg (ident n)) : False := by
  have := H 1 1
  exact absurd this (by decide)
""",
    "C4_majorana_antihermitian": """
example (H : ∀ (n a : Nat), adj (jw n a) = neg (jw n a)) : False := by
  have := H 1 0
  exact absurd this (by decide)
""",
    "C5_anticomm_drops_distinct": """
example (H : ∀ (n a b : Nat) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n),
    mul (jw n b) (jw n a) = neg (mul (jw n a) (jw n b))) : False := by
  have := H 1 0 0 (by decide) (by decide)
  exact absurd this (by decide)
""",
    "C6_parity_product_identity": """
example (H : ∀ n, parityProd n = ident n) : False := by
  have := H 1
  exact absurd this (by decide)
""",
    "C7_parity_acts_trivially": """
example (H : ∀ c : List Bool, act (parityString c.length) (0, c) = (0, c)) : False := by
  have := H [true]
  exact absurd this (by decide)
""",
    "C8_parity_anticomm_drops_range": """
example (H : ∀ (n a : Nat),
    mul (parityString n) (jw n a) = neg (mul (jw n a) (parityString n))) : False := by
  have := H 0 0
  exact absurd this (by decide)
""",
    "C9_bilinear_anticommutes_with_parity": """
example (H : ∀ (n a b : Nat) (ha : a < 2 * n) (hb : b < 2 * n),
    mul (mul (jw n a) (jw n b)) (parityString n) =
      neg (mul (parityString n) (mul (jw n a) (jw n b)))) : False := by
  have := H 1 0 1 (by decide) (by decide)
  exact absurd this (by decide)
""",
    "C10_even_sector_off_by_one": """
example (H : ∀ n : Nat, ((allBits (n + 1)).filter (fun c => !par c)).length = 2 ^ n + 1) :
    False := by
  have := H 0
  exact absurd this (by decide)
""",
    "C11_car_drops_distinct_modes": """
example (H : ∀ (e1 e2 : Bool) (j k : Nat) (c : List Bool),
    AntiCancel (comp (op e1 j) (op e2 k) c) (comp (op e2 k) (op e1 j) c)) : False := by
  rcases H false true 0 0 [true] with ⟨_, h⟩ | ⟨s, d, h, _⟩
  · exact absurd h (by decide)
  · simp [comp, op] at h
""",
    "C12_square_nonzero": """
example (H : ∀ (e : Bool) (j : Nat) (c : List Bool), comp (op e j) (op e j) c ≠ none) :
    False :=
  H false 0 [] rfl
""",
    "C13_mixed_drops_mode_range": """
example (H : ∀ (e : Bool) (j : Nat) (c : List Bool),
    (comp (op e j) (op (!e) j) c = some (false, c) ∧ comp (op (!e) j) (op e j) c = none) ∨
    (comp (op e j) (op (!e) j) c = none ∧ comp (op (!e) j) (op e j) c = some (false, c))) :
    False := by
  rcases H false 0 [] with ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
""",
    "C14_car_matrix_not_diagonal": """
example (H : ∀ (e : Bool) (j k : Nat) (c t : List Bool) (hj : j < c.length),
    val (comp (op e j) (op (!e) k) c) t + val (comp (op (!e) k) (op e j) c) t =
      if j = k then 1 else 0) : False := by
  have := H false 0 0 [true] [false] (by decide)
  exact absurd this (by decide)
""",
    "C15_number_projects_on_empty": """
example (H : ∀ (j : Nat) (c : List Bool),
    comp (op true j) (op false j) c = if !c.getD j false then some (false, c) else none) :
    False := by
  have := H 0 [true]
  exact absurd this (by decide)
""",
    "C16_lowering_no_cancellation": """
example (H : ∀ (n j : Nat) (c : List Bool), j < n → c.length = n →
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    match op false j c with
    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1
    | some (s, d) => d = (act (jw n (2 * j)) (0, c)).2 ∧
        (act (jw n (2 * j)) (0, c)).1 = sgn s ∧
        (act (jw n (2 * j + 1)) (0, c)).1 + 1 = (act (jw n (2 * j)) (0, c)).1) : False := by
  have := (H 1 0 [false] (by decide) rfl).2
  rw [show op false 0 [false] = none from rfl] at this
  exact absurd this (by decide)
""",
    "C17_gauss_drops_length": """
example (H : ∀ (n j : Nat) (c : List Bool) (hj : j < n),
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    coeff 1 (act (jw n (2 * j)) (0, c)).1 (act (jw n (2 * j + 1)) (0, c)).1 =
      twice (op false j c) ∧
    ∀ s d, op false j c = some (s, d) → d = (act (jw n (2 * j)) (0, c)).2) : False := by
  have := (H 1 0 [true, false] (by decide)).2.2 false [false, false] rfl
  exact absurd this (by decide)
""",
    "C18_transpose_flips_sign": """
example (H : ∀ (j : Nat) (c d : List Bool) (s : Bool),
    op false j c = some (s, d) ↔ op true j d = some (!s, c)) : False := by
  have := (H 0 [true] [false] false).1 rfl
  exact absurd this (by decide)
""",
    "C29_path_drops_validity": """
example (H : ∀ (p : Nat × Nat) (r : List (Nat × Nat)),
    p.1 < p.2 → ∀ t ∈ p :: r, t.1 < t.2) : False := by
  have := H (0, 1) [(1, 0)] (by decide) (1, 0) (by simp)
  exact absurd this (by decide)
""",
    "C30_exchange_drops_validity": """
example (H : ∀ (a b : Nat) (r : List (Nat × Nat)) (hab : a < b),
    (b, a) ∉ (a, b) :: r) : False :=
  H 0 1 [(1, 0)] (by decide) (by simp)
""",
    "C31_psd_strict": """
example (H : ∀ v0 v1 : Int,
    v0 * (v0 + v1) + v1 * (v0 + v1) = (v0 + v1) * (v0 + v1) ∧
    0 < v0 * (v0 + v1) + v1 * (v0 + v1)) : False := by
  have := (H 0 0).2
  exact absurd this (by decide)
""",
    "C32_same_kind_anticommutator_one": """
example (H : ∀ (e : Bool) (j k : Nat) (c t : List Bool),
    val (comp (op e j) (op e k) c) t + val (comp (op e k) (op e j) c) t = 1) : False := by
  have := H false 0 0 [] []
  exact absurd this (by decide)
""",
    "C33_raising_no_cancellation": """
example (H : ∀ (n j : Nat) (c : List Bool), j < n → c.length = n →
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    match op true j c with
    | none => (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1
    | some (s, d) => d = (act (jw n (2 * j)) (0, c)).2 ∧
        (act (jw n (2 * j)) (0, c)).1 = sgn s ∧
        (act (jw n (2 * j + 1)) (0, c)).1 + 3 = (act (jw n (2 * j)) (0, c)).1) : False := by
  have := (H 1 0 [true] (by decide) rfl).2
  rw [show op true 0 [true] = none from rfl] at this
  exact absurd this (by decide)
""",
    "C34_local_parity_drops_bound": """
example (H : ∀ n j, localParity n j = zAt n j) : False := by
  have := H 1 1
  exact absurd this (by decide)
""",
    "C35_odd_sector_off_by_one": """
example (H : ∀ n : Nat, ((allBits (n + 1)).filter (fun c => par c)).length = 2 ^ n + 1) :
    False := by
  have := H 0
  exact absurd this (by decide)
""",
    "C37_parity_squares_to_minus_one": """
example (H : ∀ n : Nat, mul (parityString n) (parityString n) = neg (ident n)) : False := by
  have := H 0
  exact absurd this (by decide)
""",
    "C38_bilinear_drops_first_bound": """
example (H : ∀ (n a b : Nat) (hb : b < 2 * n),
    mul (mul (jw n a) (jw n b)) (parityString n) =
      mul (parityString n) (mul (jw n a) (jw n b))) : False := by
  have := H 1 2 0 (by decide)
  exact absurd this (by decide)
""",
    "C41_raising_gauss_drops_length": """
example (H : ∀ (n j : Nat) (c : List Bool) (hj : j < n),
    (act (jw n (2 * j)) (0, c)).2 = (act (jw n (2 * j + 1)) (0, c)).2 ∧
    coeff 3 (act (jw n (2 * j)) (0, c)).1 (act (jw n (2 * j + 1)) (0, c)).1 =
      twice (op true j c) ∧
    ∀ s d, op true j c = some (s, d) → d = (act (jw n (2 * j)) (0, c)).2) : False := by
  have := (H 1 0 [false, false] (by decide)).2.2 false [true, false] rfl
  exact absurd this (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
NAMESPACE_END = "end WitnessedDifference.CarJordanWigner"


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CarJordanWignerMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.command = ["lake", "env", "lean"]
        cls.objdir = None
        built = BUILD / "WitnessedDifference/PauliStrings.olean"
        if not built.exists():
            cls.objdir = Path(tempfile.mkdtemp())
            pkg = cls.objdir / "WitnessedDifference"
            pkg.mkdir()
            for f in (BUILD / "WitnessedDifference").iterdir():
                (pkg / f.name).symlink_to(f)
            out = subprocess.run(["lake", "env", "lean", "-o", str(pkg / "PauliStrings.olean"),
                                  str(DEPENDENCY)], cwd=ROOT, timeout=900,
                                 capture_output=True, text=True, encoding="utf-8")
            if out.returncode != 0:
                raise RuntimeError(out.stdout + out.stderr)
            lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                       capture_output=True, text=True, encoding="utf-8",
                                       timeout=300).stdout.strip()
            cls.env["LEAN_PATH"] = str(cls.objdir) + os.pathsep + lean_path
            # `lake env` would reset LEAN_PATH, so the mirrored path is passed to lean itself
            cls.command = ["lean"]

    @classmethod
    def tearDownClass(cls):
        if cls.objdir is not None:
            shutil.rmtree(cls.objdir, ignore_errors=True)

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        self.assertEqual(self.original.count(NAMESPACE_END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(NAMESPACE_END,
                                                     block + "\n" + NAMESPACE_END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self.original.replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "CarJordanWignerMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(self.command + [str(path)], cwd=ROOT,
                                  timeout=900, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
