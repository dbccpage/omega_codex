"""Statement mutations of TraceNormBloch that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture table so that the
statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. Each copy is
compiled with `lake env lean`, so the module itself need not be a build root (its imports,
ForwardDifferenceCertificates and CycleL1Minimum, are build roots).

The module has five independent sections after a shared header (the Bloch steps, the Pauli
part, the scalar decay, the transport plans and the K_{2,3} gap; the Pauli part reads the
Bloch section). To keep the run short, each mutant is compiled on the header, the sections
the mutated one reads, and the mutated section cut after the mutated declaration. The
unmutated module and the refutations are compiled whole.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no placeholder proof. This shows the mutated statement is false,
  independently of why the mutated proof script stops.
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
SOURCE = ROOT / "lean4/WitnessedDifference/TraceNormBloch.lean"
OUTER = "WitnessedDifference.TraceNormBloch"

# Section titles (prefix of the `/-! ## ...` line) and the earlier sections each one reads.
SECTIONS = ["Rational Bloch vectors", "The Pauli part", "Scalar decay",
            "The commuting dual ball", "The K_{2,3} repair-space gap"]
READS = {"The Pauli part": ["Rational Bloch vectors"]}

KEY_THEOREMS = [
    "rot_dot", "sqDist_step", "sqDist_run", "sqDist_run_le", "rot_fixture_isRot", "blochMat_sq",
    "bloch_sign_certificate", "bernoulli", "decay_le_inv", "decay_below", "plan_pairing",
    "spread_bound", "sum_zero_dual", "nw_fixture", "k23_trace_zero_lower", "k23_no_repair_value",
    "k23_all_hermitian_lower", "k23_all_hermitian_value", "k23_divergence_free_bound",
]

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_rot_dot_drops_orthogonality": (
        "theorem rot_dot {R : Mat3} (h : IsRot R) (u v : Vec3) :",
        "theorem rot_dot {R : Mat3} (u v : Vec3) :",
        "rot_dot", "refute"),
    "M2_step_drops_orthogonality": (
        "theorem sqDist_step {R : Mat3} (h : IsRot R) (p : Q) (r s : Vec3) :",
        "theorem sqDist_step {R : Mat3} (p : Q) (r s : Vec3) :",
        "sqDist_step", "refute"),
    "M3_run_factor_squared_twice": (
        "    sqDist (run L r) (run L s) = contraction L * sqDist r s := by",
        "    sqDist (run L r) (run L s) = contraction L * contraction L * sqDist r s := by",
        "sqDist_run", "refute"),
    "M4_run_le_drops_rate_window": (
        "theorem sqDist_run_le {p : Q} (L : List (Q × RatRot)) (hrate : ∀ x ∈ L, p ≤ x.1 ∧ x.1 ≤ 1)",
        "theorem sqDist_run_le {p : Q} (L : List (Q × RatRot))",
        "sqDist_run_le", "refute"),
    "M5_run_le_one_extra_step": (
        "      ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) L.length * sqDist r s := by",
        "      ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) (L.length + 1) * sqDist r s := by",
        "sqDist_run_le", "refute"),
    "M6_rotation_fixture_cosine_sign": (
        "  | 1, 0 => 24 / 25 | 1, 1 => -7 / 25",
        "  | 1, 0 => 24 / 25 | 1, 1 => 7 / 25",
        "rot_fixture_isRot", "decide"),
    "M7_pauli_square_doubled": (
        "theorem blochMat_sq (v : Vec3) : M2.mul (blochMat v) (blochMat v) = M2.scalar (dot v v) := by",
        "theorem blochMat_sq (v : Vec3) : M2.mul (blochMat v) (blochMat v) = M2.scalar (2 * dot v v) := by",
        "blochMat_sq", "refute"),
    "M8_sign_certificate_drops_nonzero_length": (
        "theorem bloch_sign_certificate (v : Vec3) (q : Q) (hq : q ≠ 0) (hv : dot v v = q * q) :",
        "theorem bloch_sign_certificate (v : Vec3) (q : Q) (hv : dot v v = q * q) :",
        "bloch_sign_certificate", "refute"),
    "M9_sign_certificate_drops_length_equation": (
        "theorem bloch_sign_certificate (v : Vec3) (q : Q) (hq : q ≠ 0) (hv : dot v v = q * q) :",
        "theorem bloch_sign_certificate (v : Vec3) (q : Q) (hq : q ≠ 0) :",
        "bloch_sign_certificate", "refute"),
    "M10_bernoulli_drops_nonnegative_rate": (
        "theorem bernoulli {p : Q} (hp : 0 ≤ p) :",
        "theorem bernoulli {p : Q} :",
        "bernoulli", "refute"),
    "M11_bernoulli_doubled_rate": (
        "    ∀ t : Nat, 1 + p * ForwardDifferenceCertificates.natQ t ≤",
        "    ∀ t : Nat, 1 + 2 * p * ForwardDifferenceCertificates.natQ t ≤",
        "bernoulli", "refute"),
    "M12_decay_le_inv_drops_rate_bound": (
        "theorem decay_le_inv {p : Q} (hp1 : p ≤ 1) :",
        "theorem decay_le_inv {p : Q} :",
        "decay_le_inv", "refute"),
    "M13_decay_below_drops_nonnegative_rate": (
        "theorem decay_below {p δ : Q} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : Nat}",
        "theorem decay_below {p δ : Q} (hp1 : p ≤ 1) {t : Nat}",
        "decay_below", "refute"),
    "M14_decay_below_drops_rate_bound": (
        "theorem decay_below {p δ : Q} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : Nat}",
        "theorem decay_below {p δ : Q} (hp0 : 0 ≤ p) {t : Nat}",
        "decay_below", "refute"),
    "M15_decay_below_drops_depth_condition": (
        "{t : Nat}\n    (ht : 1 ≤ δ * (1 + p * ForwardDifferenceCertificates.natQ t)) :",
        "{t : Nat} :",
        "decay_below", "refute"),
    "M16_plan_pairing_drops_index_range": (
        "    ∀ plan : Plan, (∀ e ∈ plan, e.1 < n ∧ e.2.1 < n) →\n      pairing n m (outflow plan)",
        "    ∀ plan : Plan,\n      pairing n m (outflow plan)",
        "plan_pairing", "refute"),
    "M17_spread_bound_drops_spread": (
        "    (hm : ∀ i j, i < n → j < n → m i - m j ≤ s) : pairing n m x ≤ s * mass plan := by",
        "    : pairing n m x ≤ s * mass plan := by",
        "spread_bound", "refute"),
    "M18_dual_pair_drops_valid_plan": (
        "theorem sum_zero_dual (n : Nat) (x : Nat → Int) (plan : Plan) (hp : ValidPlan n x plan)",
        "theorem sum_zero_dual (n : Nat) (x : Nat → Int) (plan : Plan)",
        "sum_zero_dual", "refute"),
    "M19_dual_pair_drops_plan_mass": (
        "    (hmass : mass plan = sumOver (List.range n) (fun k => pos (x k))) :\n",
        "    :\n",
        "sum_zero_dual", "refute"),
    "M20_north_west_plan_wrong_sink": (
        "def nwPlan : Plan := [(0, 1, 1), (0, 2, 1)]",
        "def nwPlan : Plan := [(0, 1, 1), (0, 3, 1)]",
        "nw_fixture", "decide"),
    "M21_trace_zero_lower_drops_trace_zero": (
        "    (htz : ∀ v, a v 0 + a v 1 + a v 2 = 0) : 12 * K ≤ cost2 K a := by",
        "    : 12 * K ≤ cost2 K a := by",
        "k23_trace_zero_lower", "refute"),
    "M22_trace_zero_lower_thirteen": (
        "    (htz : ∀ v, a v 0 + a v 1 + a v 2 = 0) : 12 * K ≤ cost2 K a := by",
        "    (htz : ∀ v, a v 0 + a v 1 + a v 2 = 0) : 13 * K ≤ cost2 K a := by",
        "k23_trace_zero_lower", "refute"),
    "M23_no_repair_drops_nonnegative_scale": (
        "theorem k23_no_repair_value (K : Int) (hK : 0 ≤ K) :",
        "theorem k23_no_repair_value (K : Int) :",
        "k23_no_repair_value", "refute"),
    "M24_all_hermitian_lower_ten": (
        "theorem k23_all_hermitian_lower (K : Int) (a : Nat → Nat → Int) : 9 * K ≤ cost2 K a := by",
        "theorem k23_all_hermitian_lower (K : Int) (a : Nat → Nat → Int) : 10 * K ≤ cost2 K a := by",
        "k23_all_hermitian_lower", "refute"),
    "M25_all_hermitian_value_drops_nonnegative_scale": (
        "theorem k23_all_hermitian_value (K : Int) (hK : 0 ≤ K) :",
        "theorem k23_all_hermitian_value (K : Int) :",
        "k23_all_hermitian_value", "refute"),
    "M26_divergence_free_drops_box": (
        "    (hbox : ∀ e i, 2 * m e i ≤ L ∧ -(2 * m e i) ≤ L)\n",
        "",
        "k23_divergence_free_bound", "refute"),
    "M27_divergence_free_drops_hub_divergence": (
        "    (hu : ∀ i, m 0 i + m 1 i + m 2 i = 0) :\n",
        "    :\n",
        "k23_divergence_free_bound", "refute"),
    "M28_divergence_free_eight": (
        "(fun i => m k i * dK k i)) ≤ 9 * L := by",
        "(fun i => m k i * dK k i)) ≤ 8 * L := by",
        "k23_divergence_free_bound", "refute"),
}

# Witnesses shared by several refutations, checked with them on the unmutated module.
REFUTATION_PRELUDE = """
def zAxis : Vec3 := fun i => if i.val = 2 then 1 else 0
def fixRot : RatRot := ⟨rotFixture, rot_fixture_isRot⟩

theorem zero_plan_valid : ValidPlan 1 (fun _ => 0) [(0, 0, 1)] :=
  ⟨by decide, by intro k hk; have : k = 0 := by omega
                 subst this; decide⟩

/-- Diagonal `2`, off-diagonal `-1` on the three legs, zero beyond coordinate 2. -/
def hubDual (k i : Nat) : Int := if i < 3 then (if i = k then 2 else -1) else 0

theorem hubDual_hu (i : Nat) : hubDual 0 i + hubDual 1 i + hubDual 2 i = 0 := by
  unfold hubDual
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
    by_cases h3 : i < 3 <;> simp only [h0, h1, h2, h3, ite_true, ite_false] <;> omega
"""

_SIGN_BODY = """
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul q⁻¹ (blochMat v)) = M2.scalar 1 ∧
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)) =
      M2.mul (M2.smul (1 / 2) (blochMat v)) (M2.smul q⁻¹ (blochMat v)) ∧
    M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)) =
      M2.scalar (q * (1 / 2)) ∧
    (M2.trace (M2.mul (M2.smul q⁻¹ (blochMat v)) (M2.smul (1 / 2) (blochMat v)))).re = q) :
    False :="""

_DUAL_BODY = """
    pairing n (fun k => sgn (x k)) x = 2 * mass plan ∧
    pairing n (fun k => sgn (x k)) x = sumOver (List.range n) (fun k => qabs (x k)) ∧
    ∀ (m : Nat → Int) (s : Int), (∀ i j, i < n → j < n → m i - m j ≤ s) →
      pairing n m x ≤ s * mass plan) : False :="""

_K23_SUM = "2 * sumOver [0, 1, 2] (fun k => sumOver [0, 1, 2] (fun i => m k i * dK k i))"

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_rot_dot_drops_orthogonality": """
example (H : ∀ {R : Mat3} (u v : Vec3), dot (mulVec R u) (mulVec R v) = dot u v) : False :=
  absurd (H (R := fun _ _ => 0) (fun _ => 1) (fun _ => 1)) (by decide)
""",
    "M2_step_drops_orthogonality": """
example (H : ∀ {R : Mat3} (p : Q) (r s : Vec3),
    sqDist (step p R r) (step p R s) = (1 - p) * (1 - p) * sqDist r s) : False :=
  absurd (H (R := fun _ _ => 0) 0 (fun _ => 1) (fun _ => 0)) (by decide)
""",
    "M3_run_factor_squared_twice": """
example (H : ∀ (L : List (Q × RatRot)) (r s : Vec3),
    sqDist (run L r) (run L s) = contraction L * contraction L * sqDist r s) : False :=
  absurd (H [(1 / 2, fixRot)] zAxis (fun _ => 0)) (by decide)
""",
    "M4_run_le_drops_rate_window": """
example (H : ∀ {p : Q} (L : List (Q × RatRot)) (r s : Vec3),
    sqDist (run L r) (run L s) ≤
      ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) L.length * sqDist r s) : False :=
  absurd (H (p := 1) [(0, fixRot)] zAxis (fun _ => 0)) (by decide)
""",
    "M5_run_le_one_extra_step": """
example (H : ∀ {p : Q} (L : List (Q × RatRot)), (∀ x ∈ L, p ≤ x.1 ∧ x.1 ≤ 1) → ∀ (r s : Vec3),
    sqDist (run L r) (run L s) ≤
      ForwardDifferenceCertificates.qpow ((1 - p) * (1 - p)) (L.length + 1) * sqDist r s) :
    False :=
  absurd (H (p := 1 / 2) [(1 / 2, fixRot)]
    (by intro x hx; rw [List.mem_singleton] at hx; subst hx; decide) zAxis (fun _ => 0))
    (by decide)
""",
    "M7_pauli_square_doubled": """
example (H : ∀ v : Vec3, M2.mul (blochMat v) (blochMat v) = M2.scalar (2 * dot v v)) : False :=
  absurd (congrArg (fun x : M2 => x.a.re) (H (fun _ => 1))) (by decide)
""",
    "M8_sign_certificate_drops_nonzero_length": """
example (H : ∀ (v : Vec3) (q : Q), dot v v = q * q →""" + _SIGN_BODY + """
  absurd (congrArg (fun x : M2 => x.a.re) (H (fun _ => 0) 0 (by decide)).1) (by decide)
""",
    "M9_sign_certificate_drops_length_equation": """
example (H : ∀ (v : Vec3) (q : Q), q ≠ 0 →""" + _SIGN_BODY + """
  absurd (congrArg (fun x : M2 => x.a.re) (H (fun _ => 0) 1 (by decide)).1) (by decide)
""",
    "M10_bernoulli_drops_nonnegative_rate": """
example (H : ∀ {p : Q} (t : Nat), 1 + p * ForwardDifferenceCertificates.natQ t ≤
    ForwardDifferenceCertificates.qpow (1 + p) t) : False :=
  absurd (H (p := -3) 5) (by decide)
""",
    "M11_bernoulli_doubled_rate": """
example (H : ∀ {p : Q}, 0 ≤ p → ∀ t : Nat, 1 + 2 * p * ForwardDifferenceCertificates.natQ t ≤
    ForwardDifferenceCertificates.qpow (1 + p) t) : False :=
  absurd (H (p := 1) (by decide) 1) (by decide)
""",
    "M12_decay_le_inv_drops_rate_bound": """
example (H : ∀ {p : Q} (t : Nat), ForwardDifferenceCertificates.qpow (1 - p) t *
    (1 + p * ForwardDifferenceCertificates.natQ t) ≤ 1) : False :=
  absurd (H (p := 3) 2) (by decide)
""",
    "M13_decay_below_drops_nonnegative_rate": """
example (H : ∀ {p δ : Q}, p ≤ 1 → ∀ {t : Nat},
    1 ≤ δ * (1 + p * ForwardDifferenceCertificates.natQ t) →
    ForwardDifferenceCertificates.qpow (1 - p) t ≤ δ) : False :=
  absurd (H (p := -1) (δ := -1) (by decide) (t := 2) (by decide)) (by decide)
""",
    "M14_decay_below_drops_rate_bound": """
example (H : ∀ {p δ : Q}, 0 ≤ p → ∀ {t : Nat},
    1 ≤ δ * (1 + p * ForwardDifferenceCertificates.natQ t) →
    ForwardDifferenceCertificates.qpow (1 - p) t ≤ δ) : False :=
  absurd (H (p := 3) (δ := 1) (by decide) (t := 2) (by decide)) (by decide)
""",
    "M15_decay_below_drops_depth_condition": """
example (H : ∀ {p δ : Q}, 0 ≤ p → p ≤ 1 → ∀ {t : Nat},
    ForwardDifferenceCertificates.qpow (1 - p) t ≤ δ) : False :=
  absurd (H (p := 0) (δ := 0) (by decide) (by decide) (t := 0)) (by decide)
""",
    "M16_plan_pairing_drops_index_range": """
example (H : ∀ (n : Nat) (m : Nat → Int) (plan : Plan),
    pairing n m (outflow plan) = planValue m plan) : False :=
  absurd (H 1 (fun k => (k : Int)) [(5, 0, 1)]) (by decide)
""",
    "M17_spread_bound_drops_spread": """
example (H : ∀ (n : Nat) (x m : Nat → Int) (s : Int) (plan : Plan), ValidPlan n x plan →
    pairing n m x ≤ s * mass plan) : False :=
  absurd (H 4 nwX (fun k => if k = 0 then 1 else 0) 0 nwPlan nw_fixture.1) (by decide)
""",
    "M18_dual_pair_drops_valid_plan": """
example (H : ∀ (n : Nat) (x : Nat → Int) (plan : Plan),
    mass plan = sumOver (List.range n) (fun k => pos (x k)) →""" + _DUAL_BODY + """
  absurd (H 1 (fun _ => 1) [(0, 5, 1)] (by decide)).1 (by decide)
""",
    "M19_dual_pair_drops_plan_mass": """
example (H : ∀ (n : Nat) (x : Nat → Int) (plan : Plan), ValidPlan n x plan →""" + _DUAL_BODY + """
  absurd (H 1 (fun _ => 0) [(0, 0, 1)] zero_plan_valid).1 (by decide)
""",
    "M21_trace_zero_lower_drops_trace_zero": """
example (H : ∀ (K : Int) (a : Nat → Nat → Int), 12 * K ≤ cost2 K a) : False :=
  absurd (H 1 (hermRepair 1)) (by decide)
""",
    "M22_trace_zero_lower_thirteen": """
example (H : ∀ (K : Int) (a : Nat → Nat → Int), (∀ v, a v 0 + a v 1 + a v 2 = 0) →
    13 * K ≤ cost2 K a) : False :=
  absurd (H 1 (fun _ _ => 0) (fun _ => rfl)) (by decide)
""",
    "M23_no_repair_drops_nonnegative_scale": """
example (H : ∀ K : Int, cost2 K (fun _ _ => 0) = 12 * K) : False :=
  absurd (H (-1)) (by decide)
""",
    "M24_all_hermitian_lower_ten": """
example (H : ∀ (K : Int) (a : Nat → Nat → Int), 10 * K ≤ cost2 K a) : False :=
  absurd (H 1 (hermRepair 1)) (by decide)
""",
    "M25_all_hermitian_value_drops_nonnegative_scale": """
example (H : ∀ K : Int, cost2 K (hermRepair K) = 9 * K) : False :=
  absurd (H (-1)) (by decide)
""",
    "M26_divergence_free_drops_box": """
example (H : ∀ (L : Int) (m : Nat → Nat → Int), (∀ i, m 0 i + m 1 i + m 2 i = 0) →
    """ + _K23_SUM + """ ≤ 9 * L) : False :=
  absurd (H 1 hubDual hubDual_hu) (by decide)
""",
    "M27_divergence_free_drops_hub_divergence": """
example (H : ∀ (L : Int) (m : Nat → Nat → Int), (∀ e i, 2 * m e i ≤ L ∧ -(2 * m e i) ≤ L) →
    """ + _K23_SUM + """ ≤ 9 * L) : False :=
  absurd (H 2 (fun k i => if i = k then 1 else -1)
    (fun e i => by by_cases h : i = e <;> simp only [h, ite_true, ite_false] <;> omega))
    (by decide)
""",
    "M28_divergence_free_eight": """
example (H : ∀ (L : Int) (m : Nat → Nat → Int), (∀ e i, 2 * m e i ≤ L ∧ -(2 * m e i) ≤ L) →
    (∀ i, m 0 i + m 1 i + m 2 i = 0) → """ + _K23_SUM + """ ≤ 8 * L) : False :=
  absurd (H 4 hubDual (fun e i => by
    unfold hubDual; by_cases h3 : i < 3 <;> by_cases h : i = e <;>
      simp only [h, h3, ite_true, ite_false] <;> omega) hubDual_hu)
    (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
SECTION_START = "/-! ## "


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


def split_sections(text):
    """(header, {title: section text}) with the trailing `end` removed from the last section."""
    marker = "end " + OUTER
    body = text[:text.rindex(marker)]
    parts = body.split("\n" + SECTION_START)
    head, rest = parts[0], parts[1:]
    # sections not listed (the order helpers) stay in the header
    sections = {}
    for part in rest:
        title = next((t for t in SECTIONS if part.startswith(t)), None)
        if title is None:
            head += "\n" + SECTION_START + part
        else:
            sections[title] = SECTION_START + part
    return head, sections


def mutant_copy(text, old, new, decl):
    """Header + the sections the mutated one reads + the mutated section, cut after the
    declaration where the first error must land (the mutated one, or the fixture theorem
    that reads a mutated table)."""
    head, sections = split_sections(text)
    owner = next(t for t, s in sections.items() if old in s)
    lines = sections[owner].replace(old, new, 1).splitlines()
    start = next(i for i, line in enumerate(lines)
                 if (m := DECL_START.match(line)) and m.group(1) == decl)
    stop = next((i for i in range(start + 1, len(lines))
                 if DECL_START.match(lines[i]) or lines[i].startswith(("/--", "/-!"))), len(lines))
    parts = [head] + [sections[t] for t in READS.get(owner, [])] + ["\n".join(lines[:stop])]
    return "\n".join(parts) + "\n\nend " + OUTER + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TraceNormBlochMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_sections_partition_the_module(self):
        head, sections = split_sections(self.original)
        self.assertEqual(list(sections), SECTIONS)
        rebuilt = head + "".join("\n" + s for s in sections.values())
        self.assertEqual(rebuilt + "end " + OUTER + "\n", self.original)

    def test_every_key_theorem_is_mutated(self):
        decls = {decl for (_o, _n, decl, _k) in MUTATIONS.values()}
        for name in KEY_THEOREMS:
            self.assertIn(name, decls, name)
            self.assertRegex(self.original, r"\ntheorem " + name + r"\b")

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_original_and_refutations_compile(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        marker = "end " + OUTER
        self.assertEqual(self.original.count(marker), 1)
        block = REFUTATION_PRELUDE + "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: mutant_copy(self.original, old, new, decl)
                 for label, (old, new, decl, _kind) in MUTATIONS.items()}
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
            path = tmp / "TraceNormBlochMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
