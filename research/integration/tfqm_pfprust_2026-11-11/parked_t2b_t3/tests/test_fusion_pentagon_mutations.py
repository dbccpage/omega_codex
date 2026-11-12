"""Statement mutations of FusionPentagon that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports FiniteHermitianization; each copy is compiled with `lake env lean`,
so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.
To keep the run short, each mutant is compiled on a copy cut after the mutated
declaration (open sections are closed); later declarations cannot change where the
first error lands.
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
SOURCE = ROOT / "lean4/WitnessedDifference/FusionPentagon.lean"
NAMESPACE_END = "end WitnessedDifference.FusionPentagon"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_ising_entry_doubled": (
        "  | 1, 1, 2 => 1\n",
        "  | 1, 1, 2 => 2\n",
        "ising_laws", "decide"),
    "M2_fibonacci_tau_square_doubled": (
        "  | _, _, _ => 1\n",
        "  | _, _, _ => 2\n",
        "fibonacci_laws", "decide"),
    "M3_unit_mutant_accepted": (
        "theorem ising_unit_mutant : ¬ UnitLaw isingUnitMutant",
        "theorem ising_unit_mutant : UnitLaw isingUnitMutant",
        "ising_unit_mutant", "decide"),
    "M4_assoc_counts_swapped": (
        "isingAssocMutant e 2 0) = 1 ∧",
        "isingAssocMutant e 2 0) = 0 ∧",
        "ising_assoc_mutant", "decide"),
    "M5_doubled_has_dual": (
        "AssocLaw doubledTable ∧ ∀ dual, ¬ DualLaw doubledTable dual := by",
        "AssocLaw doubledTable ∧ DualLaw doubledTable id := by",
        "doubled_no_dual", "refute"),
    "M6_sigma_odd_count_doubled": (
        "paths isingTable 1 (2 * m + 1) 0 = 0 ∧ paths isingTable 1 (2 * m + 1) 1 = 2 ^ m ∧",
        "paths isingTable 1 (2 * m + 1) 0 = 0 ∧ paths isingTable 1 (2 * m + 1) 1 = 2 ^ (m + 1) ∧",
        "ising_sigma_paths", "refute"),
    "M7_census_rhs_degree_one": (
        "rExp 1 1 1 1 0 0 1 1 0 = [2] := by decide",
        "rExp 1 1 1 1 0 0 1 1 0 = [1] := by decide",
        "z2_monomial_census", "decide"),
    "M8_census_other_tuple": (
        "(a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0)) ∧",
        "(a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 0, 1)) ∧",
        "z2_monomial_census", "decide"),
    "M9_pentagon_iff_omega_one": (
        "(ω : Int) : Pentagon (z2F ω) ↔ ω * ω = 1 :=",
        "(ω : Int) : Pentagon (z2F ω) ↔ ω = 1 :=",
        "z2_pentagon_iff_int", "refute"),
    "M10_defect_rhs_linear": (
        "pentR (z2F ω) 1 1 1 1 0 0 1 1 0 = ω * ω := by",
        "pentR (z2F ω) 1 1 1 1 0 0 1 1 0 = ω := by",
        "z2_defect_sides_int", "refute"),
    "M11_omega_three_rhs": (
        "pentR (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 9 :=",
        "pentR (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 3 :=",
        "z2_omega_three_defect", "refute"),
    "M12_solutions_q_drop_semion": (
        "Pentagon (z2F ω) ↔ ω = 1 ∨ ω = -1 := by\n  rw [z2_pentagon_iff_q",
        "Pentagon (z2F ω) ↔ ω = 1 := by\n  rw [z2_pentagon_iff_q",
        "z2_pentagon_solutions_q", "refute"),
    "M13_undo_drops_ha": (
        "theorem gauge_undo {a b c d : Q} (ha : a ≠ 0) (hb : b ≠ 0)",
        "theorem gauge_undo {a b c d : Q} (hb : b ≠ 0)",
        "gauge_undo", "refute"),
    "M14_composition_sum": (
        "= gaugeFactor a b c d * gaugeFactor e f g h := by",
        "= gaugeFactor a b c d + gaugeFactor e f g h := by",
        "gauge_composition", "refute"),
    "M15_transport_drops_h10": (
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) :",
        "pentagon_transport", "refute"),
    "M16_product_drops_ha": (
        "theorem dimension_product_transport {a b l r : Q} (ha : a ≠ 0) (hb : b ≠ 0)",
        "theorem dimension_product_transport {a b l r : Q} (hb : b ≠ 0)",
        "dimension_product_transport", "refute"),
    "M17_gauge_iff_drops_hu": (
        "theorem pentagon_gauge_iff (u : Fin n → Fin n → Fin n → Q) (hu : ∀ x y z, u x y z ≠ 0)\n",
        "theorem pentagon_gauge_iff (u : Fin n → Fin n → Fin n → Q)\n",
        "pentagon_gauge_iff", "refute"),
    "M18_normalized_drops_hnorm": (
        "(ω : Q)\n    (hnorm : gaugeF u (z2F ω) 1 0 1 0 1 1 = 1) :\n    gaugeF u (z2F ω) 1 1 1 1 0 0 = ω := by",
        "(ω : Q) :\n    gaugeF u (z2F ω) 1 1 1 1 0 0 = ω := by",
        "z2_normalized_gauge_keeps_omega", "refute"),
    "M19_associators_equal": (
        "gaugeF u (z2F (1 : Q)) ≠ z2F (-1 : Q) := by",
        "gaugeF u (z2F (1 : Q)) ≠ z2F (1 : Q) := by",
        "z2_two_associators_distinct", "refute"),
    "M20_invariant_product_drops_h101": (
        "(h011 : u 0 1 1 ≠ 0) (h101 : u 1 0 1 ≠ 0) (ω : Q) :",
        "(h011 : u 0 1 1 ≠ 0) (ω : Q) :",
        "z2_gauge_invariant_product", "refute"),
    "M21_pentagon_iff_q_omega_one": (
        "(ω : Q) : Pentagon (z2F ω) ↔ ω * ω = 1 :=",
        "(ω : Q) : Pentagon (z2F ω) ↔ ω = 1 :=",
        "z2_pentagon_iff_q", "refute"),
    "M22_defect_iff_other_tuple": (
        "(a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0) ∧ ω * ω ≠ 1 := by",
        "(a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 0, 1) ∧ ω * ω ≠ 1 := by",
        "z2_defect_iff_int", "refute"),
    "M23_gauge_pentL_factor_dropped": (
        "pentL (gaugeF u F) a b c d e f g k l = pentFactor u a b c d e f g k l * pentL F a b c d e f g k l := by",
        "pentL (gaugeF u F) a b c d e f g k l = pentL F a b c d e f g k l := by",
        "gauge_pentL", "refute"),
    "M24_gauge_pentR_factor_dropped": (
        "pentR (gaugeF u F) a b c d e f g k l = pentFactor u a b c d e f g k l * pentR F a b c d e f g k l := by",
        "pentR (gaugeF u F) a b c d e f g k l = pentR F a b c d e f g k l := by",
        "gauge_pentR", "refute"),
    "M25_comm_mutant_accepted": (
        "theorem ising_comm_mutant : UnitLaw isingCommMutant ∧ ¬ CommLaw isingCommMutant := by decide",
        "theorem ising_comm_mutant : UnitLaw isingCommMutant ∧ CommLaw isingCommMutant := by decide",
        "ising_comm_mutant", "decide"),
    "M26_transport_drops_h7": (
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "(h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "pentagon_transport", "refute"),
    "M27_transport_drops_h8": (
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "(h7 : u7 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "pentagon_transport", "refute"),
    "M28_transport_drops_h9": (
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :",
        "(h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h10 : u10 ≠ 0) :",
        "pentagon_transport", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M5_doubled_has_dual": """
example (H : UnitLaw doubledTable ∧ CommLaw doubledTable ∧ AssocLaw doubledTable ∧
    DualLaw doubledTable id) : False := by
  have h := (H.2.2.2 1).1
  exact absurd h (by decide)
""",
    "M6_sigma_odd_count_doubled": """
example (H : ∀ m : Nat,
    (paths isingTable 1 (2 * m + 1) 0 = 0 ∧ paths isingTable 1 (2 * m + 1) 1 = 2 ^ (m + 1) ∧
      paths isingTable 1 (2 * m + 1) 2 = 0) ∧
    (paths isingTable 1 (2 * m + 2) 0 = 2 ^ m ∧ paths isingTable 1 (2 * m + 2) 1 = 0 ∧
      paths isingTable 1 (2 * m + 2) 2 = 2 ^ m)) : False := by
  have h := (H 0).1.2.1
  exact absurd h (by decide)
""",
    "M9_pentagon_iff_omega_one": """
example (H : ∀ ω : Int, Pentagon (z2F ω) ↔ ω = 1) : False := by
  have h := (H (-1)).1 ((z2_pentagon_iff_int (-1)).2 (by decide))
  exact absurd h (by decide)
""",
    "M10_defect_rhs_linear": """
example (H : ∀ ω : Int,
    pentL (z2F ω) 1 1 1 1 0 0 1 1 0 = 1 ∧ pentR (z2F ω) 1 1 1 1 0 0 1 1 0 = ω) : False := by
  have h := (H 2).2
  rw [(z2_defect_sides_int 2).2] at h
  exact absurd h (by decide)
""",
    "M11_omega_three_rhs": """
example (H : ¬ PentagonAt (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 ∧
    pentL (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 1 ∧ pentR (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 3) :
    False := by
  have h := H.2.2
  rw [(z2_defect_sides_int 3).2] at h
  exact absurd h (by decide)
""",
    "M12_solutions_q_drop_semion": """
example (H : ∀ ω : Q, Pentagon (z2F ω) ↔ ω = 1) : False := by
  have h := (H (-1)).1 ((z2_pentagon_solutions_q (-1)).2 (Or.inr rfl))
  exact absurd h (by decide)
""",
    "M13_undo_drops_ha": """
example (H : ∀ {a b c d : Q} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (x : Q),
    gaugeFactor c d a b * (gaugeFactor a b c d * x) = x) : False := by
  have h := @H 0 1 1 1 (by decide) (by decide) (by decide) 1
  exact absurd h (by decide)
""",
    "M14_composition_sum": """
example (H : ∀ a b c d e f g h : Q,
    gaugeFactor (a * e) (b * f) (c * g) (d * h) = gaugeFactor a b c d + gaugeFactor e f g h) :
    False := by
  have h := H 1 1 1 1 1 1 1 1
  exact absurd h (by decide)
""",
    "M15_transport_drops_h10": """
example (H : ∀ u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Q,
    u7 ≠ 0 → u8 ≠ 0 → u9 ≠ 0 →
    gaugeFactor u2 u3 u4 u10 * gaugeFactor u1 u10 u5 u6 =
      gaugeFactor u1 u2 u7 u9 * gaugeFactor u9 u3 u8 u6 * gaugeFactor u7 u8 u4 u5) : False := by
  have h := H 1 1 1 1 1 1 1 1 1 0 (by decide) (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M16_product_drops_ha": """
example (H : ∀ {a b l r : Q} (hb : b ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0) (x y : Q),
    (gaugeFactor a l b l * x) * (gaugeFactor b r a r * y) = x * y) : False := by
  have h := @H 0 1 1 1 (by decide) (by decide) (by decide) 1 1
  exact absurd h (by decide)
""",
    "M17_gauge_iff_drops_hu": """
example (H : ∀ {n : Nat} (u : Fin n → Fin n → Fin n → Q) (F : FData Q n),
    Pentagon (gaugeF u F) ↔ Pentagon F) : False := by
  have hz : Pentagon (gaugeF (fun _ _ _ => (0 : Q)) (z2F (2 : Q))) := by
    intro a b c d e f g k l
    simp [PentagonAt, pentL, pentR, gaugeF, gaugeFactor, finSum, Q.zero_mul, Q.mul_zero,
      Q.add_zero]
  have h := (z2_pentagon_iff_q 2).1 ((H _ _).1 hz)
  exact absurd h (by decide)
""",
    "M18_normalized_drops_hnorm": """
example (H : ∀ (u : Fin 2 → Fin 2 → Fin 2 → Q) (ω : Q),
    gaugeF u (z2F ω) 1 1 1 1 0 0 = ω) : False := by
  have h := H (fun a b c => if a = 1 ∧ b = 0 ∧ c = 1 then (2 : Q) else 1) 1
  exact absurd h (by decide)
""",
    "M19_associators_equal": """
example (H : ∀ (u : Fin 2 → Fin 2 → Fin 2 → Q), gaugeF u (z2F (1 : Q)) ≠ z2F (1 : Q)) :
    False := by
  apply H (fun _ _ _ => 1)
  funext a b c d e f
  show gaugeFactor 1 1 1 1 * z2F (1 : Q) a b c d e f = z2F (1 : Q) a b c d e f
  have h1 : gaugeFactor 1 1 1 1 = 1 := by decide
  rw [h1, Q.one_mul]
""",
    "M20_invariant_product_drops_h101": """
example (H : ∀ (u : Fin 2 → Fin 2 → Fin 2 → Q) (h110 : u 1 1 0 ≠ 0) (h011 : u 0 1 1 ≠ 0)
    (ω : Q), gaugeF u (z2F ω) 1 1 1 1 0 0 * gaugeF u (z2F ω) 1 0 1 0 1 1 = ω) : False := by
  have h := H (fun a b c => if a = 1 ∧ b = 0 ∧ c = 1 then (0 : Q) else 1) (by decide)
    (by decide) 1
  exact absurd h (by decide)
""",
    "M21_pentagon_iff_q_omega_one": """
example (H : ∀ ω : Q, Pentagon (z2F ω) ↔ ω = 1) : False := by
  have h := (H (-1)).1 ((z2_pentagon_iff_q (-1)).2 (by decide))
  exact absurd h (by decide)
""",
    "M22_defect_iff_other_tuple": """
example (H : ∀ (ω : Int) (a b c d e f g k l : Fin 2), ¬ PentagonAt (z2F ω) a b c d e f g k l ↔
    (a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 0, 1) ∧ ω * ω ≠ 1) : False := by
  have h := ((H 2 1 1 1 1 0 0 1 1 0).1
    ((z2_defect_iff_int 2 1 1 1 1 0 0 1 1 0).2 ⟨rfl, by decide⟩)).1
  exact absurd h (by decide)
""",
    "M23_gauge_pentL_factor_dropped": """
example (H : ∀ {n : Nat} (u : Fin n → Fin n → Fin n → Q) (F : FData Q n) (a b c d e f g k l : Fin n),
    pentL (gaugeF u F) a b c d e f g k l = pentL F a b c d e f g k l) : False := by
  have h := H (fun a b c => if a = 1 ∧ b = 0 ∧ c = 1 then (2 : Q) else 1) (z2F (1 : Q))
    1 1 1 1 0 0 1 1 0
  exact absurd h (by decide)
""",
    "M24_gauge_pentR_factor_dropped": """
example (H : ∀ {n : Nat} (u : Fin n → Fin n → Fin n → Q) (_ : ∀ x y z, u x y z ≠ 0)
    (F : FData Q n) (a b c d e f g k l : Fin n),
    pentR (gaugeF u F) a b c d e f g k l = pentR F a b c d e f g k l) : False := by
  have h := H (fun a b c => if a = 1 ∧ b = 0 ∧ c = 1 then (2 : Q) else 1) (by decide)
    (z2F (1 : Q)) 1 1 1 1 0 0 1 1 0
  exact absurd h (by decide)
""",
    "M26_transport_drops_h7": """
example (H : ∀ u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Q,
    u8 ≠ 0 → u9 ≠ 0 → u10 ≠ 0 →
    gaugeFactor u2 u3 u4 u10 * gaugeFactor u1 u10 u5 u6 =
      gaugeFactor u1 u2 u7 u9 * gaugeFactor u9 u3 u8 u6 * gaugeFactor u7 u8 u4 u5) : False := by
  have h := H 1 1 1 1 1 1 0 1 1 1 (by decide) (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M27_transport_drops_h8": """
example (H : ∀ u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Q,
    u7 ≠ 0 → u9 ≠ 0 → u10 ≠ 0 →
    gaugeFactor u2 u3 u4 u10 * gaugeFactor u1 u10 u5 u6 =
      gaugeFactor u1 u2 u7 u9 * gaugeFactor u9 u3 u8 u6 * gaugeFactor u7 u8 u4 u5) : False := by
  have h := H 1 1 1 1 1 1 1 0 1 1 (by decide) (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M28_transport_drops_h9": """
example (H : ∀ u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Q,
    u7 ≠ 0 → u8 ≠ 0 → u10 ≠ 0 →
    gaugeFactor u2 u3 u4 u10 * gaugeFactor u1 u10 u5 u6 =
      gaugeFactor u1 u2 u7 u9 * gaugeFactor u9 u3 u8 u6 * gaugeFactor u7 u8 u4 u5) : False := by
  have h := H 1 1 1 1 1 1 1 1 0 1 (by decide) (by decide) (by decide)
  exact absurd h (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
TOP_LEVEL = re.compile(r"^(?:/--|/-!|theorem |def |abbrev |example |instance |section|end |variable )")
SECTION_OPEN = re.compile(r"^section(?:\s+(\S+))?\s*$")
SECTION_END = re.compile(r"^end(?:\s+(\S+))?\s*$")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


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


def cut_after(text, decl):
    """The module up to the end of declaration `decl`, with open sections closed."""
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines)
                 if DECL_START.match(line) and DECL_START.match(line).group(1) == decl)
    stop = next((j for j in range(start + 1, len(lines)) if TOP_LEVEL.match(lines[j])),
                len(lines))
    kept = lines[:stop]
    opened = []
    for line in kept:
        m = SECTION_OPEN.match(line)
        if m:
            opened.append(m.group(1) or "")
            continue
        m = SECTION_END.match(line)
        if m and opened and (m.group(1) or "") == opened[-1]:
            opened.pop()
    closing = [("end " + name).rstrip() for name in reversed(opened)]
    return "\n".join(kept + closing + [NAMESPACE_END]) + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FusionPentagonMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    _with_refutations = None

    def _refutation_run(self):
        # One compile serves both tests: appended examples cannot repair an error above them.
        cls = type(self)
        if cls._with_refutations is None:
            block = "\n".join(REFUTATIONS.values())
            cls._with_refutations = self._compile(
                self.original.replace(NAMESPACE_END, block + "\n" + NAMESPACE_END, 1))
        return cls._with_refutations

    def test_original_compiles(self):
        result = self._refutation_run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        self.assertEqual(self.original.count(NAMESPACE_END), 1)
        result = self._refutation_run()
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: cut_after(self.original.replace(old, new, 1), decl)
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

    def test_cut_copies_of_the_original_compile(self):
        # The cut itself must not introduce an error: the unmutated module, cut inside an
        # open section and after a closed one, compiles.
        for decl in ("z2_pentagon_iff_int", "pentagon_gauge_iff"):
            with self.subTest(decl=decl):
                result = self._compile(cut_after(self.original, decl))
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "FusionPentagonMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
