"""Statement mutations of PauliStrings that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests. The module has no imports; each copy is
compiled with `lake env lean`, so the module itself need not be a build root.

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
SOURCE = ROOT / "lean4/WitnessedDifference/PauliStrings.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_y_phase_wrong": (
        "theorem y_eq_i_x_z : ofWord [.Y] = smul 1 (mul (ofWord [.X]) (ofWord [.Z])) := by decide",
        "theorem y_eq_i_x_z : ofWord [.Y] = smul 3 (mul (ofWord [.X]) (ofWord [.Z])) := by decide",
        "y_eq_i_x_z", "decide"),
    "M2_yx_phase_wrong": (
        "    mul (ofWord [.Y]) (ofWord [.X]) = smul 3 (ofWord [.Z]) := by decide",
        "    mul (ofWord [.Y]) (ofWord [.X]) = smul 1 (ofWord [.Z]) := by decide",
        "single_qubit_table", "decide"),
    "M3_swap_sign_inverted": (
        "    mul b a = if symp a b then neg (mul a b) else mul a b := by",
        "    mul b a = if symp a b then mul a b else neg (mul a b) := by",
        "mul_swap", "refute"),
    "M4_act_order_reversed": (
        "    act (mul a b) m = act a (act b m) := by",
        "    act (mul a b) m = act b (act a m) := by",
        "act_mul", "refute"),
    "M5_act_mul_drops_state_length": (
        "    (m : Fin 4 × List Bool) (hm : m.2.length = n) :\n    act (mul a b) m",
        "    (m : Fin 4 × List Bool) :\n    act (mul a b) m",
        "act_mul", "refute"),
    "M6_faithful_drops_size": (
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)",
        "theorem act_faithful (n : Nat) (a b : Pauli) (hb : Sized n b)",
        "act_faithful", "refute"),
    "M7_every_square_is_identity": (
        "    mul a a = if herm a then ident n else neg (ident n) := by",
        "    mul a a = ident n := by",
        "mul_self", "refute"),
    "M8_adjoint_iff_flipped": (
        "theorem adj_eq_self_iff (a : Pauli) : adj a = a ↔ herm a = true := by",
        "theorem adj_eq_self_iff (a : Pauli) : adj a = a ↔ herm a = false := by",
        "adj_eq_self_iff", "refute"),
    "M9_symp_not_additive": (
        "    symp a (mul b c) = (symp a b ^^ symp a c) := by",
        "    symp a (mul b c) = (symp a b && symp a c) := by",
        "symp_mul_right", "refute"),
    "M10_iz_hermitian": (
        "    herm (smul 1 (ofWord [.Z])) = false := by decide",
        "    herm (smul 1 (ofWord [.Z])) = true := by decide",
        "single_qubit_hermitian", "decide"),
    "M11_y_matrix_entry": (
        "    act (ofWord [.Y]) (0, [true]) = (3, [false]) := by decide",
        "    act (ofWord [.Y]) (0, [true]) = (1, [false]) := by decide",
        "y_matrix", "decide"),
    "M12_string_is_own_negative": (
        "theorem anticommute_ne (a : Pauli) : a ≠ neg a := by",
        "theorem anticommute_ne (a : Pauli) : a = neg a := by",
        "anticommute_ne", "refute"),
    "M13_assoc_drops_first_size": (
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (hb : Sized n b)\n",
        "mul_assoc", "refute"),
    "M14_assoc_drops_middle_size": (
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a)\n",
        "mul_assoc", "refute"),
    "M15_assoc_drops_last_size": (
        "    (hc : Sized n c) : mul (mul a b) c = mul a (mul b c) := by",
        "    : mul (mul a b) c = mul a (mul b c) := by",
        "mul_assoc", "refute"),
    "M16_left_identity_drops_size": (
        "theorem mul_ident_left (n : Nat) (a : Pauli) (ha : Sized n a) : mul (ident n) a = a := by",
        "theorem mul_ident_left (n : Nat) (a : Pauli) : mul (ident n) a = a := by",
        "mul_ident_left", "refute"),
    "M17_right_identity_drops_size": (
        "theorem mul_ident_right (n : Nat) (a : Pauli) (ha : Sized n a) : mul a (ident n) = a := by",
        "theorem mul_ident_right (n : Nat) (a : Pauli) : mul a (ident n) = a := by",
        "mul_ident_right", "refute"),
    "M18_symp_left_not_additive": (
        "    symp (mul a b) c = (symp a c ^^ symp b c) := by",
        "    symp (mul a b) c = (symp a c && symp b c) := by",
        "symp_mul_left", "refute"),
    "M19_commute_when_symp_true": (
        "theorem commute_of_symp_false {a b : Pauli} (h : symp a b = false) : mul b a = mul a b := by",
        "theorem commute_of_symp_false {a b : Pauli} (h : symp a b = true) : mul b a = mul a b := by",
        "commute_of_symp_false", "refute"),
    "M20_faithful_drops_second_size": (
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a)\n",
        "act_faithful", "refute"),
    "M21_pinned_product_phase": (
        "    mul (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = ⟨3, [true, true], [true, false]⟩ ∧",
        "    mul (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = ⟨1, [true, true], [true, false]⟩ ∧",
        "carrier_fixtures", "decide"),
    "M22_negative_acts_as_i": (
        "    act (neg a) m = ((act a m).1 + 2, (act a m).2) := by",
        "    act (neg a) m = ((act a m).1 + 1, (act a m).2) := by",
        "act_neg", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M3_swap_sign_inverted": """
example (H : ∀ a b : Pauli, mul b a = if symp a b then mul a b else neg (mul a b)) : False := by
  have := H (ofWord [.X]) (ofWord [.Z])
  exact absurd this (by decide)
""",
    "M4_act_order_reversed": """
example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)
    (m : Fin 4 × List Bool) (hm : m.2.length = n), act (mul a b) m = act b (act a m)) :
    False := by
  have := H 1 (ofWord [.X]) (ofWord [.Z]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (0, [false]) rfl
  exact absurd this (by decide)
""",
    "M5_act_mul_drops_state_length": """
example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)
    (m : Fin 4 × List Bool), act (mul a b) m = act a (act b m)) : False := by
  have := H 1 (ofWord [.Z]) (ofWord [.X]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (0, [])
  exact absurd this (by decide)
""",
    "M6_faithful_drops_size": """
example (H : ∀ (n : Nat) (a b : Pauli) (hb : Sized n b),
    (∀ m : Fin 4 × List Bool, m.2.length = n → act a m = act b m) → a = b) : False := by
  have := H 1 ⟨0, [false, true], [false]⟩ ⟨0, [false], [false]⟩ ⟨rfl, rfl⟩ (by
    intro m hm
    obtain ⟨q, c⟩ := m
    match c, hm with
    | [b], _ => cases b <;> rfl)
  exact absurd this (by decide)
""",
    "M7_every_square_is_identity": """
example (H : ∀ (n : Nat) (a : Pauli) (ha : Sized n a), mul a a = ident n) : False := by
  have := H 1 (smul 1 (ofWord [.Z])) ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M8_adjoint_iff_flipped": """
example (H : ∀ a : Pauli, adj a = a ↔ herm a = false) : False := by
  have := (H (ofWord [.X])).1 (by decide)
  exact absurd this (by decide)
""",
    "M9_symp_not_additive": """
example (H : ∀ (n : Nat) (a b c : Pauli) (hb : Sized n b) (hc : Sized n c),
    symp a (mul b c) = (symp a b && symp a c)) : False := by
  have := H 1 (ofWord [.X]) (ofWord [.Z]) (ofWord [.I]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M12_string_is_own_negative": """
example (H : ∀ a : Pauli, a = neg a) : False := by
  have := H (ident 0)
  exact absurd this (by decide)
""",
    "M13_assoc_drops_first_size": """
example (H : ∀ (n : Nat) (a b c : Pauli) (hb : Sized n b) (hc : Sized n c),
    mul (mul a b) c = mul a (mul b c)) : False := by
  have := H 1 ⟨0, [false], []⟩ ⟨0, [false], [true]⟩ ⟨0, [true], [false]⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M14_assoc_drops_middle_size": """
example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hc : Sized n c),
    mul (mul a b) c = mul a (mul b c)) : False := by
  have := H 1 ⟨0, [false], [true]⟩ ⟨0, [true], []⟩ ⟨0, [true], [false]⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M15_assoc_drops_last_size": """
example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b),
    mul (mul a b) c = mul a (mul b c)) : False := by
  have := H 1 ⟨0, [false], [true]⟩ ⟨0, [true], [false]⟩ ⟨0, [], []⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M16_left_identity_drops_size": """
example (H : ∀ (n : Nat) (a : Pauli), mul (ident n) a = a) : False := by
  have := H 0 ⟨0, [true], []⟩
  exact absurd this (by decide)
""",
    "M17_right_identity_drops_size": """
example (H : ∀ (n : Nat) (a : Pauli), mul a (ident n) = a) : False := by
  have := H 0 ⟨0, [true], []⟩
  exact absurd this (by decide)
""",
    "M18_symp_left_not_additive": """
example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b),
    symp (mul a b) c = (symp a c && symp b c)) : False := by
  have := H 1 (ofWord [.X]) (ofWord [.I]) (ofWord [.Z]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact absurd this (by decide)
""",
    "M19_commute_when_symp_true": """
example (H : ∀ {a b : Pauli}, symp a b = true → mul b a = mul a b) : False := by
  have := @H (ofWord [.X]) (ofWord [.Z]) (by decide)
  exact absurd this (by decide)
""",
    "M20_faithful_drops_second_size": """
example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a),
    (∀ m : Fin 4 × List Bool, m.2.length = n → act a m = act b m) → a = b) : False := by
  have := H 1 ⟨0, [false], [false]⟩ ⟨0, [false, true], [false]⟩ ⟨rfl, rfl⟩ (by
    intro m hm
    obtain ⟨q, c⟩ := m
    match c, hm with
    | [b], _ => cases b <;> rfl)
  exact absurd this (by decide)
""",
    "M22_negative_acts_as_i": """
example (H : ∀ (a : Pauli) (m : Fin 4 × List Bool),
    act (neg a) m = ((act a m).1 + 1, (act a m).2)) : False := by
  have := H (ident 0) (0, [])
  exact absurd this (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
NAMESPACE_END = "end WitnessedDifference.PauliStrings"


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
class PauliStringsMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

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
            path = tmp / "PauliStringsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
