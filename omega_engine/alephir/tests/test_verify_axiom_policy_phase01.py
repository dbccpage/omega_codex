"""Phase 01 (TARGET 001, defect D2): transitive axiom and trust policy.

AuthorityEffect: None.

Live ``verify_pairs`` runs against synthetic modules compiled to .olean.
Kernel acceptance (``statement_evidence = kernel-checked-statement``) is kept
apart from acceptance under the standard mathematical policy
(``propext``, ``Quot.sound``, ``Classical.choice``): a proof outside the
policy is recorded with its axioms and is never ``edge_promoted``.

Unauthorized axioms appear only in the isolated negative-control fixtures
below (``BadBase``/``BadChain``), never in production mathematics.

Run:  python3 -m unittest tests.test_verify_axiom_policy_phase01 -v
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure.verify_common import (  # noqa: E402
    STANDARD_AXIOM_POLICY, CandidatePair, CheckSpec, LeanEnv)
from aleph_ir.infrastructure.verify_replay import (  # noqa: E402
    _parse_axioms, unauthorized_axioms, verify_pairs)

GOOD = """
namespace A
def S (n : Nat) : Prop := n = 0
abbrev Dec : Prop := 2 + 2 = 4
end A
namespace B
def T (n : Nat) : Prop := 0 = n
abbrev Dec : Prop := 4 = 2 + 2
end B
"""

BAD_BASE = """
import Good
axiom Bad.iffAx : ∀ x, A.S x ↔ B.T x
theorem Bad.sorried : ∀ x, A.S x ↔ B.T x := sorry
"""

BAD_CHAIN = """
import BadBase
theorem Bad.h1 : ∀ x, A.S x ↔ B.T x := Bad.iffAx
theorem Bad.h2 : ∀ x, A.S x ↔ B.T x := Bad.h1
theorem Bad.h3 : ∀ x, A.S x ↔ B.T x := fun x => Bad.h2 x
"""

STMT = "∀ x, A.S x ↔ B.T x"


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


def iff(proof, stmt=STMT):
    return CheckSpec(kind="iff", statement=stmt, proof_term=proof)


class TestAxiomPolicyUnits(unittest.TestCase):
    def test_policy_is_exactly_the_standard_three(self):
        self.assertEqual(STANDARD_AXIOM_POLICY,
                         frozenset({"propext", "Quot.sound",
                                    "Classical.choice"}))

    def test_unauthorized_axioms(self):
        self.assertEqual(unauthorized_axioms(["propext", "Classical.choice"]),
                         [])
        self.assertEqual(
            unauthorized_axioms(["propext", "Lean.ofReduceBool",
                                 "Lean.trustCompiler", "Bad.iffAx"]),
            ["Lean.ofReduceBool", "Lean.trustCompiler", "Bad.iffAx"])

    def test_missing_census_raises(self):
        with self.assertRaises(RuntimeError):
            _parse_axioms("no axiom lines at all", ["check0"])

    def test_malformed_census_raises(self):
        log = "'AlephIRCheck.check0' depends on axioms: [propext\n"
        with self.assertRaises(RuntimeError):
            _parse_axioms(log, ["check0"])

    def test_mismatched_census_raises(self):
        log = "'OtherNs.check0' does not depend on any axioms\n"
        with self.assertRaises(RuntimeError):
            _parse_axioms(log, ["check0"])

    def test_conflicting_duplicate_census_raises(self):
        log = ("'AlephIRCheck.check0' does not depend on any axioms\n"
               "'AlephIRCheck.check0' depends on axioms: [sorryAx]\n")
        with self.assertRaises(RuntimeError):
            _parse_axioms(log, ["check0"])


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestAxiomPolicyLive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        lean = LeanEnv().resolved_lean()
        env = dict(LeanEnv(lean_path=(str(root),)).subprocess_env())
        for mod, text in (("Good", GOOD), ("BadBase", BAD_BASE),
                          ("BadChain", BAD_CHAIN)):
            (root / f"{mod}.lean").write_text(text, encoding="utf-8")
            proc = subprocess.run([lean, "-o", f"{mod}.olean", f"{mod}.lean"],
                                  cwd=root, env=env, capture_output=True,
                                  text=True, check=False)
            if proc.returncode != 0:
                raise RuntimeError(proc.stdout + proc.stderr)
        cls.env = LeanEnv(imports=("BadChain",), lean_path=(str(root),),
                          workdir=root / "checks")
        pairs = [
            # 0 constructive / standard proof: promoted.
            CandidatePair("A.S", "B.T", checks=(iff("fun x => eq_comm"),)),
            # 1 explicitly permitted Classical.choice: promoted.
            CandidatePair("A.S", "B.T", checks=(iff(
                "fun x => (Classical.em True).elim (fun _ => eq_comm) "
                "(fun _ => eq_comm)"),)),
            # 2 direct custom axiom.
            CandidatePair("A.S", "B.T", checks=(iff("Bad.iffAx"),)),
            # 3 custom axiom hidden behind three imported declarations.
            CandidatePair("A.S", "B.T", checks=(iff("Bad.h3"),)),
            # 4 imported sorry.
            CandidatePair("A.S", "B.T", checks=(iff("Bad.sorried"),)),
            # 5 direct sorryAx (not caught by the surface token filter).
            CandidatePair("A.S", "B.T", checks=(iff(
                "fun x => sorryAx _ false"),)),
            # 6 compiler-trusted proof (decide +native).
            CandidatePair("A.Dec", "B.Dec", checks=(iff(
                "⟨fun _ => by decide +native, fun _ => by decide +native⟩",
                stmt="A.Dec ↔ B.Dec"),)),
            # 7 same pair, kernel proof: promoted.
            CandidatePair("A.Dec", "B.Dec", checks=(iff(
                "⟨fun _ => rfl, fun _ => rfl⟩", stmt="A.Dec ↔ B.Dec"),)),
        ]
        cls.rows = verify_pairs(pairs, env=cls.env).rows

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_authorized_proofs_promote(self):
        for idx in (0, 1, 7):
            with self.subTest(idx=idx):
                row = self.rows[idx]
                self.assertTrue(row["edge_promoted"], row)
                self.assertEqual(row["class"], "proved-logical-iff", row)
        self.assertIn("Classical.choice", self.rows[1]["axioms"])

    def test_unauthorized_proofs_never_promote(self):
        # Lean 4.35 compiles ``decide +native`` to an auxiliary axiom
        # ``<thm>._native.decide.ax_…`` (older toolchains: Lean.ofReduceBool).
        expected = {2: "Bad.iffAx", 3: "Bad.iffAx", 4: "sorryAx",
                    6: "._native.decide."}
        for idx, axiom in expected.items():
            with self.subTest(idx=idx):
                row = self.rows[idx]
                self.assertFalse(row["edge_promoted"], row)
                self.assertFalse(row["unconditional_edge_promoted"], row)
                self.assertEqual(row["class"], "unresolved", row)
                self.assertEqual(row["evidence"], "UNRESOLVED", row)
                attempt = row["attempts"][0]
                self.assertTrue(any(axiom in a for a in attempt["axioms"]),
                                attempt)
                self.assertTrue(attempt["status"].startswith("rejected-"),
                                attempt)
                # Kernel acceptance stays recorded apart from policy.
                self.assertEqual(attempt["kernel_checked"], True, attempt)
                self.assertEqual(attempt["policy_checked"], False, attempt)
                self.assertFalse(attempt["edge_promoted"], attempt)

    def test_direct_sorry_ax_fails_under_warning_as_error(self):
        # ``sorryAx`` passes the surface token filter; the replay compile's
        # warningAsError turns its "declaration uses sorry" into an error.
        row = self.rows[5]
        self.assertFalse(row["edge_promoted"], row)
        self.assertEqual(row["class"], "unresolved", row)
        self.assertEqual(row["attempts"][0]["status"], "failed", row)
        self.assertFalse(row["attempts"][0]["kernel_checked"])

    def test_policy_checked_recorded_on_promoted_attempts(self):
        attempt = self.rows[0]["attempts"][0]
        self.assertTrue(attempt["kernel_checked"])
        self.assertTrue(attempt["policy_checked"])
        self.assertEqual(self.rows[0]["axiom_policy"], "standard-mathematical")


if __name__ == "__main__":
    unittest.main()
