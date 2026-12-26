"""MUSE-IR-002 remediation slice B acceptance tests.

P1 verification classification: a proved statement promotes a pair only
when its shape structurally matches the claimed edge contract
(``classify_statement_contract``); otherwise it is
``kernel-checked-statement`` evidence and the edge stays unresolved.
P1 env digest: ``env_digest`` is a labelled partial replay fingerprint
whose manifest hashes the compiler executable and the transitive
artifact closure; differing transitive artifacts change the digest, the
same environment reproduces it.

Run:  python3 -m unittest tests.test_remediation_slice_b -v
Lean tests use the 4.35.0 toolchain and synthetic modules compiled to
.oleans in a temp dir; they skip only if no Lean binary exists at all.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.verify import (  # noqa: E402
    CandidatePair, CheckSpec, LeanEnv, _module_relpath,
    classify_statement_contract, compute_env_digest, verify_pairs)

SYNTHETIC = """
namespace Synth
def P (x : Nat) : Prop := x = x
def Q (x : Nat) : Prop := x = x
def S (x : Nat) : Prop := x = 0
def T (x : Nat) : Prop := 0 = x
theorem s_iff_t : ∀ x, S x ↔ T x := fun x => eq_comm
end Synth
"""


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


class TestContractShapeChecker(unittest.TestCase):
    """Pure shape classification; no Lean compile."""

    def verdict(self, kind, statement, left="Synth.P", right="Synth.Q",
                hypotheses=()):
        return classify_statement_contract(kind, statement, left, right,
                                           hypotheses)

    def test_counterexample_and_of_reflexive_eqs_not_separating(self):
        # The P1 counterexample: mentions both declarations, proves
        # easily, but is not a separating instance.
        v = self.verdict("separating",
                         "Synth.P = Synth.P ∧ Synth.Q = Synth.Q")
        self.assertFalse(v.validated)
        self.assertIsNone(v.shape)

    def test_genuine_shapes_validate(self):
        cases = [
            ("iff", "∀ x, Synth.S x ↔ Synth.T x", "Synth.S", "Synth.T"),
            ("iff", "Synth.S 0 ↔ Synth.T 0", "Synth.S", "Synth.T"),
            ("iff", "∀ (x : Nat), Synth.T x ↔ Synth.S x",
             "Synth.S", "Synth.T"),
            ("propositional", "∀ x, Synth.S x = Synth.T x",
             "Synth.S", "Synth.T"),
            ("propositional", "@Synth.P = @Synth.Q", "Synth.P", "Synth.Q"),
            ("separating", "Synth.P 1 ∧ ¬ Synth.S 1", "Synth.P", "Synth.S"),
            ("separating", "¬ Synth.S 1 ∧ Synth.P 1", "Synth.P", "Synth.S"),
            ("separating", "∃ x, Synth.P x ∧ ¬ Synth.S x",
             "Synth.P", "Synth.S"),
            ("separating",
             "ReportFiberDescent.ConstantOnFibers"
             " (Empty.elim : Empty → Unit) (id : Empty → Empty) ∧"
             " ¬ Anomalon.Reports.Factors"
             " (Empty.elim : Empty → Unit) (id : Empty → Empty)",
             "ReportFiberDescent.ConstantOnFibers",
             "Anomalon.Reports.Factors"),
        ]
        for kind, statement, left, right in cases:
            with self.subTest(kind=kind, statement=statement):
                self.assertTrue(self.verdict(kind, statement, left,
                                             right).validated)

    def test_near_misses_do_not_validate(self):
        cases = [
            # kind/shape disagreement does not launder the label
            ("iff", "∀ x, Synth.S x = Synth.T x", "Synth.S", "Synth.T"),
            ("propositional", "∀ x, Synth.S x ↔ Synth.T x",
             "Synth.S", "Synth.T"),
            # differing arguments
            ("iff", "∀ x y, Synth.S x ↔ Synth.T y", "Synth.S", "Synth.T"),
            ("separating", "Synth.P 1 ∧ ¬ Synth.S 2", "Synth.P", "Synth.S"),
            # same declaration on both sides
            ("iff", "∀ x, Synth.S x ↔ Synth.S x", "Synth.S", "Synth.T"),
            ("separating", "Synth.P 1 ∧ ¬ Synth.P 1", "Synth.P", "Synth.S"),
            # name-mention in an irrelevant position
            ("iff", "Synth.P = Synth.P ∧ Synth.Q = Synth.Q",
             "Synth.P", "Synth.Q"),
            ("separating", "∃ n, Synth.P n ∧ Synth.Q n",
             "Synth.P", "Synth.Q"),
            # unrelated proved proposition
            ("iff", "True ↔ True", "Synth.P", "Synth.Q"),
            # negation of equality is not a separating instance here
            ("separating", "Synth.P ≠ Synth.S", "Synth.P", "Synth.S"),
            # unparseable / opaque constructs stay unvalidated
            ("iff", "∀ x, Synth.P x ↔ by exact Synth.Q x",
             "Synth.P", "Synth.Q"),
        ]
        for kind, statement, left, right in cases:
            with self.subTest(kind=kind, statement=statement):
                self.assertFalse(self.verdict(kind, statement, left,
                                              right).validated)

    def test_quoted_module_components_map_to_one_path_component(self):
        # Aleph.«0.2.1.3.0.FiniteReportWidth» is two components; the
        # artifact file keeps the dots inside the quoted component.
        self.assertEqual(
            (_module_relpath("Aleph.«0.2.1.3.0.FiniteReportWidth»",
                                ".olean")).as_posix(),
            "Aleph/0.2.1.3.0.FiniteReportWidth.olean")

    def test_conditional_requires_exact_recorded_hypotheses(self):
        ok = self.verdict("conditional", "0 = 0 → Synth.P 0 ∧ Synth.Q 0",
                          hypotheses=("0 = 0",))
        self.assertTrue(ok.validated)
        wrong = self.verdict("conditional",
                             "0 = 0 → Synth.P 0 ∧ Synth.Q 0",
                             hypotheses=("1 = 1",))
        self.assertFalse(wrong.validated)
        conj = self.verdict(
            "conditional",
            "(0 = 0 ∧ 1 = 1) → ∀ x, Synth.S x ↔ Synth.T x",
            left="Synth.S", right="Synth.T", hypotheses=("0 = 0", "1 = 1"))
        self.assertTrue(conj.validated)
        unrelated = self.verdict("conditional", "0 = 0 → True",
                                 hypotheses=("0 = 0",))
        self.assertFalse(unrelated.validated)


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestClassificationWithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        (root / "Synthetic.lean").write_text(SYNTHETIC)
        proc = subprocess.run(
            [LeanEnv().resolved_lean(), "-o", "Synthetic.olean",
             "Synthetic.lean"], cwd=root, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 0, proc.stdout
        cls.env = LeanEnv(imports=("Synthetic",), lean_path=(str(root),),
                          workdir=root / "checks")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def verify(self, pairs):
        return verify_pairs(pairs, env=self.env)

    def test_and_intro_counterexample_labelled_separating_not_promoted(self):
        pair = CandidatePair("Synth.P", "Synth.Q", checks=(CheckSpec(
            kind="separating",
            statement="Synth.P = Synth.P ∧ Synth.Q = Synth.Q",
            proof_term="And.intro rfl rfl"),))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "kernel-checked-statement")
        self.assertFalse(row["edge_promoted"])
        self.assertIsNone(row["validated_edge_contract"])
        self.assertEqual(row["statement_evidence"],
                         "kernel-checked-statement")
        self.assertEqual(row["evidence"], "UNRESOLVED")
        # The statement evidence itself is retained, not discarded.
        self.assertIn("And.intro rfl rfl", row["proof"])
        attempt = row["attempts"][0]
        self.assertEqual(attempt["status"], "proved")
        self.assertFalse(attempt["contract_validated"])

    def test_genuine_rfl_iff_separating_still_promote(self):
        pairs = [
            CandidatePair("Synth.P", "Synth.Q", same_body=True),
            CandidatePair("Synth.S", "Synth.T", checks=(CheckSpec(
                kind="iff", statement="∀ x, Synth.S x ↔ Synth.T x",
                proof_term="Synth.s_iff_t", owner="Synth.s_iff_t"),)),
            CandidatePair("Synth.P", "Synth.S", checks=(CheckSpec(
                kind="separating",
                statement="∃ x, Synth.P x ∧ ¬ Synth.S x",
                proof_term="⟨1, rfl, Nat.one_ne_zero⟩"),)),
            CandidatePair("Synth.S", "Synth.T", checks=(CheckSpec(
                kind="propositional",
                statement="∀ x, Synth.S x = Synth.T x",
                proof_term="fun x => propext eq_comm"),)),
        ]
        rows = self.verify(pairs).rows
        self.assertEqual([r["class"] for r in rows],
                         ["exact-structural", "proved-logical-iff",
                          "verified-separating-counterexample",
                          "proved-propositional"])
        self.assertTrue(all(r["edge_promoted"] for r in rows))
        self.assertEqual(rows[3]["axioms"], ["propext"])

    def test_demoted_attempt_does_not_block_later_validated(self):
        pair = CandidatePair("Synth.P", "Synth.S", checks=(
            CheckSpec(kind="separating",
                      statement="Synth.P = Synth.P ∧ Synth.S = Synth.S",
                      proof_term="And.intro rfl rfl"),
            CheckSpec(kind="separating",
                      statement="Synth.P 1 ∧ ¬ Synth.S 1",
                      proof_term="⟨rfl, Nat.one_ne_zero⟩"),
        ))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "verified-separating-counterexample")
        self.assertEqual([a["contract_validated"] for a in row["attempts"]],
                         [False, True])

    def test_unrelated_statement_demotes_not_raises(self):
        pair = CandidatePair("Synth.P", "Synth.Q", checks=(CheckSpec(
            kind="iff", statement="True ↔ True", proof_term="Iff.rfl"),))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "kernel-checked-statement")
        self.assertFalse(row["edge_promoted"])


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestEnvPartialFingerprint(unittest.TestCase):
    """Transitive artifact / executable content bind the digest."""

    def compile_module(self, root, name, source):
        (root / f"{name}.lean").write_text(source)
        env = dict(os.environ, LEAN_PATH=str(root))
        proc = subprocess.run(
            [LeanEnv().resolved_lean(), "-o", f"{name}.olean", f"{name}.lean"],
            cwd=root, env=env, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 0, proc.stdout

    def test_transitive_artifact_change_changes_digest(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.compile_module(root, "DepB", "def bval : Nat := 1\n")
            # MidA imports DepB but does not use it, so MidA.olean is
            # not expected to change when DepB does; only the transitive
            # closure in the manifest can see the difference.
            self.compile_module(root, "MidA", "import DepB\ndef aval : Nat := 2\n")
            env = LeanEnv(imports=("MidA",), lean_path=(str(root),),
                          workdir=root / "checks")
            digest1, manifest1 = compute_env_digest(env, "toolchain-test")
            digest_same, _ = compute_env_digest(env, "toolchain-test")
            self.assertEqual(digest1, digest_same)  # same env, same digest

            modules = {a["module"]: a for a in manifest1["artifacts"]}
            self.assertIn("DepB", modules)  # transitive, via MidA source
            self.assertEqual(modules["DepB"]["transitive_discovery"],
                             "source")
            self.assertTrue(modules["DepB"]["sha256"])
            self.assertEqual(modules["MidA"]["resolved_path"],
                             str((root / "MidA.olean").resolve()))
            self.assertIn("Init", modules)  # implicit prelude, hashed
            self.assertEqual(modules["Init"]["transitive_discovery"],
                             "not-expanded-implicit-prelude")

            self.compile_module(root, "DepB", "def bval : Nat := 99\n")
            digest2, manifest2 = compute_env_digest(env, "toolchain-test")
            self.assertNotEqual(digest1, digest2)
            dep2 = {a["module"]: a for a in manifest2["artifacts"]}["DepB"]
            self.assertNotEqual(modules["DepB"]["sha256"], dep2["sha256"])

    def test_manifest_labelling_and_recorded_environment(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.compile_module(root, "Only", "def oval : Nat := 1\n")
            env = LeanEnv(imports=("Only",), lean_path=(str(root),),
                          workdir=root / "checks")
            digest, manifest = compute_env_digest(env, "toolchain-test")
            self.assertEqual(manifest["fingerprint_kind"],
                             "partial-replay-fingerprint")
            self.assertEqual(manifest["provenance_binding_use"],
                             "prohibited")
            self.assertFalse(manifest["completeness"]["complete"])
            self.assertTrue(manifest["completeness"]["gaps"])
            self.assertEqual(manifest["cwd"], str((root / "checks").resolve()))
            self.assertEqual(manifest["lean_path_value"], str(root))
            self.assertTrue(manifest["lean_executable"]["sha256"])
            self.assertEqual(manifest["unresolved_modules"], [])
            self.assertEqual(len(digest), 64)

    def test_compiler_executable_contents_bind_digest(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fake = root / "lean"
            fake.write_bytes(b"fake compiler v1")
            env = LeanEnv(lean_bin=str(fake), imports=(),
                          workdir=root / "checks")
            digest1, manifest1 = compute_env_digest(env, "same-toolchain")
            digest_same, _ = compute_env_digest(env, "same-toolchain")
            self.assertEqual(digest1, digest_same)
            fake.write_bytes(b"fake compiler v2, different contents")
            digest2, manifest2 = compute_env_digest(env, "same-toolchain")
            self.assertNotEqual(digest1, digest2)
            self.assertNotEqual(manifest1["lean_executable"]["sha256"],
                                manifest2["lean_executable"]["sha256"])

    def test_unresolved_module_recorded_not_guessed(self):
        with tempfile.TemporaryDirectory() as td:
            env = LeanEnv(imports=("NoSuchModuleXYZ",), lean_path=(td,),
                          workdir=Path(td) / "checks")
            _, manifest = compute_env_digest(env, "toolchain-test")
            self.assertIn("NoSuchModuleXYZ", manifest["unresolved_modules"])
            record = {a["module"]: a
                      for a in manifest["artifacts"]}["NoSuchModuleXYZ"]
            self.assertIsNone(record["resolved_path"])
            self.assertIsNone(record["sha256"])

    def test_row_labelling(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.compile_module(root, "Only", "def oval : Nat := 1\n")
            env = LeanEnv(imports=("Only",), lean_path=(str(root),),
                          workdir=root / "checks")
            result = verify_pairs(
                [CandidatePair("oval", "oval", same_body=True)], env=env)
            row = result.rows[0]
            self.assertEqual(row["env_partial_fingerprint"],
                             row["env_digest"])
            self.assertEqual(row["env_fingerprint_kind"],
                             "partial-replay-fingerprint")
            self.assertEqual(row["env_provenance_binding_use"], "prohibited")
            self.assertEqual(result.env_partial_fingerprint,
                             result.env_digest)
            self.assertEqual(result.env_manifest["fingerprint_kind"],
                             "partial-replay-fingerprint")


if __name__ == "__main__":
    unittest.main(verbosity=2)
