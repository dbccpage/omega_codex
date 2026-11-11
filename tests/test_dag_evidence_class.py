"""The evidence_class of a DAG node is witnessed by its artifacts, never by metadata alone.

Review of #43, ASK-04: the audit generator copied evidence_class from the DAG unchecked. Each
mutation below promotes or mislabels a real node; the validator and the audit generator must
both refuse it, and the unmutated DAG must pass.
"""
from __future__ import annotations

import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import dag_evidence_class as ec  # noqa: E402

spec = importlib.util.spec_from_file_location("dag_validator_ec", ROOT / "scripts/validate_derivation_dag.py")
validator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)


def node(data, code):
    return next(n for n in data["nodes"] if n["code"] == code)


FORMAL = "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY"
ANCHORED = "FTC-DISCRETIZATION-DEFECT-CARRIERS"
# Pinned classes of the finite-to-continuum nodes (review of #43 at 1fd6994, finding 3): removing
# or changing a class is detected, not only adding an unwitnessed one.
PINNED_CLASSES = {
    "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY": ec.FORMALLY_CORRESPONDENT,
    "FTC-EXACT-CHARACTER-ORTHOGONALITY": ec.FORMALLY_CORRESPONDENT,
    "FTC-DYADIC-CHARACTER-SUM-STABILIZATION": ec.FORMALLY_CORRESPONDENT,
    "FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION": ec.FORMALLY_CORRESPONDENT,
    "FTC-COCHAIN-SYMMETRY-PRESERVES-COCYCLES": ec.FORMALLY_CORRESPONDENT,
    "FTC-CERTIFIED-RATIONAL-INTERVAL-ENCLOSURES": ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK,
    "FTC-DISCRETIZATION-DEFECT-CARRIERS": ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK,
    "FTC-NEVILLE-EXTRAPOLATION-EXACTNESS": ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK,
}


def load_generator():
    spec = importlib.util.spec_from_file_location("audit_gen_ec", ROOT / "scripts/generate_tripartite_correspondence_audit.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _link_or_copy(src: Path, dst: Path) -> None:
    """Symlink if the platform allows it; else a directory junction (Windows, no privilege
    needed), else a copy for a file. Review of #48, finding 5: symlinks can need privileges."""
    try:
        os.symlink(src, dst, target_is_directory=src.is_dir())
        return
    except (OSError, NotImplementedError):
        pass
    if src.is_dir():
        if os.name == "nt":
            import _winapi  # noqa: PLC0415  (Windows only)
            _winapi.CreateJunction(str(src), str(dst))
            return
        raise unittest.SkipTest(f"cannot link {src}: no symlink or junction support")
    shutil.copy2(src, dst)


def shadow_root(tmp: Path, *edited: str, copied: tuple[str, ...] = ("lean4", "scripts")) -> Path:
    """A root that links every top-level entry of the repository except the `copied` folders,
    so a file inside them can be edited without touching the checkout."""
    root = tmp / "root"
    root.mkdir()
    for entry in ROOT.iterdir():
        if entry.name == ".git" or entry.name in copied:
            continue
        _link_or_copy(entry, root / entry.name)
    for name in copied:
        shutil.copytree(ROOT / name, root / name, ignore=shutil.ignore_patterns("__pycache__"))
    for rel in edited:
        assert (root / rel).is_file(), rel
    return root


class EvidenceClass(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.canonical = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))

    def setUp(self):
        self.data = copy.deepcopy(self.canonical)

    def refused(self, mutate, pattern):
        # the schema names the defect, and the validator refuses the DAG (for some defects an
        # earlier structural check of the validator fires first; either refusal is a refusal)
        mutate(self.data)
        problems = "; ".join(p for n in self.data["nodes"] for p in ec.evidence_class_problems(n, ROOT))
        self.assertRegex(problems, pattern)
        with self.assertRaises(ValueError):
            validator.validate_dag_data(self.data, root=ROOT)

    def test_canonical_classes_are_witnessed(self):
        classes = {}
        for n in self.data["nodes"]:
            if "evidence_class" in n:
                self.assertEqual(ec.evidence_class_problems(n, ROOT), [], n["id"])
                classes[n["code"]] = n["evidence_class"]
        self.assertEqual(sorted(set(classes.values())), sorted(ec.ALLOWED))
        self.assertEqual(classes[FORMAL], ec.FORMALLY_CORRESPONDENT)
        self.assertEqual(classes[ANCHORED], ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK)

    def test_pinned_classes(self):
        got = {n["code"]: n.get("evidence_class") for n in self.data["nodes"] if n["code"] in PINNED_CLASSES}
        self.assertEqual(got, PINNED_CLASSES)
        self.assertEqual(sum(1 for n in self.data["nodes"] if "evidence_class" in n), len(PINNED_CLASSES))

    def test_check_roles_are_declared_not_inferred_from_directory(self):
        # finding 3: a computation moved out of scripts/ is still a computation
        self.assertEqual(ec.check_role("tests/test_check_ftc_python_slices.py"), ec.COMPUTATIONAL)
        self.assertEqual(ec.check_role("audit/anything.py"), ec.COMPUTATIONAL)
        self.assertEqual(ec.check_role("scripts/check_primitive_difference.py"), ec.DAG_META)
        self.assertEqual(ec.check_role("tests/test_ftc_lean_mutations.py"), ec.LEAN_MUTATION)

    def test_computation_moved_to_tests_cannot_promote(self):
        def mutate(d):
            n = node(d, ANCHORED)
            n["evidence_class"] = ec.FORMALLY_CORRESPONDENT
            n["artifacts"]["python_checks"] = ["tests/test_check_ftc_python_slices.py"]
        self.assertTrue((ROOT / "tests/test_check_ftc_python_slices.py").is_file())
        self.refused(mutate, "rests on computational checks")

    def test_formal_with_any_extra_computation_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"]["python_checks"].append("tests/test_check_ftc_python_slices.py"),
                     "rests on computational checks")

    def test_stale_receipt_hash_refused_in_schema(self):
        # finding 2, at the schema: a receipt whose source_sha256 is not the file on disk
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "lean4/Fake.lean"
            src.parent.mkdir(parents=True)
            src.write_text("theorem bogus : True := by trivial\n", encoding="utf-8")
            (root / "receipt.json").write_text(json.dumps({
                "verified": True, "source": "lean4/Fake.lean", "source_sha256": "0" * 64,
                "dependencies": {"bogus": []}}), encoding="utf-8")
            n = {"id": "D1", "bucket": "DERIVED", "evidence_class": ec.FORMALLY_CORRESPONDENT,
                 "artifacts": {"lean_file": "lean4/Fake.lean", "lean_module": "Fake",
                               "receipt_json": "receipt.json", "lean_theorems": ["bogus"], "python_checks": []}}
            self.assertRegex("; ".join(ec.evidence_class_problems(n, root)), "stale receipt")

    def test_edited_lean_source_refuses_validator_and_audit_generator(self):
        # finding 2: edit a Lean source after its receipt; both the full DAG validator and the
        # audit generator must refuse, on the same root
        lean_rel = node(self.canonical, FORMAL)["artifacts"]["lean_file"]
        gen = load_generator()
        with tempfile.TemporaryDirectory() as tmp:
            root = shadow_root(Path(tmp), lean_rel)
            validator.validate_dag_data(copy.deepcopy(self.canonical), root=root)  # unedited: valid
            with open(root / lean_rel, "a", encoding="utf-8") as fh:
                fh.write("\n-- edited after the receipt was written\n")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                validator.validate_dag_data(copy.deepcopy(self.canonical), root=root)
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                gen.build_audit(root=root)
            self.assertRegex("; ".join(ec.evidence_class_problems(node(self.canonical, FORMAL), root)),
                             "stale receipt")

    def test_audit_binds_execution_of_current_python_checks(self):
        # review of #48 (5752992), finding 3: a Lean-anchored computational claim is reported
        # only with an execution of its current checks; the committed audit's hashes are current
        audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text(encoding="utf-8"))
        anchored = [n for n in audit["nodes"] if n.get("evidence_class") == ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK]
        self.assertEqual(sorted(n["code"] for n in anchored),
                         sorted(c for c, v in PINNED_CLASSES.items() if v == ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK))
        for n in anchored:
            recs = n["computational_execution"]
            dag_node = node(self.canonical, n["code"])
            self.assertEqual([r["check"] for r in recs], ec.computational_checks(dag_node))
            self.assertTrue(all(r["status"] == ec.EXECUTED_AND_BOUND for r in recs))
            self.assertEqual(ec.execution_binding_problems(recs, ROOT), [], n["id"])
        for n in audit["nodes"]:
            if n.get("evidence_class") != ec.LEAN_ANCHORED_COMPUTATIONAL_CHECK:
                self.assertNotIn("computational_execution", n)

    def test_broken_python_check_refuses_audit_and_staleness_is_detected(self):
        check = "scripts/check_ftc_discretization_defect.py"
        gen = load_generator()
        audit = json.loads((ROOT / "dag/tripartite_correspondence_audit.json").read_text(encoding="utf-8"))
        recs = next(n for n in audit["nodes"] if n["code"] == ANCHORED)["computational_execution"]
        with tempfile.TemporaryDirectory() as tmp:
            root = shadow_root(Path(tmp), check)
            text = (root / check).read_text(encoding="utf-8")
            broken = text.replace('"x2_contained": 64,', '"x2_contained": 63,', 1)
            self.assertNotEqual(broken, text)
            (root / check).write_text(broken, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "check_ftc_discretization_defect.py failed"):
                gen.build_audit(root=root)
            self.assertRegex("; ".join(ec.execution_binding_problems(recs, root)), "changed since it was executed")
            # a change to a helper the check imports is caught as well
            helper = root / "scripts/ftc_rational_intervals.py"
            (root / check).write_text(text, encoding="utf-8")
            helper.write_text(helper.read_text(encoding="utf-8") + "\n# edited\n", encoding="utf-8")
            self.assertRegex("; ".join(ec.execution_binding_problems(recs, root)), "ftc_rational_intervals")

    def test_shadow_root_without_symlinks(self):
        # finding 5: where os.symlink is refused, files are copied (and on Windows directories
        # become junctions, which need no privilege)
        from unittest import mock
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "a.txt"
            src.write_text("x", encoding="utf-8")
            with mock.patch.object(os, "symlink", side_effect=OSError("privilege not held")):
                _link_or_copy(src, Path(tmp) / "b.txt")
            self.assertEqual((Path(tmp) / "b.txt").read_text(encoding="utf-8"), "x")
            self.assertFalse((Path(tmp) / "b.txt").is_symlink())

    def test_unknown_class_refused(self):
        self.refused(lambda d: node(d, FORMAL).update(evidence_class="VERIFIED_BY_INSPECTION"), "not one of")

    def test_anchored_check_cannot_promote_itself(self):
        # the claim rests on scripts/check_ftc_discretization_defect.py: not the Lean statement
        self.refused(lambda d: node(d, ANCHORED).update(evidence_class=ec.FORMALLY_CORRESPONDENT),
                     "rests on computational checks")

    def test_class_on_owed_node_refused(self):
        def mutate(d):
            owed = next(n for n in d["nodes"] if n["bucket"] == "OWED")
            owed["evidence_class"] = ec.FORMALLY_CORRESPONDENT
        self.refused(mutate, "only for DERIVED")

    def test_missing_receipt_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(receipt_json="docs/no_such_receipt.json"),
                     "does not exist")

    def test_receipt_for_another_file_refused(self):
        other = node(self.canonical, "FTC-EXACT-CHARACTER-ORTHOGONALITY")["artifacts"]["receipt_json"]
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(receipt_json=other), "is for")

    def test_theorem_outside_receipt_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"]["lean_theorems"].append("no_such_theorem"),
                     "not in the receipt census")

    def test_no_lean_theorems_refused(self):
        self.refused(lambda d: node(d, FORMAL)["artifacts"].update(lean_theorems=[]), "at least one Lean theorem")

    def test_anchored_without_computation_refused(self):
        def mutate(d):
            a = node(d, ANCHORED)["artifacts"]
            a["python_checks"] = [c for c in a["python_checks"] if not ec.computational_checks({"artifacts": {"python_checks": [c]}})]
        self.refused(mutate, "needs a computational check")

    def test_generator_refuses_unwitnessed_class(self):
        n = copy.deepcopy(node(self.canonical, ANCHORED))
        n["evidence_class"] = ec.FORMALLY_CORRESPONDENT
        with self.assertRaises(ValueError):
            ec.validated_evidence_class(n, ROOT)
        self.assertIsNone(ec.validated_evidence_class({"id": "X", "bucket": "DERIVED"}, ROOT))
        gen = (ROOT / "scripts/generate_tripartite_correspondence_audit.py").read_text(encoding="utf-8")
        self.assertIn("validated_evidence_class(n, root)", gen)
        self.assertIn("validate_dag_data(data, root=root)", gen)
        self.assertNotIn('audited_node["evidence_class"] = n["evidence_class"]', gen)


if __name__ == "__main__":
    unittest.main()
