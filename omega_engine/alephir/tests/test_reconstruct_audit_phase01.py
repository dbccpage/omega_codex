"""Phase 01 (TARGET 001, defect D1): reconstruction audit correctness.

AuthorityEffect: None.

Live Lean tests of ``AlephIR.Reconstruct.audit`` (``fm/lean/AlephIR/
ReconstructIR.lean``) run the way ``reconstruction._replay`` runs it:
``import <module>`` + checker source + generated theorem + ``run_cmd audit``,
compiled with ``lean -DwarningAsError=true``.  A success is the
``ALEPH_IR_RECONSTRUCTION`` receipt line; anything else is refusal.

Set ``ALEPH_RECONSTRUCT_CHECKER`` to another checker file to record the
pre-repair behaviour.

Run:  python3 -m unittest tests.test_reconstruct_audit_phase01 -v
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure.verify_common import LeanEnv  # noqa: E402

CHECKER = Path(os.environ.get(
    "ALEPH_RECONSTRUCT_CHECKER",
    Path(__file__).resolve().parents[3] / "fm" / "lean" / "AlephIR"
    / "ReconstructIR.lean"))
PREFIX = "ALEPH_IR_RECONSTRUCTION "

FIXTURE = """
import Lean
namespace Fix
theorem mono : ∀ n : Nat, n + 0 = n := fun _ => rfl
theorem poly.{u} : ∀ {α : Sort u} (a : α), a = a := fun _ => rfl
theorem poly2.{u, v} : ∀ {α : Sort u} {β : Sort v} (a : α) (b : β),
    a = a ∧ b = b := fun _ _ => ⟨rfl, rfl⟩
def defProof : ∀ n : Nat, n = n := fun _ => rfl
theorem letStmt : let x := 0; x = x := rfl
end Fix
-- Lean 4.35 elaborates a surface `let` in a statement with nonDep = true;
-- this target carries nonDep = false, built directly as an Expr.
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let nat := Expr.const ``Nat []
  let ty := Expr.letE `x nat (mkNatLit 0)
    (mkApp3 (.const ``Eq [1]) nat (.bvar 0) (.bvar 0)) false
  let pf := Expr.letE `x nat (mkNatLit 0)
    (mkApp2 (.const ``Eq.refl [1]) nat (.bvar 0)) false
  addDecl (.thmDecl { name := `Fix.depLetStmt, levelParams := [],
                      type := ty, value := pf })
"""

# (label, generated theorem text, original, regenerated, accepted)
CASES = [
    ("monomorphic-dependent",
     "theorem g : type_of% @_root_.Fix.mono := fun _ => rfl",
     "Fix.mono", False, True),
    ("polymorphic-regenerated-renamed",
     "theorem g.{v} : ∀ {α : Sort v} (a : α), a = a := fun _ => rfl",
     "Fix.poly", True, True),
    ("polymorphic-dependent",
     "theorem g : type_of% @_root_.Fix.poly := fun _ => rfl",
     "Fix.poly", False, True),
    ("two-universes-regenerated-swapped-names",
     "theorem g.{b, a} : ∀ {α : Sort b} {β : Sort a} (x : α) (y : β), "
     "x = x ∧ y = y := fun _ _ => ⟨rfl, rfl⟩",
     "Fix.poly2", True, True),
    ("collapsed-universes-regenerated",
     "theorem g.{w} : ∀ {α : Sort w} {β : Sort w} (a : α) (b : β), "
     "a = a ∧ b = b := fun _ _ => ⟨rfl, rfl⟩",
     "Fix.poly2", True, False),
    ("collapsed-universes-unflagged",
     "theorem g.{w} : ∀ {α : Sort w} {β : Sort w} (a : α) (b : β), "
     "a = a ∧ b = b := fun _ _ => ⟨rfl, rfl⟩",
     "Fix.poly2", False, False),
    ("concrete-specialization-type-of",
     "theorem g : type_of% @_root_.Fix.poly.{0} := fun _ => rfl",
     "Fix.poly", False, False),
    ("concrete-specialization-regenerated",
     "theorem g : ∀ {α : Prop} (a : α), a = a := fun _ => rfl",
     "Fix.poly", True, False),
    ("wrong-type-unflagged",
     "theorem g.{v} : ∀ {α : Sort v} (a b : α), a = b → b = a := "
     "fun _ _ h => h.symm",
     "Fix.poly", False, False),
    ("wrong-type-monomorphic",
     "theorem g : ∀ n : Nat, 0 + n = n := Nat.zero_add",
     "Fix.mono", True, False),
    ("binder-info-changed",
     "theorem g.{v} : ∀ (α : Sort v) (a : α), a = a := fun _ _ => rfl",
     "Fix.poly", True, False),
    ("borrows-original",
     "theorem g : type_of% @_root_.Fix.mono := Fix.mono",
     "Fix.mono", False, False),
    # letE nonDep (``let`` vs ``have``) is statement content (review F04).
    ("let-regenerated-renamed",
     "theorem g : let y := 0; y = y := rfl", "Fix.letStmt", True, True),
    ("let-nondep-flag-changed",
     "theorem g : let x := 0; x = x := rfl", "Fix.depLetStmt", True, False),
    ("original-not-a-theorem",
     "theorem g : type_of% @_root_.Fix.defProof := fun _ => rfl",
     "Fix.defProof", False, False),
]


class TestReceiptBinding(unittest.TestCase):
    """Stale receipts: cached CHECKED attempts are keyed by VERIFIER_SHA256,
    which binds the exact checker source; a changed checker never reuses
    receipts issued under the old one."""

    def test_verifier_digest_binds_checker_source(self):
        from aleph_ir.infrastructure import reconstruction as rc
        from aleph_ir.infrastructure.corpus_oleans import _sha256_file
        from aleph_ir.infrastructure.corpus_shards import _digest
        own = _sha256_file(Path(rc.__file__))
        live = (Path(__file__).resolve().parents[3] / "fm" / "lean"
                / "AlephIR" / "ReconstructIR.lean").read_text(encoding="utf-8")
        self.assertEqual(rc.CHECKER_SOURCE, live)
        self.assertEqual(rc.VERIFIER_SHA256, _digest([live, own]))
        self.assertNotEqual(rc.VERIFIER_SHA256,
                            _digest([live + "\n-- changed", own]))


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestReconstructAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.root = Path(cls.tmp.name)
        cls.lean = LeanEnv().resolved_lean()
        (cls.root / "Fix.lean").write_text(FIXTURE, encoding="utf-8")
        proc = subprocess.run([cls.lean, "-o", "Fix.olean", "Fix.lean"],
                              cwd=cls.root, capture_output=True, text=True,
                              check=False)
        if proc.returncode != 0:
            raise RuntimeError(proc.stdout + proc.stderr)
        cls.artifact = str((cls.root / "Fix.olean").resolve())
        cls.checker = CHECKER.read_text(encoding="utf-8")
        cls.results = {label: cls.run_case(text, original, regenerated)
                       for label, text, original, regenerated, _ in CASES}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    @classmethod
    def run_case(cls, text, original, regenerated):
        source = ("import Fix\n" + cls.checker + "\n" + text + "\n"
                  f"run_cmd AlephIR.Reconstruct.audit `g `{original} `Fix "
                  f"{json.dumps(cls.artifact)} {str(regenerated).lower()}\n")
        path = cls.root / f"Case{abs(hash(text + original))}.lean"
        path.write_text(source, encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=str(cls.root))
        proc = subprocess.run([cls.lean, "-DwarningAsError=true", str(path)],
                              cwd=cls.root, env=env, capture_output=True,
                              text=True, check=False, timeout=180)
        receipts = [json.loads(line[len(PREFIX):])
                    for line in proc.stdout.splitlines()
                    if line.startswith(PREFIX)]
        return proc.returncode, receipts, proc.stdout

    def test_cases(self):
        for label, _text, _orig, _regen, accepted in CASES:
            with self.subTest(case=label):
                rc, receipts, log = self.results[label]
                if accepted:
                    self.assertEqual(rc, 0, log)
                    self.assertEqual(len(receipts), 1, log)
                else:
                    self.assertEqual(receipts, [], log)
                    self.assertNotEqual(rc, 0, log)

    def test_dependent_reconstruction_is_never_independent(self):
        for label in ("monomorphic-dependent", "polymorphic-dependent"):
            _, receipts, log = self.results[label]
            self.assertEqual(receipts[0]["reconstruction_mode"],
                             "dependent-type-of", log)
            self.assertIs(receipts[0]["independent_reconstruction"], False)
        _, receipts, _ = self.results["polymorphic-regenerated-renamed"]
        self.assertEqual(receipts[0]["reconstruction_mode"],
                         "regenerated-statement")
        self.assertIs(receipts[0]["independent_reconstruction"], False)
        self.assertEqual(receipts[0]["universe_params"], ["v"])
        self.assertEqual(receipts[0]["original_universe_params"], ["u"])

    def test_refusal_reasons(self):
        reasons = {
            "collapsed-universes-unflagged": "universe count changed",
            "concrete-specialization-type-of": "universe count changed",
            "wrong-type-unflagged": "differs from indexed target",
            "binder-info-changed": "changes binder annotations",
            "borrows-original": "circular reconstruction",
            "original-not-a-theorem": "not a theorem",
            "let-nondep-flag-changed": "differs from indexed target",
        }
        for label, fragment in reasons.items():
            with self.subTest(case=label):
                self.assertIn(fragment, self.results[label][2])


if __name__ == "__main__":
    unittest.main()
