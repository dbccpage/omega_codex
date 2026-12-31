"""Phase 10.1F regression witness: the blind-replay oracle compares an archive
statement after renaming universes structurally.

AuthorityEffect: None.

``Aleph.ImageFactor.SubtypeImage`` has type ``... → Sort (max 1 (v+1))``.
Renaming ``u_1, u_2`` to ``u, v`` with ``Expr.instantiateLevelParams`` rebuilt
that level as ``v+1`` (Lean's simplifying ``max`` constructor), so the exact
archive statement was reported as an oracle mismatch. With the structural
rename the exact statement verifies, and a statement whose level was really
rewritten to ``v+1`` is still refused.

Needs ``lean`` 4.35 on PATH and, in ``fm/lean``,
``lake build aleph-export-ir aleph-blind-replay 'Aleph.«0.2.1.3.2.ImageFactorBridge»'``.
"""
from __future__ import annotations

import copy
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
LEAN_DIR = REPO / "fm" / "lean"
LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
EXPORT = LEAN_DIR / ".lake" / "build" / "bin" / "aleph-export-ir"
REPLAY = LEAN_DIR / ".lake" / "build" / "bin" / "aleph-blind-replay"
MODULE = "Aleph.«0.2.1.3.2.ImageFactorBridge»"
OLEAN = LIB / "Aleph" / "0.2.1.3.2.ImageFactorBridge.olean"
TARGET = "Aleph.ImageFactor.SubtypeImage"
READY = bool(shutil.which("lean")) and EXPORT.exists() and REPLAY.exists() and OLEAN.exists()


def _module_parts(mod: str) -> list[str]:
    parts, cur, guarded = [], "", False
    for ch in mod:
        if ch == "«":
            guarded = True
        elif ch == "»":
            guarded = False
        elif ch == "." and not guarded:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return parts


@unittest.skipUnless(READY, "needs lean, aleph-export-ir, aleph-blind-replay and the ImageFactorBridge olean")
class LevelRenameIsStructural(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="alephir_lvl_"))
        env = {"LEAN_PATH": str(LIB), "PATH": str(Path(shutil.which("lean")).parent)}
        p = subprocess.run([str(EXPORT), "--pairs", MODULE, str(OLEAN), "--include-internal", "--include-proofs",
                            "--structured-names"], capture_output=True, text=True, env=env, check=True)
        recs = [l for l in p.stdout.splitlines() if json.loads(l).get("schema") == "export-ir-v2"]
        receipt = next(json.loads(l) for l in p.stderr.splitlines()
                       if l.startswith("{") and '"export_receipt"' in l)
        cls.records = cls.tmp / "full.jsonl"
        cls.records.write_text("\n".join(recs) + "\n")
        cls.oracle = cls.tmp / "oracle.json"
        subprocess.run([str(REPLAY), "oracle", "--module", MODULE, "--olean", str(OLEAN), "--records",
                        str(cls.records), "--out", str(cls.oracle)], capture_output=True, text=True, env=env, check=True)
        cls.stage = cls.tmp / "stage"
        for mod in receipt["provenance"]["loaded_modules"]:
            if mod == MODULE or mod.split(".")[0] in ("Init", "Lean", "Std"):
                continue
            src = Path(str(LIB.joinpath(*_module_parts(mod))) + ".olean")
            for ext in ("", ".private", ".server"):
                s = Path(str(src) + ext)
                if s.exists():
                    d = cls.stage / src.relative_to(LIB).parent / s.name
                    d.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(s, d)
        cls.imports = sorted(set(json.loads(cls.oracle.read_text())["module_imports"]))
        cls.env = env
        rec = next(json.loads(l) for l in recs if json.loads(l)["name"] == TARGET)
        cls.tree = rec["type_tree"]

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def replay(self, tree: list) -> dict:
        stmt = self.tmp / "stmt.jsonl"
        stmt.write_text(json.dumps({"name": TARGET, "level_count": 2, "type_tree": tree}) + "\n")
        args = [str(REPLAY), "replay", "--records", str(self.records), "--proof", "statement", "--oracle",
                str(self.oracle), "--search-path", str(self.stage), "--statement-from", str(stmt), "--target", TARGET]
        for i in self.imports:
            args += ["--import", i]
        return json.loads(subprocess.run(args, capture_output=True, text=True, env=self.env).stdout)

    def test_type_carries_an_unsimplified_max(self) -> None:
        self.assertIn('["max", ["s", ["0"]], ["s", ["u", 1]]]', json.dumps(self.tree))

    def test_exact_archive_statement_verifies(self) -> None:
        j = self.replay(self.tree)
        self.assertEqual(j["verdict"], "blind-statement-verified", j)
        self.assertEqual(j["oracle"], "matched", j)

    def test_rewritten_level_is_still_a_mismatch(self) -> None:
        def fix(t):
            if isinstance(t, list):
                if t[:1] == ["sort"] and t[1] == ["max", ["s", ["0"]], ["s", ["u", 1]]]:
                    return ["sort", ["s", ["u", 1]]]
                return [fix(x) for x in t]
            return t
        j = self.replay(fix(copy.deepcopy(self.tree)))
        self.assertEqual(j.get("refusal"), "oracle-mismatch", j)


if __name__ == "__main__":
    unittest.main()
