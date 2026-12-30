"""Controls for the AlephIR release audit of Phases 07-10 (PR 1872).

AuthorityEffect: None.

One test class per finding F1-F9 of ``reviews/alephir-phases-07-10/audit.md``.
Each control is the reviewer's witness (``reproduction.zip``,
``repro/check_release.py``) turned into an assertion of the repaired
behaviour.  Every control failed on main at f95975bb (before the repair) and
passes after it; the receipt ``ALEPHIR_REVIEW_1872_RECEIPT.md`` lists the
failing and passing runs.

Needs ``lean``/``lake`` 4.35 on PATH, a built ``aleph-ir`` and
``lake build aleph-export-ir aleph-blind-replay`` in ``fm/lean``.
"""
from __future__ import annotations

import json
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from aleph_ir.infrastructure.engine_client import EngineClientError, locate_engine_binary

REPO = Path(__file__).resolve().parents[3]
BINS = REPO / "fm" / "lean" / ".lake" / "build" / "bin"
EXPORTER = BINS / "aleph-export-ir"
BLIND = BINS / "aleph-blind-replay"
VERIFIER_ROOT = REPO / "omega_engine" / "alephir"
LEAN = shutil.which("lean")
LAKE = shutil.which("lake")


def _engine() -> Path | None:
    try:
        return Path(locate_engine_binary())
    except EngineClientError:
        return None


ENGINE = _engine()
READY = bool(LEAN and LAKE and ENGINE and EXPORTER.exists() and BLIND.exists())


def run(*argv, cwd: Path | None = None, lean_path: Path | None = None, check: bool = True):
    import os

    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    proc = subprocess.run([str(a) for a in argv], cwd=cwd, env=env, text=True,
                          capture_output=True, timeout=900, check=False)
    if check and proc.returncode != 0:
        raise AssertionError(f"{argv} exited {proc.returncode}\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}")
    return proc


def jrun(*argv, **kw):
    proc = run(*argv, check=False, **kw)
    return proc.returncode, json.loads(proc.stdout)


def lean_file(place: Path, module: str, source: str, build: bool = True, check: bool = True,
              path: Path | None = None):
    place.mkdir(parents=True, exist_ok=True)
    (place / f"{module}.lean").write_text(source)
    out = ["-o", f"{module}.olean"] if build else []
    return run(LEAN, *out, f"{module}.lean", cwd=place, lean_path=path or place, check=check)


def export(place: Path, module: str, output: Path) -> list[dict]:
    proc = run(EXPORTER, "--pairs", module, place / f"{module}.olean", "--include-proofs",
               "--structured-names", lean_path=place)
    output.write_text(proc.stdout)
    return [r for r in map(json.loads, proc.stdout.splitlines()) if r.get("schema") == "export-ir-v2"]


def lake_project(root: Path, name: str, files: dict[str, str]) -> Path:
    root.mkdir(parents=True)
    (root / "lakefile.toml").write_text(
        f'name = "{name}"\ndefaultTargets = ["{name}"]\n[[lean_lib]]\nname = "{name}"\n')
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    run(LAKE, "build", cwd=root)
    # export-pool input fence: artifacts written within 2 s of a job fail it
    time.sleep(2.6)
    return root / ".lake" / "build" / "lib" / "lean"


@unittest.skipUnless(READY, "needs lean/lake 4.35, aleph-ir, aleph-export-ir and aleph-blind-replay")
class _Base(unittest.TestCase):
    def setUp(self) -> None:
        self.td = tempfile.TemporaryDirectory(prefix="r1872-")
        self.root = Path(self.td.name)

    def tearDown(self) -> None:
        self.td.cleanup()


class F1DedupBoundToExportedBuild(_Base):
    """Replay must check the declarations it imports are the exported ones."""

    def audit(self, records: Path, import_root: Path, label: str, *extra: str):
        out = self.root / f"audit-{label}"
        rc, res = jrun(ENGINE, "audit", "--jsonl", records, "--verify-top", 10, "--out", out,
                       "--verifier-root", VERIFIER_ROOT, "--lean-path", import_root,
                       "--python", sys.executable, "--lean", LEAN, *extra)
        self.assertEqual(rc, 0, res)
        return json.loads((out / "audit.json").read_text())

    def pair(self, audit: dict) -> dict:
        return next(c for c in audit["clusters"] if set(c["members"]) == {"pairLeft", "pairRight"})

    def test_previous_build_is_not_promoted(self) -> None:
        original, revised = self.root / "orig", self.root / "rev"
        lean_file(original, "AuditPairs", "def pairLeft : Nat := 0\ndef pairRight : Nat := 0\n")
        lean_file(revised, "AuditPairs", "def pairLeft : Nat := 0\ndef pairRight : Nat := 1\n")
        rec = self.root / "revised.jsonl"
        export(revised, "AuditPairs", rec)
        wrong = self.audit(rec, original, "wrong", "--exporter", EXPORTER)
        cluster = self.pair(wrong)
        self.assertEqual(cluster["status"], "syntactic-lead")
        self.assertFalse(any(v["promoted"] for v in cluster["verdicts"]))
        self.assertEqual(wrong["replay"]["binding"]["status"], "mismatch", wrong["replay"]["binding"])
        self.assertIn("pairRight", json.dumps(wrong["replay"]["binding"]["mismatches"]))
        self.assertEqual(wrong["trim"]["removable_duplicates"], [])

    def test_matching_build_still_promotes(self) -> None:
        place = self.root / "same"
        lean_file(place, "AuditPairs", "def pairLeft : Nat := 0\ndef pairRight : Nat := 0\n")
        rec = self.root / "same.jsonl"
        export(place, "AuditPairs", rec)
        audit = self.audit(rec, place, "same", "--exporter", EXPORTER)
        self.assertEqual(audit["replay"]["binding"]["status"], "bound", audit["replay"]["binding"])
        self.assertEqual(self.pair(audit)["status"], "replay-verified")
        manifest = audit["replay"]["binding"]["artifacts"]
        self.assertTrue(manifest and all(len(a["sha256"]) == 64 for a in manifest))

    def test_no_exporter_promotes_nothing(self) -> None:
        place = self.root / "noexp"
        lean_file(place, "AuditPairs", "def pairLeft : Nat := 0\ndef pairRight : Nat := 0\n")
        rec = self.root / "noexp.jsonl"
        export(place, "AuditPairs", rec)
        audit = self.audit(rec, place, "noexp")
        self.assertEqual(audit["replay"]["binding"]["status"], "unavailable")
        self.assertEqual(self.pair(audit)["status"], "syntactic-lead")
        self.assertEqual(audit["replay"]["promoted"], 0)


class F2BlindReplayBoundToUpstream(_Base):
    """The oracle's import-closure manifest must match the replay environment."""

    def setUp(self) -> None:
        super().setUp()
        r = self.root
        self.original, self.revised, self.stage = r / "original", r / "revised", r / "stage"
        lean_file(self.original, "Upstream", "def replayNumber : Nat := 0\n")
        lean_file(self.revised, "Upstream", "def replayNumber : Nat := 1\n")
        lean_file(self.original, "HeldTarget", "import Upstream\ndef heldNumber : Nat := replayNumber\n")
        lean_file(self.original, "Other", "def otherNumber : Nat := 2\n")
        self.records = r / "held.jsonl"
        export(self.original, "HeldTarget", self.records)
        self.oracle = r / "held.oracle.json"
        run(BLIND, "oracle", "--module", "HeldTarget", "--olean", self.original / "HeldTarget.olean",
            "--records", self.records, "--out", self.oracle, lean_path=self.original)
        self.stage.mkdir()
        for name in ("Upstream", "Other"):
            for a in self.original.glob(f"{name}.olean*"):
                shutil.copy2(a, self.stage / a.name)

    def replay(self, search: Path, *extra: str, oracle: Path | None = None):
        argv = [BLIND, "replay", "--records", self.records, "--target", "heldNumber", "--proof", "archive",
                "--import", "Upstream", "--search-path", search, *extra]
        if oracle is not None:
            argv += ["--oracle", oracle]
        return jrun(*argv)

    def test_original_upstream_verifies(self) -> None:
        rc, rec = self.replay(self.stage, oracle=self.oracle)
        self.assertEqual((rc, rec["verdict"]), (0, "blind-replay-verified"), rec)
        self.assertEqual(rec["artifact_manifest"], "matched")
        self.assertEqual(len(rec["artifact_manifest_sha256"]), 64)

    def test_changed_upstream_is_refused(self) -> None:
        rc, rec = self.replay(self.revised, oracle=self.oracle)
        self.assertEqual(rc, 2, rec)
        self.assertEqual(rec["verdict"], "refused")
        self.assertEqual(rec["refusal"], "upstream-artifact-mismatch", rec)

    def test_extra_import_is_refused(self) -> None:
        rc, rec = self.replay(self.stage, "--import", "Other", oracle=self.oracle)
        self.assertEqual((rc, rec["refusal"]), (2, "import-outside-oracle-closure"), rec)

    def test_oracle_of_another_module_is_refused(self) -> None:
        other_rec = self.root / "other.jsonl"
        export(self.original, "Other", other_rec)
        wrong = self.root / "other.oracle.json"
        run(BLIND, "oracle", "--module", "Other", "--olean", self.original / "Other.olean",
            "--records", other_rec, "--out", wrong, lean_path=self.original)
        rc, rec = self.replay(self.stage, oracle=wrong)
        self.assertEqual((rc, rec["refusal"]), (2, "oracle-module-mismatch"), rec)

    def test_no_oracle_is_not_verified(self) -> None:
        rc, rec = self.replay(self.revised)
        self.assertEqual(rc, 3)
        self.assertTrue(rec["verdict"].endswith("no-oracle"))


class F3InterruptedIngestNotPublished(_Base):
    """Rows of an interrupted ingest generation stay out of the published corpus."""

    def test_restart_matches_clean_rebuild(self) -> None:
        place = self.root / "interrupt"
        lean_file(place, "Intake", "theorem intakeOld : True := trivial\ntheorem intakeNew : True := trivial\n")
        items = {r["name"]: r for r in export(place, "Intake", self.root / "intake.jsonl")}
        db = self.root / "interrupted.sqlite"
        child = subprocess.Popen([str(ENGINE), "ingest", "--db", str(db), "--input", "-", "--batch-size", "1"],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            child.stdin.write(json.dumps(items["intakeOld"]) + "\n")
            child.stdin.flush()
            deadline = time.monotonic() + 30
            while True:
                try:
                    with sqlite3.connect(db) as reader:
                        if reader.execute("SELECT count(*) FROM declaration").fetchone()[0]:
                            break
                except sqlite3.OperationalError:
                    pass
                if time.monotonic() > deadline or child.poll() is not None:
                    self.fail("first batch did not commit while the input was open")
                time.sleep(0.025)
        finally:
            child.kill()
            child.communicate(timeout=10)
        after = self.root / "new.jsonl"
        after.write_text(json.dumps(items["intakeNew"]) + "\n")
        counts = {}
        for label, target in (("restart", db), ("clean", self.root / "clean.sqlite")):
            rc, ing = jrun(ENGINE, "ingest", "--db", target, "--input", after, "--batch-size", 1)
            self.assertEqual(ing["outcome"], "accepted", ing)
            rc, audit = jrun(ENGINE, "audit", "--db", target, "--out", self.root / f"a-{label}")
            self.assertEqual(audit["outcome"], "accepted", audit)
            counts[label] = audit["payload"]["declarations"]
        self.assertEqual(counts["restart"], counts["clean"], counts)
        self.assertEqual(counts["clean"], 1)


class F4DbReceiptBindsLogicalSnapshot(_Base):
    """Two audits of different logical contents never share an input digest."""

    def test_wal_update_changes_receipt(self) -> None:
        place = self.root / "wal"
        lean_file(place, "WalSource", "theorem walFirst : True := trivial\ntheorem walSecond : True := trivial\n")
        rows = export(place, "WalSource", self.root / "wal.jsonl")
        db = self.root / "corpus.sqlite"
        for name in ("walFirst", "walSecond"):
            p = self.root / f"{name}.jsonl"
            p.write_text(json.dumps(next(r for r in rows if r["name"] == name)) + "\n")
            jrun(ENGINE, "ingest", "--db", db, "--input", p, "--batch-size", 1)

        def audit(label):
            out = self.root / f"wal-{label}"
            rc, res = jrun(ENGINE, "audit", "--db", db, "--out", out, "--verify-top", 0)
            self.assertEqual(res["outcome"], "accepted", res)
            return json.loads((out / "receipt.json").read_text()), json.loads((out / "audit.json").read_text())

        writer = sqlite3.connect(db)
        try:
            writer.execute("PRAGMA wal_autocheckpoint=0")
            writer.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            r1, a1 = audit("one")
            writer.execute("UPDATE declaration SET stale=1 WHERE name='walFirst'")
            writer.commit()
            self.assertGreater(Path(str(db) + "-wal").stat().st_size, 0)
            r2, a2 = audit("two")
        finally:
            writer.close()
        self.assertEqual((a1["declarations"], a2["declarations"]), (2, 1))
        i1, i2 = r1["inputs"][0], r2["inputs"][0]
        self.assertEqual(i1["kind"], "sqlite-snapshot")
        self.assertNotEqual(i1["sha256"], i2["sha256"])


class F5TrimNeedsCleanRebuild(_Base):
    """No removal is offered unless a clean rebuild without it succeeded."""

    STATEMENTS = {
        "trimA": "theorem trimA : True := True.intro",
        "trimZ": "theorem trimZ : True := True.intro",
        "trimB": "theorem trimB (n : Nat) : n = n := rfl",
        "trimY": "theorem trimY (n : Nat) : n = n := rfl",
    }

    def audit(self, project: Path, olean_root: Path) -> dict:
        out = self.root / "dossier"
        rc, res = jrun(ENGINE, "audit", "--project", project, "--olean-root", olean_root,
                       "--exporter", EXPORTER, "--verify-top", 10, "--verifier-root", VERIFIER_ROOT,
                       "--python", sys.executable, "--lean", LEAN, "--out", out, "--jobs", 2)
        self.assertEqual(res["outcome"], "accepted", res)
        return json.loads((out / "audit.json").read_text())["trim"]

    def test_elaborator_lookup_breaks_rebuild(self) -> None:
        project = self.root / "trim-project"
        olean = lake_project(project, "TrimFixture", {
            "TrimFixture/Base.lean": "\n".join(self.STATEMENTS.values()) + "\n",
            "TrimFixture.lean": "import TrimFixture.Base\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n"
                                "  unless (← getEnv).contains `trimZ do\n"
                                '    throwError "fixture expects the public name trimZ"\n'})
        trim = self.audit(project, olean)
        self.assertNotEqual(trim["status"], "certified")
        self.assertEqual(trim["status"], "refused:rebuild-failed", trim)
        self.assertEqual(trim["removable_duplicates"], [])
        self.assertEqual(trim["rebuild"]["exit"] != 0, True)

    def test_clean_rebuild_gives_scoped_candidates(self) -> None:
        project = self.root / "trim-ok"
        olean = lake_project(project, "TrimOk", {
            "TrimOk/Base.lean": "\n".join(self.STATEMENTS.values()) + "\n",
            "TrimOk.lean": "import TrimOk.Base\n"})
        trim = self.audit(project, olean)
        self.assertEqual(trim["status"], "rebuild-verified-scoped", trim)
        removed = sorted(c["name"] for c in trim["removable_duplicates"])
        self.assertTrue(removed)
        self.assertEqual(trim["rebuild"]["exit"], 0)
        self.assertEqual(sorted(trim["public_interface"]["removed_names"]), removed)
        self.assertEqual(trim["public_interface"]["status"], "breaking")


class F6StaleArtifactsRefused(_Base):
    """A source change without a rebuild must not pass as the current corpus."""

    def test_source_change_without_build(self) -> None:
        project = self.root / "day"
        olean = lake_project(project, "DayTop", {
            "DayTop/Core.lean": "def dayNumber : Nat := 0\n",
            "DayTop/Middle.lean": "import DayTop.Core\ndef dayMid : Nat := dayNumber\n",
            "DayTop.lean": "import DayTop.Middle\ndef dayTop : Nat := dayMid\n"})

        def audit(label):
            return jrun(ENGINE, "audit", "--project", project, "--olean-root", olean, "--exporter", EXPORTER,
                        "--out", self.root / label, "--jobs", 2)

        rc, first = audit("first")
        self.assertEqual(first["outcome"], "accepted", first)
        (project / "DayTop/Core.lean").write_text("def dayNumber : Nat := 1\n")
        rc, stale = audit("stale")
        self.assertEqual(stale["outcome"], "refused", stale)
        self.assertEqual(stale["payload"]["code"], "build-not-current", stale)
        rc, again = audit("first")
        self.assertEqual(again["payload"].get("code"), "build-not-current", again)
        run(LAKE, "build", cwd=project)
        time.sleep(2.6)
        rc, fresh = audit("fresh")
        self.assertEqual(fresh["outcome"], "accepted", fresh)


class F7CensusAndPermutation(_Base):
    def test_partial_record_keeps_known_taint(self) -> None:
        place = self.root / "census"
        lean_file(place, "Census", "axiom auditP : Prop\naxiom auditWitness : auditP\n"
                  "theorem auditUses : auditP := auditWitness\ntheorem auditControl : True := True.intro\n")
        rows = {r["name"]: r for r in export(place, "Census", self.root / "all.jsonl")}
        partial = {**rows["auditUses"], "deps_value_status": "unavailable", "body_tree": None,
                   "deps_direct": rows["auditUses"]["deps_type"], "axiom_census": {}}
        cut = self.root / "partial.jsonl"
        cut.write_text("".join(json.dumps(r) + "\n" for r in
                               [rows["auditP"], rows["auditWitness"], partial, rows["auditControl"]]))
        rc, res = jrun(ENGINE, "axiom-census", "--jsonl", cut, "--limit", 20)
        flagged = {e["name"]: e for e in res["payload"]["flagged"]}
        self.assertIn("auditUses", flagged, sorted(flagged))
        entry = flagged["auditUses"]
        self.assertIn("auditP", entry["nonstandard_axioms"])
        self.assertEqual(entry["axiom_status"], "incomplete")
        self.assertNotIn("auditControl", flagged)

    def test_permuted_universe_pair_merges(self) -> None:
        place = self.root / "norm"
        lean_file(place, "Perm",
                  "theorem asymLeft.{u,v} (_a : Sort (max u v)) (_b : Sort u) : True := trivial\n"
                  "theorem asymRight.{v,u} (_a : Sort (max u v)) (_b : Sort u) : True := trivial\n"
                  "universe u v\nexample : @asymLeft.{u,v} = @asymRight.{v,u} := rfl\n")
        doc = self.root / "perm.jsonl"
        export(place, "Perm", doc)
        rc, res = jrun(ENGINE, "normal-forms", "--jsonl", doc, "--limit", 100, "--member-limit", 100)
        clusters = [sorted(m["name"] for m in c["members"]) for c in res["payload"]["l2a_clusters"]]
        self.assertIn(["asymLeft", "asymRight"], clusters)


class F8SplitAndArchiveBoundaries(_Base):
    def test_twins_scope_and_stale_output(self) -> None:
        place = self.root / "archive"
        lean_file(place, "ArchiveTrain", "theorem trainTwin (n : Nat) : n = n := rfl\n")
        lean_file(place, "ArchiveHeld", "theorem heldTwin (n : Nat) : n = n := rfl\n"
                  "theorem heldOwn (n : Nat) : n + 0 = n := rfl\n")
        train, held = self.root / "train.jsonl", self.root / "held.jsonl"
        a = next(r for r in export(place, "ArchiveTrain", train) if r["name"] == "trainTwin")
        hrows = {r["name"]: r for r in export(place, "ArchiveHeld", held)}
        b, own = hrows["heldTwin"], hrows["heldOwn"]
        train.write_text(json.dumps(a) + "\n")
        loose = {**b, "name": "looseLiteral", "type_tree": ["v", 0]}
        held.write_text("".join(json.dumps(r) + "\n" for r in [b, own, loose]))
        out = self.root / "mine"
        rc, mine = jrun(ENGINE, "mine-schemas", "--train", train, "--heldout", held, "--out", out)
        self.assertEqual(mine["outcome"], "accepted", mine)
        h = mine["payload"]["heldout"]
        self.assertEqual(h["cross_split_twins"], 1, h)
        self.assertEqual(h["invalid_statements"], 1, h)
        self.assertEqual(h["statements"], 1, h)
        self.assertEqual(h["reconstructed_exactly"], 1, h)
        dest = self.root / "decoded.jsonl"
        rc, dec = jrun(ENGINE, "archive-statements", "--archive", out / "heldout.schemas.asd", "--out", dest)
        names = [json.loads(l)["name"] for l in dest.read_text().splitlines()]
        self.assertEqual(names, ["heldOwn"])
        damaged = self.root / "trailing.asd"
        damaged.write_bytes((out / "heldout.schemas.asd").read_bytes() + b"\x00")
        rc, bad = jrun(ENGINE, "archive-statements", "--archive", damaged, "--out", dest)
        self.assertEqual(rc, 11)
        self.assertFalse(dest.exists(), "a failed decode must not leave an earlier output at the path")


class F2ShaBlockIsOneText(unittest.TestCase):
    """ExportIR.lean stays one self-contained file (interpreted runs, other
    toolchains), so it keeps a copy of the SHA-256 block BlindReplay imports;
    the two copies must be the same text."""

    def test_sha_blocks_identical(self) -> None:
        lean = REPO / "fm" / "lean" / "AlephIR"

        def block(path: Path) -> str:
            text = path.read_text()
            return text[text.index("namespace Sha256"):text.index("end Sha256")]

        self.assertEqual(block(lean / "ExportIR.lean"), block(lean / "Sha256.lean"))
        self.assertNotIn("import AlephIR", (lean / "ExportIR.lean").read_text())


class F9EgraphRulesAreCandidates(unittest.TestCase):
    def test_no_kernel_checked_claim(self) -> None:
        src = (REPO / "src" / "alephir" / "src" / "domain" / "egraph.rs").read_text()
        self.assertNotIn("rules are kernel-checked Lean theorems", src)
        self.assertIn("rule-candidate", src)


if __name__ == "__main__":
    unittest.main()
