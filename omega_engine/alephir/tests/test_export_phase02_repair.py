"""Phase 02 adversarial repair (ALEPHIR_REFACTOR_002, findings F02-F04).

AuthorityEffect: None.

Each accepted-invalid case from the review is rebuilt from a genuine receipt
of the native ``aleph-export-ir`` and must now be refused by the one shared
validator, ``export_provenance.validate_receipt``; the untampered receipt is
the positive control.  Digests are recomputed with ``hashlib``.

Run:  python3 -m unittest tests.test_export_phase02_repair -v
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.domain.export_receipt import parse_export_receipts  # noqa: E402
from aleph_ir.infrastructure import export_ir_exe  # noqa: E402
from aleph_ir.infrastructure import verify_replay as vr  # noqa: E402
from aleph_ir.infrastructure.export_provenance import (  # noqa: E402
    artifact_set_digest, validate_receipt)
from aleph_ir.infrastructure.production_archive import receipt_problem  # noqa: E402
from aleph_ir.infrastructure.verify_common import NAMESPACE  # noqa: E402

FIXTURES = Path(__file__).resolve().parent / "fixtures" / "export_ir_v2"
MODS = ["ExpV2Base", "ExpV2Module"]


def _native():
    try:
        return export_ir_exe.locate_native_exporter()
    except export_ir_exe.ExporterUnavailable:
        return None


EXE = _native()
LEAN = shutil.which("lean")
SKIP = None if EXE and LEAN else (
    "environment: needs `lean` on PATH and `lake build aleph-export-ir` in fm/lean")


@unittest.skipIf(SKIP, SKIP or "")
class RepairFixtures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="export-repair-")
        cls.out = Path(cls.tmp.name)
        cls.env = {**os.environ, "LEAN_PATH": str(cls.out)}
        for mod in MODS:
            proc = subprocess.run(
                [LEAN, "-o", str(cls.out / f"{mod}.olean"), str(FIXTURES / f"{mod}.lean")],
                capture_output=True, text=True, env=cls.env, timeout=600, check=False)
            if proc.returncode != 0:
                raise RuntimeError(f"{mod}: {proc.stdout}{proc.stderr}")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def olean(self, mod, root=None):
        return (root or self.out) / f"{mod}.olean"

    def export(self, *args, env=None):
        proc = subprocess.run([str(EXE), *args], capture_output=True, text=True,
                              env=env or self.env, timeout=600, check=False)
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        recs = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
        receipts = parse_export_receipts(proc.stderr)
        self.assertEqual(len(receipts), 1)
        return recs, receipts[0]

    def module_receipt(self, *flags):
        return self.export("--pairs", *flags, "ExpV2Module", str(self.olean("ExpV2Module")))

    def check(self, receipt, **kw):
        kw.setdefault("module", "ExpV2Module")
        kw.setdefault("artifact", self.olean("ExpV2Module"))
        return validate_receipt(receipt, **kw)

    # -- F02 ------------------------------------------------------------------
    def test_fixture_has_server_and_private_shards(self):
        for suffix in (".server", ".private"):
            self.assertTrue(Path(str(self.olean("ExpV2Module")) + suffix).is_file())

    def test_positive_control_inventory_is_partial(self):
        _, rc = self.module_receipt()
        result = self.check(rc)
        self.assertEqual(result.problems, [])
        self.assertFalse(result.authenticated)
        self.assertEqual(result.coverage, "requested-module-shards")
        self.assertFalse(rc["provenance"]["environment_authenticated"])

    def test_incorrect_artifact_digest_refused(self):
        _, rc = self.module_receipt()
        bad = copy.deepcopy(rc)
        bad["artifact_digest"] = "0" * 64
        self.assertTrue(any("artifact_digest" in p for p in self.check(bad).problems))
        self.assertTrue(receipt_problem(bad, "4.35", module="ExpV2Module",
                                        artifact=self.olean("ExpV2Module")))

    def test_omitted_private_shard_refused(self):
        _, rc = self.module_receipt()
        bad = copy.deepcopy(rc)
        bad["provenance"]["artifacts"] = [a for a in bad["provenance"]["artifacts"]
                                          if a["role"] != "olean.private"]
        self.assertTrue(any("olean.private" in p and "omitted" in p
                            for p in self.check(bad).problems))

    def test_loaded_shard_marked_read_failed_refused(self):
        _, rc = self.module_receipt()
        bad = copy.deepcopy(rc)
        for art in bad["provenance"]["artifacts"]:
            if art["role"] == "olean.private":
                self.assertTrue(art["loaded"])
                art["hash_status"] = "read-failed: injected"
                art["sha256"] = None
        self.assertTrue(any("not hashed" in p for p in self.check(bad).problems))

    def test_wrong_artifact_path_refused(self):
        # identical bytes at another path: the digest alone cannot tell them apart
        other = self.out / "elsewhere"
        other.mkdir(exist_ok=True)
        for suffix in ("", ".server", ".private"):
            shutil.copyfile(str(self.olean("ExpV2Module")) + suffix,
                            str(self.olean("ExpV2Module", other)) + suffix)
        _, rc = self.module_receipt()
        result = self.check(rc, artifact=self.olean("ExpV2Module", other))
        self.assertTrue(any("requested_artifact" in p for p in result.problems))
        self.assertTrue(any("provenance names" in p for p in result.problems))
        # receipt claims the other file in provenance only
        bad = copy.deepcopy(rc)
        for art in bad["provenance"]["artifacts"]:
            if art["module"] == "ExpV2Module" and art["role"] == "olean":
                art["path"] = str(self.olean("ExpV2Module", other))
        self.assertTrue(any("provenance names" in p for p in self.check(bad).problems))

    def test_changed_private_shard_refused_and_changes_snapshot_identity(self):
        root = self.out / "mutable"
        root.mkdir(exist_ok=True)
        for suffix in ("", ".server", ".private"):
            shutil.copyfile(str(self.olean("ExpV2Module")) + suffix,
                            str(self.olean("ExpV2Module", root)) + suffix)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(root), str(self.out)])}
        olean = self.olean("ExpV2Module", root)
        _, rc = self.export("--pairs", "ExpV2Module", str(olean), env=env)
        self.assertEqual(self.check(rc, artifact=olean).problems, [])
        before = artifact_set_digest(olean)
        with open(str(olean) + ".private", "ab") as f:
            f.write(b"\0")
        result = self.check(rc, artifact=olean)
        self.assertTrue(any(".private" in p and "sha256" in p for p in result.problems))
        self.assertNotEqual(artifact_set_digest(olean), before)
        # the .olean alone is unchanged: an olean-only digest would reuse it
        self.assertEqual(rc["artifact_digest"], hashlib.sha256(olean.read_bytes()).hexdigest())

    def test_changed_shard_redirected_to_backup_refused(self):
        # Review of 2d559ba8: change M.olean.private, then point its receipt
        # entry at an unrelated backup holding the original bytes.
        root = self.out / "backup_case"
        root.mkdir(exist_ok=True)
        for suffix in ("", ".server", ".private"):
            shutil.copyfile(str(self.olean("ExpV2Module")) + suffix,
                            str(self.olean("ExpV2Module", root)) + suffix)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(root), str(self.out)])}
        olean = self.olean("ExpV2Module", root)
        for flags in ((), ("--hash-all-loaded",)):
            with self.subTest(flags=flags):
                _, rc = self.export("--pairs", *flags, "ExpV2Module", str(olean), env=env)
                good = self.check(rc, artifact=olean)
                self.assertEqual(good.problems, [])
                self.assertEqual(good.authenticated, bool(flags))
                private = Path(str(olean) + ".private")
                backup = root / f"unrelated-backup{len(flags)}.bin"
                shutil.copyfile(private, backup)
                original = private.read_bytes()
                private.write_bytes(original + b"\0")
                try:
                    forged = copy.deepcopy(rc)
                    for art in forged["provenance"]["artifacts"]:
                        if art["module"] == "ExpV2Module" and art["role"] == "olean.private":
                            art["path"] = str(backup)
                    result = self.check(forged, artifact=olean)
                    self.assertTrue(any("expected" in p and "olean.private" in p
                                        for p in result.problems), result.problems)
                    self.assertFalse(result.authenticated)
                finally:
                    private.write_bytes(original)

    def test_environment_authenticated_requires_validated_coverage(self):
        _, rc = self.module_receipt("--hash-all-loaded")
        self.assertTrue(rc["provenance"]["environment_authenticated"])
        result = self.check(rc)
        self.assertEqual(result.problems, [])
        self.assertTrue(result.authenticated)
        # a bare claim on a partial receipt is refused, not believed
        _, partial = self.module_receipt()
        forged = copy.deepcopy(partial)
        forged["provenance"]["environment_authenticated"] = True
        self.assertTrue(self.check(forged).problems)
        # one loaded module left unhashed breaks the claim
        bad = copy.deepcopy(rc)
        for art in bad["provenance"]["artifacts"]:
            if art["module"] == "Init.Prelude" and art["role"] == "olean":
                art["hash_status"] = "loaded-not-hashed"
                art["sha256"] = None
        result = self.check(bad)
        self.assertTrue(result.problems)
        self.assertFalse(result.authenticated)
        # partial provenance never satisfies a consumer that requires authentication
        self.assertTrue(self.check(partial, require_authenticated=True).problems)

    def test_env_query_receipt_names_loaded_artifact(self):
        proc = subprocess.run([str(EXE), "--env-query", "--module", "ExpV2Base",
                               "--decl", "ExpV2Base.hidden1"], capture_output=True,
                              text=True, env=self.env, timeout=600, check=False)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        (rc,) = parse_export_receipts(proc.stderr)
        self.assertEqual(validate_receipt(rc, module="ExpV2Base",
                                          artifact=self.olean("ExpV2Base")).problems, [])

    # -- F03 ------------------------------------------------------------------
    def census_of(self, recs, name):
        return {r["name"]: r for r in recs}[name]["axiom_census"]

    def test_theorem_on_theorem_not_an_axiom_dependency_scan(self):
        recs, rc = self.export("--pairs", "--scan-only", "--include-proofs",
                               "ExpV2Module", str(self.olean("ExpV2Module")))
        self.assertEqual(rc["extraction_mode"], "scan")
        census = self.census_of(recs, "ExpV2Module.usesPub")
        self.assertIn("ExpV2Module.pubThm", census["direct_syntactic_deps"])
        self.assertEqual(census["direct_axiom_deps"], [])
        self.assertEqual(census["unresolved_direct_deps"], [])
        # negative control: the module's real axiom-free theorem kinds come
        # from the private shard, so pubThm itself reads as a theorem
        self.assertEqual({r["name"]: r for r in recs}["ExpV2Module.pubThm"]["kind"], "theorem")

    def test_theorem_on_theorem_not_an_axiom_dependency_env(self):
        recs, rc = self.export("--pairs", "--include-proofs",
                               "ExpV2Module", str(self.olean("ExpV2Module")))
        self.assertEqual(rc["extraction_mode"], "environment")
        census = self.census_of(recs, "ExpV2Module.usesPub")
        self.assertIn("ExpV2Module.pubThm", census["direct_syntactic_deps"])
        self.assertEqual(census["direct_axiom_deps"], [])
        self.assertEqual(census["transitive_status"], "collected")

    def test_scan_without_private_shard_never_claims_stub_as_axiom(self):
        bare = self.out / "nopriv"
        bare.mkdir(exist_ok=True)
        for suffix in ("", ".server"):
            shutil.copyfile(str(self.olean("ExpV2Module")) + suffix,
                            str(self.olean("ExpV2Module", bare)) + suffix)
        recs, _ = self.export("--pairs", "--scan-only", "--include-proofs",
                              "ExpV2Module", str(self.olean("ExpV2Module", bare)))
        for rec in recs:
            census = rec["axiom_census"]
            self.assertNotIn("ExpV2Module.pubThm", census["direct_axiom_deps"], rec["name"])
        stub = {r["name"]: r for r in recs}["ExpV2Module.pubThm"]
        self.assertEqual(stub["kind_status"], "public-stub-unresolved")

    def test_production_discovery_uses_environment_mode(self):
        from aleph_ir.infrastructure import production_discovery as pd
        work = self.out / "pd"
        work.mkdir(exist_ok=True)
        text, rc, err = pd._export(self.out, [str(EXE)], "ExpV2Base",
                                   self.olean("ExpV2Base"), work / "x.jsonl",
                                   work / "x.log", self.env, True)
        self.assertEqual(err, "")
        self.assertEqual(rc["extraction_mode"], "environment")
        rows = [json.loads(line) for line in text.splitlines() if line.strip()]
        hidden = {r["name"]: r for r in rows}["ExpV2Base.hidden1"]
        self.assertEqual(hidden["axiom_census"]["transitive_status"], "collected")
        self.assertIsNone(receipt_problem(rc, "4.35", module="ExpV2Base",
                                          artifact=self.olean("ExpV2Base"),
                                          proof_policy="included"))

    # -- F04 ------------------------------------------------------------------
    def census_record(self):
        recs, rc = self.export("--pairs", "--include-proofs", "ExpV2Base",
                               str(self.olean("ExpV2Base")))
        rec = copy.deepcopy({r["name"]: r for r in recs}["ExpV2Base.hidden1"])
        rec["name"] = f"{NAMESPACE}.hidden1"
        return rec, rc

    def test_three_census_requires_all_evidence(self):
        rec, rc = self.census_record()
        axioms = rec["axiom_census"]["transitive_axioms"]
        self.assertEqual(axioms, ["ExpV2Base.customAx"])
        good = {"receipt_ok": True, "problems": []}
        attempt = {"theorem": "hidden1", "axioms": list(axioms)}
        vr._corroborate_export_census(attempt, rec, good)
        self.assertEqual(attempt["census_level"], vr.THREE_CENSUS)
        cases = {
            "no record": (None, good),
            "no receipt": (rec, {}),
            "invalid receipt": (rec, {"receipt_ok": False, "problems": ["digest"]}),
            "wrong identity": (dict(rec, name=f"{NAMESPACE}.other"), good),
            "malformed record": ({k: v for k, v in rec.items() if k != "safety"}, good),
            "bad version": (dict(rec, schema_version="2"), good),
        }
        for label, (record, evidence) in cases.items():
            with self.subTest(label):
                attempt = {"theorem": "hidden1", "axioms": list(axioms)}
                vr._corroborate_export_census(attempt, record, evidence)
                self.assertEqual(attempt["census_level"], vr.TWO_CENSUS)
                self.assertTrue(attempt["census_detail"])

    def test_census_disagreement_still_raises(self):
        rec, _ = self.census_record()
        attempt = {"theorem": "hidden1", "axioms": ["propext"]}
        with self.assertRaises(RuntimeError):
            vr._corroborate_export_census(attempt, rec, {"receipt_ok": True})

    def test_uncollected_census_raises_not_upgrades(self):
        rec, _ = self.census_record()
        rec["axiom_census"] = dict(rec["axiom_census"], transitive_status="incomplete-missing-constants")
        attempt = {"theorem": "hidden1", "axioms": ["ExpV2Base.customAx"]}
        with self.assertRaises(RuntimeError):
            vr._corroborate_export_census(attempt, rec, {"receipt_ok": True})

    def test_phase01_legacy_label_not_upgraded(self):
        v1 = {"module": "M", "source_file": "M.olean", "name": f"{NAMESPACE}.hidden1",
              "kind": "theorem", "level_params": [], "type_tree": ["sort", ["s", ["0"]]],
              "body_tree": None}
        attempt = {"theorem": "hidden1", "axioms": []}
        vr._corroborate_export_census(attempt, v1, {"legacy": True, "receipt_ok": True})
        self.assertEqual(attempt["census_level"], vr.LEGACY_TWO_CENSUS)


if __name__ == "__main__":
    unittest.main()
