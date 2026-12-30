"""Phase 02 (TARGET 002): faithful native extraction, export-ir-v2.

AuthorityEffect: None.

Live tests against the compiled ``aleph-export-ir`` executable
(``lake build aleph-export-ir`` in ``fm/lean``; ``ALEPH_EXPORT_IR_BIN``
overrides) and the fixtures in ``tests/fixtures/export_ir_v2``, which are
compiled into a temporary directory with the ``lean`` on PATH.  Expected
values are written out by hand from the fixture sources; SHA-256 digests are
recomputed here with ``hashlib``, independently of the exporter.

Run:  python3 -m unittest tests.test_export_ir_v2_phase02 -v
"""
from __future__ import annotations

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

from aleph_ir.domain import export_ir_v2 as v2  # noqa: E402
from aleph_ir.domain.export_receipt import SCHEMA as RECEIPT_SCHEMA, parse_export_receipts  # noqa: E402
from aleph_ir.domain.ir import DeclRecord  # noqa: E402
from aleph_ir.infrastructure import export_ir_exe  # noqa: E402

FIXTURES = Path(__file__).resolve().parent / "fixtures" / "export_ir_v2"
ORDER = ["ExpV2Base", "ExpV2Mid", "ExpV2Top", "ExpV2Attrs", "ExpV2Module", "ExpV2Deep"]



def _native():
    try:
        return export_ir_exe.locate_native_exporter()
    except export_ir_exe.ExporterUnavailable:
        return None


EXE = _native()
LEAN = shutil.which("lean")
SKIP = None if EXE and LEAN else (
    "environment: needs `lean` on PATH and `lake build aleph-export-ir` in fm/lean")


def run_export(args, exe=None, env=None):
    cmd = [str(exe or EXE), *args]
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=600, check=False)
    records = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    return proc.returncode, records, parse_export_receipts(proc.stderr), proc.stderr


def by_name(records):
    return {r["name"]: r for r in records}


@unittest.skipIf(SKIP, SKIP or "")
class Phase02Fixtures(unittest.TestCase):
    tmp: tempfile.TemporaryDirectory
    out: Path

    @classmethod
    def setUpClass(cls):
        # json.loads of the depth-2000 fixture; restored in tearDownClass so
        # other test modules keep their own recursion behaviour.
        cls.old_limit = sys.getrecursionlimit()
        sys.setrecursionlimit(max(cls.old_limit, 20000))
        cls.tmp = tempfile.TemporaryDirectory(prefix="export-ir-v2-")
        cls.out = Path(cls.tmp.name)
        env = {**os.environ, "LEAN_PATH": str(cls.out)}
        for mod in ORDER:
            proc = subprocess.run(
                [LEAN, "-o", str(cls.out / f"{mod}.olean"), str(FIXTURES / f"{mod}.lean")],
                capture_output=True, text=True, env=env, timeout=600, check=False)
            if proc.returncode != 0:
                raise RuntimeError(f"fixture {mod} failed to compile: {proc.stdout}{proc.stderr}")
        cls.env = {**os.environ, "LEAN_PATH": str(cls.out)}
        cls.cache = {}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()
        sys.setrecursionlimit(cls.old_limit)

    def olean(self, mod):
        return str(self.out / f"{mod}.olean")

    def env_export(self, mod, *flags):
        key = (mod, flags)
        if key not in self.cache:
            rc, recs, receipts, err = run_export(["--pairs", *flags, mod, self.olean(mod)], env=self.env)
            self.assertEqual(rc, 0, err[-2000:])
            self.cache[key] = (recs, receipts)
        return self.cache[key]

    # -- schema --------------------------------------------------------------
    def test_every_record_satisfies_v2_contract(self):
        for mod in ("ExpV2Top", "ExpV2Attrs"):
            recs, receipts = self.env_export(mod, "--include-proofs")
            self.assertTrue(recs)
            for r in recs:
                self.assertEqual(v2.check_record_schema(r), 2, r["name"])
            self.assertEqual(len(receipts), 1)
            rc = receipts[0]
            self.assertEqual(rc["schema"], RECEIPT_SCHEMA)
            self.assertEqual(rc["record_schema"], v2.RECORD_SCHEMA)
            self.assertEqual(rc["extraction_mode"], "environment")
            self.assertEqual(rc["records_emitted"], len(recs))
            self.assertEqual(rc["provenance"]["exporter_mode"], "native")

    def test_module_imports_in_receipt(self):
        _, receipts = self.env_export("ExpV2Top")
        imports = receipts[0]["module_imports"]
        # Lean 4.35 records the implicit `Init` twice (plain and meta); kept as read.
        self.assertEqual([(i["module"], i["is_meta"]) for i in imports],
                         [("Init", False), ("Init", True), ("ExpV2Mid", False)])
        rc, _, scan, err = run_export(["--pairs", "--scan-only", "ExpV2Top", self.olean("ExpV2Top")])
        self.assertEqual(rc, 0, err)
        self.assertEqual(scan[0]["module_imports"], receipts[0]["module_imports"])

    # -- census --------------------------------------------------------------
    def census(self, name):
        recs, _ = self.env_export("ExpV2Top", "--include-proofs")
        return by_name(recs)[name]["axiom_census"]

    def test_census_negative_controls(self):
        expect = {
            "ExpV2Top.constructive": [],
            "ExpV2Top.constructiveDef": [],
            "ExpV2Top.classical": ["Classical.choice", "Quot.sound", "propext"],
            "ExpV2Top.withSorry": ["sorryAx"],
            "ExpV2Top.hidden3": ["ExpV2Base.customAx"],
            "ExpV2Top.shadowed": ["Fake.Classical.choice", "Fake.propext"],
        }
        for name, axioms in expect.items():
            c = self.census(name)
            self.assertEqual(c["transitive_status"], "collected", name)
            self.assertEqual(c["transitive_axioms"], axioms, name)
        # custom axiom hidden behind three declarations in three modules:
        # not a direct axiom dependency, still in the transitive census.
        self.assertEqual(self.census("ExpV2Top.hidden3")["direct_axiom_deps"], [])
        native = self.census("ExpV2Top.nativeDec")["transitive_axioms"]
        self.assertEqual(len(native), 1)
        self.assertIn("_native", native[0])
        # shadowed names are not the standard axioms
        self.assertNotIn("propext", self.census("ExpV2Top.shadowed")["transitive_axioms"])

    def test_census_consumer_helper(self):
        recs, _ = self.env_export("ExpV2Top", "--include-proofs")
        r = by_name(recs)["ExpV2Top.withSorry"]
        self.assertEqual(v2.transitive_axioms(r), ["sorryAx"])

    def test_axiom_kind_in_env_mode(self):
        recs, _ = self.env_export("ExpV2Base")
        r = by_name(recs)["ExpV2Base.customAx"]
        self.assertEqual((r["kind"], r["kind_status"]), ("axiom", "extracted"))
        self.assertEqual(r["axiom_census"]["transitive_axioms"], ["ExpV2Base.customAx"])

    # -- attributes ----------------------------------------------------------
    def attrs(self, name):
        recs, _ = self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")
        return by_name(recs)[name]["attributes"]

    def test_attributes_survive(self):
        boxof = self.attrs("ExpV2Attrs.boxOf")
        self.assertEqual(boxof["status"], "queried")
        self.assertTrue(boxof["coe"])
        inst = self.attrs("ExpV2Attrs.instPointedBool")["instance"]
        self.assertEqual([e["priority"] for e in inst], [50])
        self.assertEqual([e["priority"] for e in self.attrs("ExpV2Attrs.instPointedNat")["instance"]], [1000])
        self.assertTrue(self.attrs("ExpV2Attrs.Pair.ext")["ext"])
        simp_prios = json.dumps(self.attrs_all_simp())
        self.assertIn("1234", simp_prios)

    def attrs_all_simp(self):
        recs, _ = self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")
        return [r["attributes"]["simp"] for r in recs if r["attributes"]["simp"]]

    def test_reducibility_attributes(self):
        names = by_name(self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")[0])
        reducible = [n for n, r in names.items() if r["attributes"]["reducible"]]
        irreducible = [n for n, r in names.items() if r["attributes"]["irreducible"]]
        self.assertTrue(reducible)
        self.assertTrue(irreducible)
        self.assertTrue(set(reducible).isdisjoint(irreducible))

    def test_scan_mode_attributes_not_queried(self):
        rc, recs, receipts, err = run_export(["--pairs", "--scan-only", "ExpV2Attrs", self.olean("ExpV2Attrs")])
        self.assertEqual(rc, 0, err)
        self.assertEqual(receipts[0]["extraction_mode"], "scan")
        for r in recs:
            self.assertEqual(r["attributes"]["status"], "not-queried")
            self.assertEqual(r["axiom_census"]["transitive_status"], "not-collected-scan-mode")
            self.assertIsNone(v2.has_rewriting_attributes(r))
            with self.assertRaises(v2.UnsupportedRecordAuthority):
                v2.transitive_axioms(r)

    # -- declaration kinds ---------------------------------------------------
    def test_kind_metadata(self):
        recs = by_name(self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")[0])
        self.assertEqual(recs["ExpV2Attrs.opaqueConst"]["kind"], "opaque")
        self.assertEqual(recs["ExpV2Attrs.Tree"]["kind"], "inductive")
        self.assertEqual(recs["ExpV2Attrs.Tree.rec"]["kind"], "recursor")
        rules = recs["ExpV2Attrs.Tree.rec"]["extra"]["rules"]
        self.assertTrue(rules and all("rhs" in r and "rhs_deps" in r for r in rules))
        self.assertTrue(recs["ExpV2Attrs.Tree.rec"]["deps_rules"])
        self.assertEqual(recs["ExpV2Attrs.polyConst"]["level_params"], ["u", "v"])
        self.assertEqual(sorted(recs["ExpV2Attrs.isEven"]["mutual_group"]),
                         ["ExpV2Attrs.isEven", "ExpV2Attrs.isOdd"])
        self.assertEqual(sorted(recs["ExpV2Attrs.Even"]["mutual_group"]),
                         ["ExpV2Attrs.Even", "ExpV2Attrs.Odd"])

    def test_private_theorem_is_theorem(self):
        recs, _ = self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")
        secret = [r for r in recs if r["name"].endswith("secret") and r["is_private_name"]]
        self.assertEqual(len(secret), 1)
        self.assertEqual((secret[0]["kind"], secret[0]["body_status"]), ("theorem", "extracted"))

    def test_proof_policy_omits_but_keeps_value_deps(self):
        recs = by_name(self.env_export("ExpV2Top")[0])
        r = recs["ExpV2Top.hidden3"]
        self.assertIsNone(r["body_tree"])
        self.assertEqual(r["body_status"], "omitted-policy")
        self.assertEqual(r["deps_value_status"], "complete")
        self.assertIn("ExpV2Mid.hidden2", r["deps_value"])

    # -- module system: private shards ---------------------------------------
    def test_module_env_mode_kinds(self):
        recs = by_name(self.env_export("ExpV2Module", "--include-proofs", "--include-internal")[0])
        self.assertEqual(recs["ExpV2Module.pubThm"]["kind"], "theorem")
        self.assertEqual(recs["ExpV2Module.usesPriv"]["kind"], "theorem")
        self.assertEqual(recs["ExpV2Module.pubDef"]["kind"], "def")
        priv = [r for r in recs.values() if r["name"].endswith("privThm")]
        self.assertEqual([r["kind"] for r in priv], ["theorem"])

    def test_module_scan_without_private_shard_is_unresolved_not_axiom(self):
        with tempfile.TemporaryDirectory() as d:
            for suffix in (".olean", ".olean.server"):
                shutil.copy(self.olean("ExpV2Module") + suffix[len(".olean"):], Path(d) / f"ExpV2Module{suffix}")
            path = str(Path(d) / "ExpV2Module.olean")
            rc, recs, receipts, err = run_export(["--pairs", "--scan-only", "ExpV2Module", path])
            self.assertEqual(rc, 0, err)
        recs = by_name(recs)
        for name in ("ExpV2Module.pubThm", "ExpV2Module.pubDef", "ExpV2Module.usesPriv"):
            r = recs[name]
            self.assertEqual(r["kind_status"], "public-stub-unresolved", name)
            self.assertEqual(r["body_status"], "unavailable", name)
            self.assertEqual(v2.consumer_kind(r), v2.UNRESOLVED_KIND)
            self.assertEqual(DeclRecord.from_json(r).kind, "unresolved")
        self.assertEqual(recs["ExpV2Module.exposedDef"]["kind"], "def")
        arts = {a["role"]: a for a in receipts[0]["provenance"]["artifacts"]}
        self.assertEqual(arts["olean.private"]["hash_status"], "absent")

    def test_module_scan_with_private_shard(self):
        rc, recs, _, err = run_export(["--pairs", "--scan-only", "--include-internal",
                                       "ExpV2Module", self.olean("ExpV2Module")])
        self.assertEqual(rc, 0, err)
        kinds = {r["name"]: (r["kind"], r["kind_status"]) for r in recs}
        self.assertEqual(kinds["ExpV2Module.pubThm"], ("theorem", "extracted"))
        self.assertEqual(kinds["ExpV2Module.pubDef"], ("def", "extracted"))

    # -- depth ----------------------------------------------------------------
    def test_deep_expressions(self):
        recs = by_name(self.env_export("ExpV2Deep", "--include-proofs")[0])
        app = recs["ExpV2Deep.deepApp"]
        self.assertGreaterEqual(app["tree_stats"]["body"]["max_depth"], 2000)
        self.assertEqual(app["deps_body"], ["Nat.succ", "Nat.zero"])
        depth, t = 0, app["body_tree"]
        while isinstance(t, list) and t and t[0] == "@":
            depth, t = depth + 1, t[2]
        self.assertEqual(depth, 2000)
        lam = recs["ExpV2Deep.deepLam"]
        self.assertGreaterEqual(lam["tree_stats"]["type"]["max_depth"], 1600)
        self.assertEqual(len(lam["body_binders"]), 1600)
        self.assertEqual({k for _, k in lam["body_binders"]}, {0, 1, 2})
        let = recs["ExpV2Deep.deepLet"]
        self.assertGreaterEqual(let["tree_stats"]["body"]["max_depth"], 1600)
        self.assertEqual(recs["ExpV2Deep.withMData"]["tree_stats"]["body"]["mdata_erased"], 1)
        # serialization round trip
        again = json.loads(json.dumps(app))
        self.assertEqual(again["body_tree"], app["body_tree"])

    # -- provenance ----------------------------------------------------------
    def test_sha256_recomputed_independently(self):
        _, receipts = self.env_export("ExpV2Top")
        rc = receipts[0]
        with open(self.olean("ExpV2Top"), "rb") as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        self.assertEqual(rc["artifact_digest"], digest)
        self.assertEqual(rc["artifact_digest_alg"], "sha256")
        self.assertEqual(export_ir_exe.provenance_problems(rc, "ExpV2Top"), [])
        self.assertFalse(rc["provenance"]["environment_authenticated"])

    def test_changed_artifact_invalidates_receipt(self):
        with tempfile.TemporaryDirectory() as d:
            for mod in ("ExpV2Base", "ExpV2Mid"):
                shutil.copy(self.olean(mod), Path(d) / f"{mod}.olean")
            path = Path(d) / "ExpV2Mid.olean"
            rc, _, receipts, err = run_export(["--pairs", "ExpV2Mid", str(path)])
            self.assertEqual(rc, 0, err)
            self.assertEqual(export_ir_exe.provenance_problems(receipts[0], "ExpV2Mid"), [])
            with open(path, "ab") as f:
                f.write(b"\0")
            problems = export_ir_exe.provenance_problems(receipts[0], "ExpV2Mid")
            self.assertEqual(len(problems), 1)
            self.assertIn("sha256", problems[0])

    def test_module_path_mismatch_refused(self):
        rc, recs, receipts, _ = run_export(["--pairs", "ExpV2Mid", self.olean("ExpV2Top")], env=self.env)
        self.assertEqual(recs, [])
        self.assertEqual(receipts[0]["process_outcome"], "failed-module-path-mismatch")

    def test_env_or_scan_records_fallback(self):
        with tempfile.TemporaryDirectory() as d:
            shutil.copy(self.olean("ExpV2Mid"), Path(d) / "ExpV2Mid.olean")
            rc, recs, receipts, err = run_export(
                ["--pairs", "--env-or-scan", "ExpV2Mid", str(Path(d) / "ExpV2Mid.olean")])
        self.assertEqual(rc, 0, err)
        self.assertEqual(receipts[0]["extraction_mode"], "scan")
        self.assertIn("environment_error", receipts[0])
        self.assertTrue(recs)

    # -- F01: archive projection round trip -----------------------------------
    def test_archive_pack_unpack_verify_with_real_v2_records(self):
        from aleph_ir.infrastructure import production_archive as pa
        recs, _ = self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")
        archive, _account, _blob = pa.pack_records(recs)
        unpacked = pa.unpack_records(archive)
        self.assertEqual(len(unpacked), len(recs))
        self.assertTrue(all(r["projection"] == pa.ARCHIVE_PROJECTION for r in unpacked))
        self.assertEqual([r["name"] for r in unpacked], [r["name"] for r in recs])
        # a projection is not an export record and is never read as one
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            v2.check_record_schema(unpacked[0])
        with tempfile.TemporaryDirectory() as d:
            apath, rpath = Path(d) / "a.json", Path(d) / "ref.jsonl"
            apath.write_text(json.dumps(archive))
            rpath.write_text("".join(json.dumps(r) + "\n" for r in recs))
            report = pa.verify_archive(apath, rpath)
            self.assertTrue(report["ok"], report)
            self.assertTrue(report["record_reconstruction"])
            # negative control: one changed declaration in the archive
            bad = json.loads(json.dumps(archive))
            target = next(dc for dc in bad["declarations"] if dc.get("kind") == "theorem")
            target["kind"] = "def"
            apath.write_text(json.dumps(bad))
            report = pa.verify_archive(apath, rpath)
            self.assertFalse(report["ok"])
            self.assertIn("record-mismatch", report["reasons"])
            # negative control: a projection claiming another schema version
            bad = json.loads(json.dumps(archive))
            bad["declarations"][0]["schema_version"] = 3
            apath.write_text(json.dumps(bad))
            self.assertFalse(pa.verify_archive(apath, rpath)["ok"])

    def test_archive_projects_public_stub_as_unresolved(self):
        from aleph_ir.infrastructure import production_archive as pa
        with tempfile.TemporaryDirectory() as d:
            for suffix in (".olean", ".olean.server"):
                shutil.copy(self.olean("ExpV2Module") + suffix[len(".olean"):], Path(d) / f"ExpV2Module{suffix}")
            rc, recs, _, err = run_export(["--pairs", "--scan-only", "ExpV2Module", str(Path(d) / "ExpV2Module.olean")])
        self.assertEqual(rc, 0, err)
        proj = {r["name"]: r for r in pa.unpack_records(pa.pack_records(recs)[0])}
        self.assertEqual(proj["ExpV2Module.pubThm"]["kind"], "unresolved")

    # -- native vs interpreted -------------------------------------------------
    def test_interpreted_parity(self):
        cmd = export_ir_exe.exporter_command(interpreted=True, lean_bin=LEAN)
        args = ["--pairs", "--include-proofs", "--include-internal", "ExpV2Attrs", self.olean("ExpV2Attrs")]
        proc = subprocess.run([*cmd, *args], capture_output=True, text=True, env=self.env,
                              timeout=900, check=False)
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        interp = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
        native, receipts = self.env_export("ExpV2Attrs", "--include-proofs", "--include-internal")
        self.assertEqual(interp, native)
        self.assertEqual(parse_export_receipts(proc.stderr)[0]["provenance"]["exporter_mode"], "interpreted")


class ConsumerRefusal(unittest.TestCase):
    """Pure checks: consumers refuse authority a record does not carry."""

    def base(self, **kw):
        # a complete, valid v2 axiom record (shared contract fixture), then overrides
        cases = json.loads((FIXTURES / "schema_contract_cases.json").read_text(encoding="utf-8"))
        rec = dict(cases["bases"]["stub"], module="M", source_file="M.olean", name="M.x",
                   kind_status="extracted", body_status="not-applicable",
                   deps_value_status="not-applicable")
        rec.update(kw)
        return rec

    def test_unknown_version_refused(self):
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            DeclRecord.from_json(self.base(schema_version=3))

    def test_missing_field_refused(self):
        rec = self.base()
        del rec["axiom_census"]
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            v2.check_record_schema(rec)

    def test_unknown_kind_status_refused(self):
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            v2.check_record_schema(self.base(kind_status="guessed"))

    def test_v2_fields_kept_not_dropped(self):
        rec = self.base(axiom_census={"transitive_status": "collected", "transitive_axioms": ["M.x"]})
        d = DeclRecord.from_json(rec)
        self.assertEqual(d.export_v2["axiom_census"]["transitive_axioms"], ["M.x"])
        self.assertEqual(DeclRecord.from_json(d.to_json()).export_v2["axiom_census"],
                         rec["axiom_census"])

    def test_v1_record_unchanged(self):
        d = DeclRecord.from_json({"module": "M", "name": "M.x", "kind": "axiom", "type_tree": ["sort", ["0"]]})
        self.assertEqual(d.kind, "axiom")
        self.assertNotIn("export_v2", d.to_json())
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            v2.transitive_axioms({"name": "M.x"})

    def test_incomplete_census_refused(self):
        rec = self.base(axiom_census={"transitive_status": "incomplete-missing-constants",
                                      "transitive_axioms": []})
        with self.assertRaises(v2.UnsupportedRecordAuthority):
            v2.transitive_axioms(rec)

    def test_schema_normalizer_marks_stub_unresolved(self):
        from aleph_ir.domain.schemas import normalize_declaration_row
        row = normalize_declaration_row(self.base(kind_status="public-stub-unresolved",
                                                  body_status="unavailable",
                                                  deps_value_status="unavailable"))
        self.assertEqual(row["kind"], "unresolved")


if __name__ == "__main__":
    unittest.main()
