import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from aleph_ir.infrastructure.declaration_audit import PACKAGE, SCHEMA, audit, audit_groups, discover
from aleph_ir.use_cases.declaration_search import audited_names, search_receipt


class DeclarationAuditTest(unittest.TestCase):
    def test_source_classes_and_entrypoint_scopes(self):
        files = {
            "lean/DemandCheck.lean": "import lean.Common\n",
            "lean/ExportIR.lean": "import lean.Common\n",
            "lean/Common.lean": "",
            "pilot/evidence/Bridge.lean": "import Aleph.Old\n",
            "tests/fixtures/Control.lean": "",
            "declaration_tools/Probe.lean": "",
            ".lake/packages/Dependency.lean": "",
        }
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name, content in files.items():
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(content, encoding="utf-8")
            sources = discover(root)
        self.assertEqual(len(sources), 5)
        self.assertEqual({s.module: s.imports for s in sources}["lean.DemandCheck"], ("lean.Common",))
        groups = dict(audit_groups(sources))
        self.assertEqual(groups["live:lean.DemandCheck"], ["lean.Common", "lean.DemandCheck"])
        self.assertEqual(groups["live:lean.ExportIR"], ["lean.Common", "lean.ExportIR"])
        self.assertEqual(groups["fixtures"], ["tests.fixtures.Control"])
        self.assertEqual(groups["historical:pilot.evidence.Bridge"], ["pilot.evidence.Bridge"])

    def test_live_aleph_ir_package_discovery(self):
        sources = discover(PACKAGE)
        by_cat = {"live": 0, "fixture": 0, "historical": 0}
        for src in sources:
            by_cat[src.category] += 1
        live_names = {src.module for src in sources if src.category == "live"}
        self.assertTrue({"DemandCheck", "ExportIR", "ReconstructIR"}.issubset(live_names))
        self.assertGreaterEqual(by_cat["live"], 5)
        self.assertEqual(by_cat["fixture"], 9)
        self.assertEqual(by_cat["historical"], 2)
        self.assertEqual(sum(by_cat.values()), len(sources))
        self.assertTrue(all("DeclarationTools" not in src.path.parts for src in sources))

    def test_search_joins_names_only_in_complete_graphs(self):
        report = {"schema": SCHEMA, "groups": [{
            "name": "live",
            "graph": {"status": "complete", "result": [{
                "module": "Example",
                "declarations": [{
                    "name": "Example.result", "proof": [], "value": [],
                    "signature": [{"name": "Nat.add", "module": "Init.Prelude"}],
                }],
            }]},
        }, {"name": "unavailable", "graph": {"status": "failed"}}]}
        item = SimpleNamespace(id=17, primary_declaration=SimpleNamespace(lean_name="Nat.add"),
                               source_file="Init/Prelude.lean", range_start_line=5,
                               statement_text="protected def Nat.add")
        response = SimpleNamespace(query="natural addition", packages_applied=["Init"], results=[item])
        receipt = search_receipt(response, audited_names(report), limit=10)
        self.assertEqual(receipt["authority_effect"], "None")
        self.assertEqual(receipt["leads"][0]["rank"], 1)
        self.assertEqual(receipt["leads"][0]["audit_name_matches"],
                         [{"group": "live", "role": "signature", "module": "Init.Prelude"}])
        self.assertEqual(search_receipt(response, {}, 1)["leads"][0]["audit_name_matches"], [])

    @unittest.skipUnless(os.getenv("ALEPH_AUDIT_TEST_LEAN_PATH"), "requires built Lean 4.35 audit dependencies")
    def test_upstream_graph_and_duplicate_linter_on_kernel_inputs(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            root = directory / "fixture"
            root.mkdir()
            (root / "First.lean").write_text(
                "namespace AuditControl\n"
                "theorem left (n : Nat) (h : True) : n + 0 = n := by cases h; rfl\n"
                "end AuditControl\n", encoding="utf-8")
            (root / "Second.lean").write_text(
                "import First\nnamespace AuditControl\n"
                "theorem right (h : True) (n : Nat) : n + 0 = n := by cases h; exact Nat.add_zero n\n"
                "end AuditControl\n", encoding="utf-8")
            out = directory / "result.json"
            self.assertTrue(audit(root, out, lean="lean", lake="lake",
                                  dependency_path=os.environ["ALEPH_AUDIT_TEST_LEAN_PATH"], timeout=120))
            group, = json.loads(out.read_text(encoding="utf-8"))["groups"]
        modules = {m["module"]: m for m in group["graph"]["result"]}
        self.assertIn("First", modules["Second"]["imports"])
        self.assertEqual(modules["First"]["affected_modules"], ["First", "Second"])
        proof = next(d["proof"] for d in modules["Second"]["declarations"]
                     if d["name"] == "AuditControl.right")
        self.assertIn("Nat.add_zero", {d["name"] for d in proof})
        clusters = [{d["name"] for d in c} for c in group["duplicates"]["result"]["theorems"]]
        self.assertIn({"AuditControl.left", "AuditControl.right"}, clusters)
