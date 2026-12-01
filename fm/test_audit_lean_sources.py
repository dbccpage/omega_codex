"""Regression controls for the two Cosmos gate escapes reviewed on PR 722."""
import json
import tempfile
import unittest
from pathlib import Path

from audit_lean_sources import PACKAGE, check_lake_roots, check_review_inputs


class CosmosAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
        cls.graph_path = PACKAGE / cls.manifest["graph"]

    def test_replay_must_be_in_its_built_target(self):
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for old, new in [
                ('  "RegimeAndColon",', ''),
                ('name = "SpineReplays"', 'name = "SpineReplays"\nglobs = ["RegimeAndColon.+"]'),
            ]:
                with self.subTest(new=new):
                    (package / "lakefile.toml").write_text(config.replace(old, new), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "SpineReplays.*RegimeAndColon"):
                        check_lake_roots(package, self.manifest)

    def test_default_libraries_build_lean_artifacts(self):
        config = (PACKAGE / "lakefile.toml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            package = Path(tmp)
            for target in ("CosmosCheckpoint", "SpineReplays"):
                name = f'name = "{target}"'
                for facets in ("[]", '["leanArts"]'):
                    with self.subTest(target=target, facets=facets):
                        (package / "lakefile.toml").write_text(
                            config.replace(name, name + "\ndefaultFacets = " + facets), encoding="utf-8"
                        )
                        if facets == "[]":
                            with self.assertRaisesRegex(ValueError, f"{target}.*leanArts"):
                                check_lake_roots(package, self.manifest)
                        else:
                            check_lake_roots(package, self.manifest)

    def test_incoming_review_requires_its_source_member(self):
        graph = json.loads(self.graph_path.read_bytes())
        incoming = graph["nodes"][12]["reviewed_v1_incoming"]
        source = incoming.pop("source")
        for malformed in (incoming, {**incoming, "sourc": source}, [source], None):
            with self.subTest(malformed=malformed):
                graph["nodes"][12]["reviewed_v1_incoming"] = malformed
                with self.assertRaisesRegex(ValueError, r"nodes\[12\]\.reviewed_v1_incoming\.source"):
                    check_review_inputs(self.graph_path.parent, graph)

    def test_malformed_citation_reports_its_slot(self):
        graph = json.loads(self.graph_path.read_bytes())
        refs = graph["bridges"]["F2|D4|bridge_owed"]["prior_checks"]
        original = refs[0]
        for bad in [original.replace(".json#", ".jsn#"), original.split("#")[0], None]:
            with self.subTest(bad=bad):
                refs[0] = bad
                with self.assertRaisesRegex(ValueError, r"prior_checks\[0\]"):
                    check_review_inputs(self.graph_path.parent, graph)


if __name__ == "__main__":
    unittest.main()
