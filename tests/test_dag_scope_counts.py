"""The prose counts in the DAG summary must agree with the DAG itself.

`claim_hygiene_scope` in dag/derivation_dag.json and the summary lines of dag/README.md
state how many nodes, edges, modules and theorems the graph has.  The validator checks
those strings for forbidden terms only, so they went stale each time nodes were added.
This test recomputes the figures from the JSON and fails when a stated figure differs.
"""
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def _facts():
    dag = json.loads((ROOT / "dag" / "derivation_dag.json").read_text(encoding="utf-8"))
    nodes = dag["nodes"]
    edges = dag["edges"]
    modules = dag["lean_inventory"]
    bucket = lambda name: sum(1 for n in nodes if n["bucket"] == name)
    detail = lambda name: sum(1 for n in nodes if n.get("status_detail") == name)
    theorems = sum(m["theorems_checked"] for m in modules)
    return dag, {
        "nodes": len(nodes),
        "derived": bucket("DERIVED"),
        "owed": bucket("OWED"),
        "imagined": bucket("IMAGINED"),
        "open": detail("OPEN_PROOF_OBLIGATION"),
        "der": sum(1 for n in nodes if n["bucket"] == "DERIVED" and n["id"].startswith("DER-")),
        "tfq": sum(1 for n in nodes if n["bucket"] == "DERIVED" and n["id"].startswith("TFQ-")),
        "edges": len(edges),
        "admission_edges": sum(1 for e in edges if e.get("kind") == "requires_admission"),
        "modules": len(modules),
        "theorems": theorems,
        "conditional": sorted(
            n["id"] for n in nodes if n.get("status_detail") == "DERIVED_CONDITIONALLY"
        ),
    }


class DagScopeCounts(unittest.TestCase):
    def setUp(self):
        self.dag, self.f = _facts()
        self.readme = (ROOT / "dag" / "README.md").read_text(encoding="utf-8")

    def _expect(self, text, pattern, *keys):
        found = re.search(pattern, text)
        self.assertIsNotNone(found, f"pattern not found: {pattern}")
        stated = tuple(int(g) for g in found.groups())
        actual = tuple(self.f[k] for k in keys)
        self.assertEqual(stated, actual, f"{keys}: text says {stated}, the DAG has {actual}")

    def test_buckets_block(self):
        for name, key in (("DERIVED", "derived"), ("OWED", "owed"), ("IMAGINED", "imagined")):
            self.assertEqual(self.dag["buckets"][name]["count"], self.f[key])

    def test_claim_hygiene_scope(self):
        scope = self.dag["claim_hygiene_scope"]
        self._expect(
            scope["supports"],
            r"separating (\d+) derived results \(checked by (\d+) constructive Lean 4\.33\.0 "
            r"theorems across (\d+) modules",
            "derived", "theorems", "modules",
        )
        self._expect(
            scope["supports"],
            r"(\d+) explicit admissions and open bridge obligations, and (\d+) planned",
            "owed", "imagined",
        )
        self._expect(scope["does_not_support"], r"the (\d+) open proof obligations", "open")
        self._expect(
            scope["narrowest_defensible_claim"],
            r"(\d+)-node derivation DAG is explicitly typed as DERIVED \((\d+)\), OWED \((\d+)\), "
            r"or IMAGINED \((\d+)\), all (\d+) theorems across (\d+) Lean modules",
            "nodes", "derived", "owed", "imagined", "theorems", "modules",
        )

    def test_readme_summary(self):
        self._expect(
            self.readme,
            r"`DERIVED` \((\d+) nodes: (\d+) `DER-\*` and (\d+) `TFQ-\*`\)",
            "derived", "der", "tfq",
        )
        self._expect(
            self.readme,
            r"`lean4/`, (\d+) theorems across (\d+) modules with SHA-256",
            "theorems", "modules",
        )
        self._expect(
            self.readme,
            r": (\d+) nodes \((\d+) `DERIVED`, (\d+) `OWED`, (\d+) `IMAGINED`\), (\d+) edges "
            r"\((\d+) `requires_admission`\), and a `lean_inventory` of (\d+) modules with "
            r"(\d+) theorems",
            "nodes", "derived", "owed", "imagined", "edges", "admission_edges", "modules",
            "theorems",
        )
        self._expect(
            self.readme,
            r"all (\d+) nodes and (\d+) directed edges \((\d+) `requires_admission` edges\)",
            "nodes", "edges", "admission_edges",
        )
        self._expect(
            self.readme,
            r"across all (\d+) Lean modules \(`(\d+)` total theorems\)",
            "modules", "theorems",
        )

    def test_readme_conditional_list(self):
        found = re.search(r"model assumption \(([^)]*)\) carry `status_detail", self.readme)
        self.assertIsNotNone(found)
        stated = sorted(re.findall(r"`([A-Z]+-\d+)`", found.group(1)))
        self.assertEqual(stated, self.f["conditional"])

    def test_readme_conditional_bridges(self):
        """The bridge list in the same sentence names every open-obligation provider."""
        found = re.search(r"from their upstream `OWED` bridge nodes \(([^)]*)\)", self.readme)
        self.assertIsNotNone(found)
        stated = sorted(re.findall(r"`([A-Z]+-\d+)`", found.group(1)))
        detail = {n["id"]: n.get("status_detail") for n in self.dag["nodes"]}
        conditional = set(self.f["conditional"])
        actual = sorted({
            e["from"] for e in self.dag["edges"]
            if e["to"] in conditional and e["kind"] == "requires_admission"
            and detail.get(e["from"]) == "OPEN_PROOF_OBLIGATION"
        })
        self.assertEqual(stated, actual)


if __name__ == "__main__":
    unittest.main()
