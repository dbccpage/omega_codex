"""The Codex spine page stays in step with the DAG and its own data file."""
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import generate_codex_spine as gen  # noqa: E402


class CodexSpineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spine, cls.dag = gen.load()

    def test_spine_file_has_no_defects(self):
        self.assertEqual(gen.problems(self.spine, self.dag), [])

    def test_seven_rungs_each_with_an_exit_test(self):
        rungs = self.spine["rungs"]
        self.assertEqual([r["key"] for r in rungs], [f"R{i}" for i in range(1, 8)])
        for r in rungs:
            for field in ("exit_test", "forced", "admitted", "missing"):
                self.assertTrue(r[field].strip(), (r["key"], field))

    def test_every_node_id_named_in_a_rung_text_exists(self):
        import re
        known = {n["id"] for n in self.dag["nodes"]}
        for r in self.spine["rungs"]:
            text = " ".join(r[f] for f in ("forced", "admitted", "missing"))
            for node in re.findall(r"\b(?:DER|OWE|IMG|TFQ)-\d+\b", text):
                self.assertIn(node, known, (r["key"], node))

    def test_page_is_current(self):
        page = (ROOT / "docs/codex_spine.md").read_bytes().decode("utf-8").replace("\r\n", "\n")
        self.assertEqual(page, gen.render(self.spine, self.dag),
                         "run python3 scripts/generate_codex_spine.py")

    def test_unsorted_node_is_listed_not_refused(self):
        dag = json.loads(json.dumps(self.dag))
        dag["nodes"].append({"id": "DER-99999", "bucket": "DERIVED"})
        self.assertEqual(gen.problems(self.spine, dag), [])
        self.assertIn("DER-99999", gen.render(self.spine, dag).split("## Unsorted")[1])

    def test_assignment_to_a_missing_node_is_a_defect(self):
        spine = json.loads(json.dumps(self.spine))
        spine["assignments"]["DER-99999"] = "R1"
        self.assertTrue(gen.problems(spine, self.dag))

    def test_check_mode_passes(self):
        result = subprocess.run([sys.executable, str(ROOT / "scripts/generate_codex_spine.py"),
                                 "--check"], capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
