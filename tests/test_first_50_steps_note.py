"""Checks on research/cosmos_beginning/FIRST_50_STEPS.md.

The note orders 50 steps after DER-333 and cites existing nodes for them. These tests bind
the note to the repository: the table and its counts, every cited DAG id, every cited Lean
name, and the numbers it quotes from the receipt of DER-333. They do not check the reading
order itself, which is the note's and is not a DAG status.
"""
from __future__ import annotations

import importlib.util
import json
import os
import re
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NOTE = ROOT / "research/cosmos_beginning/FIRST_50_STEPS.md"
DAG = ROOT / "dag/derivation_dag.json"
NODE = "DER-333"
MODULE_FILE = ROOT / "lean4/WitnessedDifference/Beginning.lean"
RECEIPT = ROOT / "docs/wdp_beginning_verification.json"

TAGS = ("ADMIT", "FORCED", "TIE", "PRICED")
TAG_COUNTS = {"ADMIT": 12, "FORCED": 33, "TIE": 3, "PRICED": 2}
TIE_STEPS = (14, 32, 43)
PRICED_STEPS = (13, 25)
# Bill line -> step at which it is admitted (section 5 of the note).
BILL = {"B1": 1, "B2": 2, "B3": 15, "B4": 19, "B5": 22, "B6": 29, "B7": 30, "B8": 34,
        "B9": 38, "B10": 40, "B11": 42, "B12": 45}

# Backticked words of the note that are not Lean declarations, each with the reason.
NOT_DECLARATIONS = {
    "Bool": "host type",
    "propext": "host axiom",
    "Quot.sound": "host axiom",
    "Oc": "variable of the note: the occurrence sort",
    "V": "variable of the note: the place sort",
    "X": "variable of the note: a carrier",
    "o": "variable of the note: a token",
    "Occurred": "structure field of DER-86 (lean4/OccurrenceLadder.lean)",
    "require": "event of DER-92 (lean4/RequirementChannel.lean)",
    "oriented_boundary": "folder of the Genesis repository",
    "two_arises": "name withdrawn in Genesis, cited as withdrawn (header of Breaking.lean)",
    "b163f83": "commit of main, not a name",
}
# Where a word of NOT_DECLARATIONS is said to live in a repository file, that file.
SAID_TO_OCCUR_IN = {
    "Occurred": "lean4/OccurrenceLadder.lean",
    "require": "lean4/RequirementChannel.lean",
    "two_arises": "atlas/finite_obstruction_calculus/genesis/lean4/Derivation/Breaking.lean",
}
# Lean names the note cites from the Genesis repository that this repository does not hold.
OUTSIDE_REPOSITORY = {
    "initial_P_E_iff": "Genesis research/s9_obligations",
    "S2_initial_P_NE_irrefl": "Genesis research/s9_obligations",
}

IDENT = r"[A-Za-z_][\w.']*"
DECL = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([\w.']+)",
    re.M,
)
NODE_ID = r"(?:DER|OWE|TFQ|IMG)-\d+"
# A comma-separated run of backticked names directly followed by a parenthesised id list.
CITATION = re.compile(
    r"((?:`" + IDENT + r"`(?:,\s*)?)+)\s*\((" + NODE_ID + r"(?:,\s*" + NODE_ID + r")*)\)"
)
PRUNED = {".git", ".lake", "node_modules", "__pycache__", "target"}


def declarations_of(path: Path) -> set[str]:
    text = path.read_text(encoding="utf-8", errors="replace")
    return {m.group(1).split(".")[-1] for m in DECL.finditer(text)}


def repository_declarations() -> set[str]:
    names: set[str] = set()
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in PRUNED]
        for name in files:
            if name.endswith(".lean"):
                names |= declarations_of(Path(folder) / name)
    return names


def is_file_name(token: str) -> bool:
    return token.endswith((".lean", ".md", ".json", ".py"))


class First50StepsNoteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = NOTE.read_text(encoding="utf-8")
        # Lean code blocks restate statements; the citations are in the prose and tables.
        cls.prose = re.sub(r"```.*?```", "", cls.text, flags=re.S)
        cls.dag = json.loads(DAG.read_text(encoding="utf-8"))
        cls.nodes = {n["id"]: n for n in cls.dag["nodes"]}
        cls.rows = []
        for line in cls.text.splitlines():
            m = re.match(r"^\|\s*(\d+)\s*\|([^|]*)\|([^|]*)\|(.*)\|\s*$", line)
            if m:
                cls.rows.append((int(m.group(1)), m.group(2).strip(), m.group(3).strip(),
                                 m.group(4).strip()))
        tokens = set(re.findall(r"`([^`\n]+)`", cls.prose))
        cls.names = {t for t in tokens if re.fullmatch(IDENT, t) and not is_file_name(t)}

    def node_declarations(self, node_id: str) -> set[str]:
        node = self.nodes[node_id]
        artifacts = node.get("artifacts", {})
        names = set(artifacts.get("lean_theorems") or []) | set(node.get("lean_theorems") or [])
        lean_file = artifacts.get("lean_file")
        if lean_file and (ROOT / lean_file).exists():
            names |= declarations_of(ROOT / lean_file)
        return names

    def test_rows_are_one_to_fifty_in_order(self):
        self.assertEqual([r[0] for r in self.rows], list(range(1, 51)))
        for step, tag, text, cites in self.rows:
            self.assertTrue(text, step)
            self.assertTrue(cites, step)

    def test_tag_counts(self):
        first = [tag.split()[0].rstrip(",") for _, tag, _, _ in self.rows]
        self.assertTrue(set(first) <= set(TAGS), set(first) - set(TAGS))
        self.assertEqual(dict(Counter(first)), TAG_COUNTS)
        self.assertEqual(sum(TAG_COUNTS.values()), 50)
        by_tag = lambda t: tuple(s for (s, _, _, _), f in zip(self.rows, first) if f == t)
        self.assertEqual(by_tag("TIE"), TIE_STEPS)
        self.assertEqual(by_tag("PRICED"), PRICED_STEPS)
        sentence = ("Counts over steps 1 to 50: ADMIT 12, FORCED 33, TIE 3 (steps 14, 32, 43), "
                    "PRICED 2 (steps 13, 25).")
        self.assertIn(sentence, self.text)

    def test_admissions_match_the_bill(self):
        admitted = {tag.split()[1]: step for step, tag, _, _ in self.rows
                    if tag.startswith("ADMIT")}
        self.assertEqual(admitted, BILL)
        for line, step in BILL.items():
            self.assertRegex(self.text, rf"(?m)^\| {line} \| {step} \|")

    def test_every_dag_id_exists(self):
        cited = set(re.findall(r"\b" + NODE_ID + r"\b", self.text))
        self.assertIn(NODE, cited)
        self.assertEqual(sorted(cited - set(self.nodes)), [])

    def test_every_lean_name_is_a_repository_declaration_or_listed(self):
        declared = repository_declarations()
        unresolved = sorted(
            n for n in self.names
            if n.split(".")[-1] not in declared
            and n not in NOT_DECLARATIONS and n not in OUTSIDE_REPOSITORY
        )
        self.assertEqual(unresolved, [])

    def test_exception_lists_are_exact(self):
        # no stale entry: every listed word is cited in the note
        for word in list(NOT_DECLARATIONS) + list(OUTSIDE_REPOSITORY):
            self.assertIn(f"`{word}`", self.prose, word)
        self.assertEqual(set(NOT_DECLARATIONS) & set(OUTSIDE_REPOSITORY), set())
        for word, path in SAID_TO_OCCUR_IN.items():
            self.assertIn(word, (ROOT / path).read_text(encoding="utf-8"), word)
        # a name cited from outside is said to be outside on the line that cites it
        for word in OUTSIDE_REPOSITORY:
            lines = [l for l in self.text.splitlines() if f"`{word}`" in l]
            self.assertTrue(lines, word)
            for line in lines:
                self.assertIn("not in omega_codex at main", line, word)

    def test_names_cited_with_a_node_are_declared_in_that_node(self):
        checked = 0
        wrong = []
        for line_no, line in enumerate(self.prose.splitlines(), 1):
            for m in CITATION.finditer(line):
                ids = [i for i in re.split(r",\s*", m.group(2)) if not i.startswith("OWE")]
                if not ids:
                    continue
                declared = set().union(*(self.node_declarations(i) for i in ids))
                for name in re.findall(r"`(" + IDENT + r")`", m.group(1)):
                    checked += 1
                    if name.split(".")[-1] not in declared:
                        wrong.append((line_no, name, ids))
        self.assertEqual(wrong, [])
        self.assertGreaterEqual(checked, 150)

    def test_node_binding_refuses_a_wrong_node(self):
        # control on the rule above: a name of DER-331 is not a declaration of DER-102
        self.assertIn("edge_least", self.node_declarations("DER-331"))
        self.assertNotIn("edge_least", self.node_declarations("DER-102"))
        self.assertIsNotNone(CITATION.search("`edge_least`, `d2_initial` (DER-102)"))
        self.assertIsNone(CITATION.search("`edge_least` is like (DER-102)"))

    def test_section_six_lists_exactly_the_registered_theorems(self):
        receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
        registered = set(receipt["dependencies"])
        self.assertEqual(receipt["theorems_checked"], len(registered))
        start = self.text.index("## 6. What is registered and what is cited")
        end = self.text.index("## 7.")
        # second column of the table: the theorems; the first column is prose
        cells = [l.split("|")[2] for l in self.text[start:end].splitlines()
                 if l.startswith("| ") and not l.startswith("| Claim")]
        self.assertEqual(len(cells), 5)
        listed = set(re.findall(r"`(" + IDENT + r")`", "\n".join(cells)))
        self.assertEqual(listed, registered)
        self.assertEqual(registered, {
            m.group(1) for m in re.finditer(r"^theorem\s+([\w.]+)",
                                            MODULE_FILE.read_text(encoding="utf-8"), re.M)})

    def test_header_numbers_match_the_receipt(self):
        receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
        deps = receipt["dependencies"]
        none = sum(1 for v in deps.values() if not v)
        quot = sum(1 for v in deps.values() if sorted(v) == ["Quot.sound"])
        both = sum(1 for v in deps.values() if sorted(v) == ["Quot.sound", "propext"])
        self.assertEqual(none + quot + both, len(deps))
        sentence = (f"({len(deps)} theorems, Lean 4.33 core; {none} with no axioms, {quot} with "
                    f"`Quot.sound`, {both} with `propext` and `Quot.sound`)")
        self.assertIn(sentence, self.text)
        self.assertIn(f"registered as {NODE} (`lean4/WitnessedDifference/Beginning.lean`, "
                      "page `docs/wdp_beginning.md`)", self.text)
        self.assertTrue((ROOT / "docs/wdp_beginning.md").exists())

    def test_barred_words_are_absent(self):
        spec = importlib.util.spec_from_file_location(
            "validate_derivation_dag", ROOT / "scripts/validate_derivation_dag.py")
        validator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(validator)
        self.assertIsNone(validator.FORBIDDEN_REGEX.search(self.text))
        self.assertNotIn("gtoc", self.text.lower())

    def test_claims_the_node_does_not_make_are_stated(self):
        start = self.text.index("## 6. What is registered and what is cited")
        end = self.text.index("## 7.")
        section = self.text[start:end]
        for phrase in ("a minimum", "a derivation of two-ness", "an occurrence from inside",
                       "an operational specification or a performed witnessing"):
            self.assertIn(phrase, section)


if __name__ == "__main__":
    unittest.main()
