"""Custody check for the ALEPH-IR-006 research package.

Recomputes prompt and response digests from the raw files. Rejects an empty
body marked successful, a credential-shaped string, a fake zero for missing
token telemetry, and a second wave larger than six calls.
"""
import hashlib
import json
import re
import unittest
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1] / "research" / "aleph_ir_006"
ASSIGNMENTS = (
    "R1_mathematical_ir",
    "R2_generative_compression",
    "R3_equivalence_normalization",
    "R4_obstruction_discovery",
    "R5_corpus_architecture",
    "R6_adversarial_review",
)
HEADINGS = tuple(f"D.{i}" for i in range(1, 10))
CREDENTIAL = re.compile(
    r"(sk-[A-Za-z0-9]{8,}|AKIA[0-9A-Z]{16}|Bearer [A-Za-z0-9._\-]{20,}"
    r"|api[_-]?key\s*[:=]\s*['\"][^'\"]{6,}['\"])",
    re.IGNORECASE,
)
BASELINE_FIGURES = (
    "939",
    "544",
    "237",
    "158",
    "45,527",
    "18,180",
    "190,773",
    "49.85%",
    "567,793",
    "284,716",
)


def _sha(path: Path) -> str:
    # Fold CR LF so a Windows checkout and the LF bytes that were hashed at
    # dispatch name the same file. The receipt stores this digest.
    data = path.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    return hashlib.sha256(data).hexdigest()


def _load_receipts():
    folder = PACKAGE / "receipts"
    # Include receipts/failures. A top-level glob never opened those files,
    # so a failure receipt could cite a later retry's body and stdout.
    return [json.loads(path.read_text(encoding="utf-8")) for path in sorted(folder.rglob("*.json"))]


def _token_in_stdout(stdout: str, key: str, value) -> bool:
    # Dispatcher success lines are JSON. Failure lines are a Python repr
    # sliced to 300 characters. Either spelling is the invocation's own log.
    return f'"{key}": {value}' in stdout or f"'{key}': {value}" in stdout


class AlephIr006CustodyTests(unittest.TestCase):
    def test_digests_match_raw_files(self):
        packet = _sha(PACKAGE / "common_research_packet.md")
        for receipt in _load_receipts():
            self.assertEqual(receipt["packet_digest"], packet, receipt["assignment"])
            prompt = PACKAGE / receipt["prompt_path"]
            self.assertEqual(receipt["prompt_digest"], _sha(prompt), receipt["prompt_path"])
            if receipt.get("response_path"):
                body = PACKAGE / receipt["response_path"]
                self.assertTrue(body.is_file(), receipt["response_path"])
                self.assertEqual(receipt["response_digest"], _sha(body), receipt["response_path"])
            stdout_path = PACKAGE / receipt["stdout_path"]
            self.assertTrue(stdout_path.is_file(), receipt["stdout_path"])
            stdout = stdout_path.read_text(encoding="utf-8", errors="replace")
            finish = receipt.get("finish_reason")
            if finish and finish != "unknown":
                self.assertIn(f"finish={finish}", stdout, receipt["stdout_path"])
            for field, key in (
                ("input_tokens", "prompt_tokens"),
                ("output_tokens", "completion_tokens"),
                ("reasoning_tokens", "reasoning_tokens"),
            ):
                value = receipt[field]
                if value == "unknown":
                    continue
                self.assertTrue(
                    _token_in_stdout(stdout, key, value),
                    f"{receipt['stdout_path']} missing {key}={value}",
                )

    def test_empty_success_is_rejected(self):
        for receipt in _load_receipts():
            body = ""
            if receipt.get("response_path"):
                body = (PACKAGE / receipt["response_path"]).read_text(encoding="utf-8")
            substantive = bool(body.strip()) and all(heading in body for heading in HEADINGS)
            if receipt["completion"]:
                self.assertTrue(substantive, receipt["assignment"])
                self.assertFalse(receipt["failure"], receipt["assignment"])
            if not body.strip():
                self.assertFalse(receipt["completion"], receipt["assignment"])

    def test_no_credential_shaped_strings(self):
        roots = [PACKAGE / "receipts", PACKAGE / "campaign_manifest.json"]
        expenditure = PACKAGE / "expenditure_report.md"
        if expenditure.is_file():
            roots.append(expenditure)
        blobs = []
        for root in roots:
            if root.is_file():
                blobs.append(root.read_text(encoding="utf-8", errors="replace"))
            elif root.is_dir():
                for path in root.rglob("*"):
                    if path.is_file():
                        blobs.append(path.read_text(encoding="utf-8", errors="replace"))
        for blob in blobs:
            self.assertIsNone(CREDENTIAL.search(blob))

    def test_six_assignments_three_families(self):
        by_assignment = {name: set() for name in ASSIGNMENTS}
        for receipt in _load_receipts():
            if receipt["assignment"] not in by_assignment or not receipt["completion"]:
                continue
            body = (PACKAGE / receipt["response_path"]).read_text(encoding="utf-8")
            if all(heading in body for heading in HEADINGS):
                by_assignment[receipt["assignment"]].add(receipt["family"])
        for name, families in by_assignment.items():
            self.assertGreaterEqual(len(families), 3, f"{name}: {sorted(families)}")

    def test_unknown_not_fake_zero(self):
        for receipt in _load_receipts():
            stdout = (PACKAGE / receipt["stdout_path"]).read_text(encoding="utf-8", errors="replace")
            for field, key in (
                ("input_tokens", "prompt_tokens"),
                ("output_tokens", "completion_tokens"),
                ("reasoning_tokens", "reasoning_tokens"),
            ):
                value = receipt[field]
                if value == "unknown":
                    continue
                self.assertNotEqual(value, 0, receipt["assignment"] + " " + field)
                self.assertIsInstance(value, int)
                self.assertTrue(
                    _token_in_stdout(stdout, key, value),
                    f"{receipt['stdout_path']} missing {key}={value}",
                )
            cost = receipt["cost"]
            if cost != "unknown-cost":
                self.assertTrue(_token_in_stdout(stdout, "cost", cost), receipt["stdout_path"])

    def test_second_wave_is_bounded_and_targeted(self):
        wave = [receipt for receipt in _load_receipts() if str(receipt["assignment"]).startswith("W2")]
        self.assertLessEqual(len(wave), 6)
        self.assertGreaterEqual(len(wave), 1)
        for receipt in wave:
            prompt = (PACKAGE / receipt["prompt_path"]).read_text(encoding="utf-8")
            self.assertIn("Disagreement target:", prompt)

    def test_astra_documents_and_baseline(self):
        for name in (
            "README.md",
            "campaign_manifest.json",
            "common_research_packet.md",
            "references.md",
            "comparison_matrix.md",
            "unresolved_questions.md",
            "proposed_experiments.md",
            "expenditure_report.md",
            "ASTRA_HANDOFF.md",
            "baseline/existing_measurements.md",
            "baseline/pr_1390_review.md",
        ):
            self.assertTrue((PACKAGE / name).is_file(), name)
        baseline = (PACKAGE / "baseline" / "existing_measurements.md").read_text(encoding="utf-8")
        for figure in BASELINE_FIGURES:
            self.assertIn(figure, baseline)
        self.assertIn("were not recomputed", baseline)
        self.assertIn("No estate extraction", baseline)
        handoff = (PACKAGE / "ASTRA_HANDOFF.md").read_text(encoding="utf-8")
        for marker in (
            "Research conclusions",
            "Objections",
            "Executable experiments",
            "Next implementation slice",
            "Implementation status: not implemented",
        ):
            self.assertIn(marker, handoff)
        production = (PACKAGE.parents[1] / "aleph_ir" / "production.py").read_text(encoding="utf-8")
        self.assertNotIn("ALEPH_IR_006_NEXT_SLICE", production)
        matrix = (PACKAGE / "comparison_matrix.md").read_text(encoding="utf-8")
        for label in (
            "Independent agreements",
            "Contradictions",
            "Complementary approaches",
            "Unverified literature",
            "Proposed experiments",
            "Possible discoveries",
            "Hard-to-reverse commitments",
            "Lean",
            "finite check",
            "literature",
        ):
            self.assertIn(label, matrix)
        experiments = (PACKAGE / "proposed_experiments.md").read_text(encoding="utf-8")
        for label in ("C0", "C4", "Decode", "omega_engine_normal_forms", "S +"):
            self.assertIn(label, experiments)


if __name__ == "__main__":
    unittest.main()
