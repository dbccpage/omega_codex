from __future__ import annotations
import hashlib
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any
from .errors import StructureBenchError
from .pass_to_master import inspect_obligations
from .path_bundle_reader import PathBundleReader
from .ports import BundleReader
from .strict_json import decode_json as _decode_json
from .strict_json import jsonl_key_order_findings
from .strict_json import keys_in_order as _keys_in_order
from .evaluator_support import (
    ACT_HEADERS,
    BIJECTION_KEYS,
    BUNDLE_FILES,
    CONSTRAINT_IDS,
    DDC_TAPE,
    GATE_INCIDENCE,
    HASHED_FILES,
    JSON_FILES,
    LEGACY_DDA_TAPE,
    TRUNCATION_MARKERS,
    UTF8_BOM,
    VALID_TERMINAL_VERDICTS,
    audit_gate_incidence,
    build_gate_incidence_matrix,
    evaluate_bundle,
)


class StructureBenchEvaluator:
    """Evaluates one run directory against the declared relational contracts."""

    def __init__(
        self, bundle_dir: Path | str | None = None, *, bundle_reader: BundleReader | None = None
    ) -> None:
        if bundle_dir is None and bundle_reader is None:
            raise TypeError("bundle_dir or bundle_reader is required")
        self.bundle_dir = Path(bundle_dir) if bundle_dir is not None else None
        self._bundle_reader = (
            bundle_reader if bundle_reader is not None else PathBundleReader(self.bundle_dir)
        )
        self._artifact_cache: dict[str, bytes | None] = {}
        try:
            raw_header = self._read_artifact("receipt.json")
            header = _decode_json(raw_header) if raw_header is not None else None
        except (OSError, StructureBenchError):
            header = None
        self._single_ddc = (
            isinstance(header, dict)
            and header.get("bundle_schema_version") == "omega.woland.reported-run-bundle.v2"
        )
        legacy = not self._single_ddc and self._read_artifact(LEGACY_DDA_TAPE) is not None
        self.tape = LEGACY_DDA_TAPE if legacy else DDC_TAPE
        self.tape_digest_key = "dda_actions_sha256" if legacy else "ddc_sha256"
        self.bundle_files = (
            ("receipt.json", "uns.md", DDC_TAPE, "uts.jsonl", "summary.json")
            if self._single_ddc
            else tuple((self.tape if name == DDC_TAPE else name for name in BUNDLE_FILES))
        )
        self.hashed_files = (
            ("uns.md", DDC_TAPE, "uts.jsonl", "summary.json")
            if self._single_ddc
            else tuple((self.tape if name == DDC_TAPE else name for name in HASHED_FILES))
        )

    def _read_artifact(self, name: str) -> bytes | None:
        """Read each artifact once so every constraint sees one byte snapshot."""
        if name not in self._artifact_cache:
            self._artifact_cache[name] = self._bundle_reader.read(name)
        return self._artifact_cache[name]

    def _read(self, name: str) -> bytes | None:
        if self._single_ddc:
            name = {"novella.md": "uns.md", "dda_actions.jsonl": "ddc.jsonl"}.get(name, name)
        return self._read_artifact(name)

    def _parsed(self, name: str) -> Any:
        raw = self._read(name)
        if raw is None:
            return None
        try:
            return _decode_json(raw)
        except StructureBenchError:
            return None

    def _c1_files_present(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        files = self.bundle_files
        missing = [name for name in files if self._read(name) is None]
        if missing:
            return ConstraintResult(
                "C1_FILES_PRESENT",
                ConstraintOutcome.VIOLATED,
                f"missing from the bundle: {', '.join(missing)}",
            )
        return ConstraintResult(
            "C1_FILES_PRESENT",
            ConstraintOutcome.SATISFIED,
            f"all {len(files)} canonical artifacts present",
        )

    def _c1_utf8_no_bom(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        problems = []
        unchecked = []
        files = self.bundle_files
        for name in files:
            raw = self._read(name)
            if raw is None:
                unchecked.append(name)
                continue
            if raw.startswith(UTF8_BOM):
                problems.append(f"{name} carries a byte-order mark")
                continue
            try:
                raw.decode("utf-8")
            except UnicodeDecodeError:
                problems.append(f"{name} is not valid UTF-8")
        if problems:
            return ConstraintResult(
                "C1_UTF8_NO_BOM", ConstraintOutcome.VIOLATED, "; ".join(problems)
            )
        if unchecked:
            return ConstraintResult(
                "C1_UTF8_NO_BOM",
                ConstraintOutcome.UNVERIFIABLE,
                f"absent, so not checked: {', '.join(unchecked)}",
            )
        return ConstraintResult(
            "C1_UTF8_NO_BOM",
            ConstraintOutcome.SATISFIED,
            "every artifact is UTF-8 with no byte-order mark",
        )

    def _c1_json_parses(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        problems = []
        for name in ("receipt.json", "summary.json"):
            raw = self._read(name)
            if raw is None:
                problems.append(f"{name} is absent")
                continue
            try:
                document = _decode_json(raw)
            except StructureBenchError as exc:
                problems.append(f"{name}: {exc}")
                continue
            if document is None:
                problems.append(f"{name} is not parseable JSON")
        if problems:
            return ConstraintResult(
                "C1_JSON_PARSES", ConstraintOutcome.VIOLATED, "; ".join(problems)
            )
        return ConstraintResult(
            "C1_JSON_PARSES",
            ConstraintOutcome.SATISFIED,
            "receipt.json and summary.json parse as JSON",
        )

    def _c1_keys_sorted(self) -> ConstraintResult:
        """Section 2.1: keys in ordinal UTF-8 byte order.

        `persist_bout_run_folder` writes `receipt.json` and `summary.json` with
        sorted JSON keys. This check reads document order after strict decoding.
        A file whose keys are not ordinal is `VIOLATED`. Dropping `sort_keys`
        on a dict built in another order is that violation.
        """
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        unsorted = []
        unchecked = []
        for name in ("receipt.json", "summary.json"):
            document = self._parsed(name)
            if document is None:
                unchecked.append(f"{name} (absent or not JSON)")
                continue
            if not _keys_in_order(document):
                unsorted.append(name)
        raw = self._read(self.tape)
        if raw is None:
            unchecked.append(f"{self.tape} (absent)")
        else:
            tape_unsorted, tape_unchecked = jsonl_key_order_findings(raw, self.tape)
            unsorted.extend(tape_unsorted)
            unchecked.extend(tape_unchecked)
        if unsorted:
            return ConstraintResult(
                "C1_JSON_KEYS_SORTED",
                ConstraintOutcome.VIOLATED,
                f"keys are not in ordinal order: {', '.join(unsorted)}",
            )
        if unchecked:
            return ConstraintResult(
                "C1_JSON_KEYS_SORTED",
                ConstraintOutcome.UNVERIFIABLE,
                f"not checked: {', '.join(unchecked[:5])}",
            )
        return ConstraintResult(
            "C1_JSON_KEYS_SORTED",
            ConstraintOutcome.SATISFIED,
            "every JSON object has ordinally sorted keys",
        )

    def _c1_jsonl_shape(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        raw = self._read(self.tape)
        if raw is None:
            return ConstraintResult(
                "C1_JSONL_ONE_OBJECT_PER_LINE", ConstraintOutcome.VIOLATED, f"{self.tape} is absent"
            )
        lines = raw.splitlines()
        if not lines:
            return ConstraintResult(
                "C1_JSONL_ONE_OBJECT_PER_LINE",
                ConstraintOutcome.NOT_APPLICABLE,
                f"{self.tape} has no lines; one-object-per-line holds only vacuously",
            )
        bad = []
        for index, line in enumerate(lines, start=1):
            if not line.strip():
                bad.append(f"line {index} is blank")
                continue
            try:
                value = _decode_json(line)
            except StructureBenchError as exc:
                bad.append(f"line {index}: {exc}")
                continue
            if not isinstance(value, dict):
                bad.append(f"line {index} is not an object")
        if bad:
            return ConstraintResult(
                "C1_JSONL_ONE_OBJECT_PER_LINE", ConstraintOutcome.VIOLATED, "; ".join(bad[:5])
            )
        return ConstraintResult(
            "C1_JSONL_ONE_OBJECT_PER_LINE",
            ConstraintOutcome.SATISFIED,
            f"{len(lines)} action lines, each one JSON object",
        )

    def _c2_bijection(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        receipt = self._parsed("receipt.json")
        summary = self._parsed("summary.json")
        if not isinstance(receipt, dict) or not isinstance(summary, dict):
            return ConstraintResult(
                "C2_RECEIPT_SUMMARY_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                "receipt.json or summary.json is absent or not an object",
            )
        present = [key for key in BIJECTION_KEYS if key in receipt or key in summary]
        if not present:
            return ConstraintResult(
                "C2_RECEIPT_SUMMARY_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                f"none of {', '.join(BIJECTION_KEYS)} appears in either document; the receipt schema the spec names was never built",
            )
        disagreeing = [key for key in present if receipt.get(key) != summary.get(key)]
        if disagreeing:
            return ConstraintResult(
                "C2_RECEIPT_SUMMARY_BIJECTION",
                ConstraintOutcome.VIOLATED,
                f"receipt and summary disagree on: {', '.join(disagreeing)}",
            )
        absent = [key for key in BIJECTION_KEYS if key not in present]
        if absent:
            return ConstraintResult(
                "C2_RECEIPT_SUMMARY_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                f"agree on {', '.join(present)}, but {', '.join(absent)} appears in neither document, so the bijection on it was not checked",
            )
        return ConstraintResult(
            "C2_RECEIPT_SUMMARY_BIJECTION",
            ConstraintOutcome.SATISFIED,
            f"receipt and summary agree on {', '.join(present)}",
        )

    def _digest_key(self, name: str) -> str:
        if name == self.tape:
            return self.tape_digest_key
        return f"{name.split('.')[0]}_sha256"

    def _recorded_hashes(self, receipt: dict[str, Any]) -> tuple[dict[str, Any], bool]:
        recorded = {name: receipt.get(self._digest_key(name)) for name in self.hashed_files}
        legacy_copy = self.tape == LEGACY_DDA_TAPE and "ddc_sha256" in receipt
        if legacy_copy:
            recorded[DDC_TAPE] = receipt["ddc_sha256"]
        return (recorded, legacy_copy)

    def _hash_mismatches(self, recorded: dict[str, Any]) -> list[str]:
        wrong = []
        for name, claimed in recorded.items():
            raw = self._read(name)
            if raw is None:
                wrong.append(f"{name} is absent but its digest is claimed")
                continue
            actual = hashlib.sha256(raw).hexdigest()
            if claimed is None:
                wrong.append(f"{name} has no recorded digest")
            elif str(claimed).removeprefix("sha256:") != actual:
                wrong.append(f"{name} digest does not match its bytes")
        return wrong

    def _legacy_copy_mismatch(self) -> bool:
        ddc = self._read(DDC_TAPE)
        dda = self._read(LEGACY_DDA_TAPE)
        return ddc is not None and dda is not None and (ddc != dda)

    def _c2_hash_binding(self) -> ConstraintResult:
        """Bind the novella, the tape and the summary to the receipt's digests.

        The tape is `ddc.jsonl` under `ddc_sha256`. A legacy bundle holds it as
        `dda_actions.jsonl` under `dda_actions_sha256`; when that bundle also holds
        a `ddc.jsonl` copy with `ddc_sha256`, the copy must bind its own bytes and
        equal the legacy tape exactly.

        Unverifiable rather than violated when the receipt carries no digest
        field at all: the bundle is not failing a check, it is being measured
        against a schema that was never built. Saying `VIOLATED` would blame the
        wrong thing, and saying `SATISFIED` would be a lie.
        """
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        receipt = self._parsed("receipt.json")
        if not isinstance(receipt, dict):
            return ConstraintResult(
                "C2_HASH_BINDING",
                ConstraintOutcome.UNVERIFIABLE,
                "receipt.json is absent or not an object",
            )
        recorded, legacy_copy = self._recorded_hashes(receipt)
        if not any(recorded.values()):
            return ConstraintResult(
                "C2_HASH_BINDING",
                ConstraintOutcome.UNVERIFIABLE,
                "the receipt records no artifact digests; hash binding cannot be checked",
            )
        wrong = self._hash_mismatches(recorded)
        if legacy_copy and self._legacy_copy_mismatch():
            wrong.append("ddc.jsonl is not an exact byte copy of dda_actions.jsonl")
        if wrong:
            return ConstraintResult("C2_HASH_BINDING", ConstraintOutcome.VIOLATED, "; ".join(wrong))
        return ConstraintResult(
            "C2_HASH_BINDING",
            ConstraintOutcome.SATISFIED,
            f"the receipt binds the digests of all {len(recorded)} declared artifacts",
        )

    def _c2_novella_action_bijection(self) -> ConstraintResult:
        """Section 2.2: every action at timestamp t has a scene turn in the novella."""
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        raw = self._read(self.tape)
        novella = self._read("novella.md")
        if raw is None or novella is None:
            return ConstraintResult(
                "C2_NOVELLA_ACTION_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                f"{self.tape} or novella.md is absent",
            )
        lines = [line for line in raw.splitlines() if line.strip()]
        if not lines:
            return ConstraintResult(
                "C2_NOVELLA_ACTION_BIJECTION",
                ConstraintOutcome.NOT_APPLICABLE,
                "no actions recorded; the bijection would hold only vacuously",
            )
        steps = []
        unreadable = 0
        for line in lines:
            try:
                steps.append(_decode_json(line))
            except StructureBenchError:
                unreadable += 1
        keyed = [step for step in steps if isinstance(step, dict) and "timestamp" in step]
        unkeyed = len(lines) - len(keyed)
        if not keyed:
            return ConstraintResult(
                "C2_NOVELLA_ACTION_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                f"none of {len(lines)} action lines carries a `timestamp`; the spec keys this bijection on one",
            )
        text = novella.decode("utf-8", errors="replace")
        unmatched = [str(step["timestamp"]) for step in keyed if str(step["timestamp"]) not in text]
        if unmatched:
            return ConstraintResult(
                "C2_NOVELLA_ACTION_BIJECTION",
                ConstraintOutcome.VIOLATED,
                f"{len(unmatched)} action timestamps have no scene turn: {', '.join(unmatched[:3])}",
            )
        if unkeyed:
            return ConstraintResult(
                "C2_NOVELLA_ACTION_BIJECTION",
                ConstraintOutcome.UNVERIFIABLE,
                f"{len(keyed)} timestamped actions appear in the novella, but {unkeyed} of {len(lines)} action lines ({unreadable} not JSON) carry no `timestamp` and were not checked",
            )
        return ConstraintResult(
            "C2_NOVELLA_ACTION_BIJECTION",
            ConstraintOutcome.SATISFIED,
            f"all {len(keyed)} timestamped actions appear in the novella",
        )

    def _c3_act_sections(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        novella = self._read("novella.md")
        if novella is None:
            return ConstraintResult(
                "C3_ACT_SECTIONS_PRESENT", ConstraintOutcome.VIOLATED, "novella.md is absent"
            )
        text = novella.decode("utf-8", errors="replace")
        lines = [line.strip() for line in text.splitlines()]
        positions = []
        for header in ACT_HEADERS:
            act_name = header.lstrip("#").strip()
            matching = [
                idx
                for idx, line in enumerate(lines)
                if any(
                    (
                        line == f"{prefix} {act_name}" or line.startswith(f"{prefix} {act_name} ")
                        for prefix in ("#", "##")
                    )
                )
            ]
            if not matching:
                return ConstraintResult(
                    "C3_ACT_SECTIONS_PRESENT",
                    ConstraintOutcome.VIOLATED,
                    f"novella.md has no section headed {header!r}",
                )
            positions.append(matching[0])
        if positions != sorted(positions):
            return ConstraintResult(
                "C3_ACT_SECTIONS_PRESENT",
                ConstraintOutcome.VIOLATED,
                "the seven acts do not appear in order",
            )
        return ConstraintResult(
            "C3_ACT_SECTIONS_PRESENT",
            ConstraintOutcome.SATISFIED,
            f"all {len(ACT_HEADERS)} acts present and in order",
        )

    def _c3_no_truncation(self) -> ConstraintResult:
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        novella = self._read("novella.md")
        if novella is None:
            return ConstraintResult(
                "C3_NO_TRUNCATION_MARKERS", ConstraintOutcome.VIOLATED, "novella.md is absent"
            )
        text = novella.decode("utf-8", errors="replace")
        found = [marker for marker in TRUNCATION_MARKERS if marker in text]
        if found:
            return ConstraintResult(
                "C3_NO_TRUNCATION_MARKERS",
                ConstraintOutcome.VIOLATED,
                f"the lossless law is broken by: {', '.join((repr(m) for m in found))}",
            )
        return ConstraintResult(
            "C3_NO_TRUNCATION_MARKERS",
            ConstraintOutcome.SATISFIED,
            "no truncation placeholder appears in the novella",
        )

    def _c3_pass_to_master(self) -> ConstraintResult:
        """Section 2.3: a PASS_TO_MASTER verdict carries three obligations."""
        from .constraint_outcome import ConstraintOutcome
        from .constraint_result import ConstraintResult

        summary = self._parsed("summary.json")
        if not isinstance(summary, dict):
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.UNVERIFIABLE,
                "summary.json is absent or not an object",
            )
        if "terminal_verdict" not in summary:
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.UNVERIFIABLE,
                "summary.json declares no `terminal_verdict`; the antecedent of this constraint cannot be evaluated",
            )
        verdict = summary["terminal_verdict"]
        if verdict not in VALID_TERMINAL_VERDICTS:
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.VIOLATED,
                f"terminal_verdict {verdict!r} is not a valid typed token from {VALID_TERMINAL_VERDICTS}",
            )
        if verdict != "PASS_TO_MASTER":
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.NOT_APPLICABLE,
                f"verdict is {verdict!r}; the obligations do not attach, so nothing was checked",
            )
        findings = inspect_obligations(
            novella=self._read("novella.md"),
            tape=self._read(self.tape),
            tape_name=self.tape,
            receipt=self._parsed("receipt.json"),
        )
        if findings.unmet:
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.VIOLATED,
                "; ".join(findings.unmet),
            )
        if findings.unreachable:
            return ConstraintResult(
                "C3_PASS_TO_MASTER_OBLIGATIONS",
                ConstraintOutcome.UNVERIFIABLE,
                "; ".join(findings.unreachable),
            )
        return ConstraintResult(
            "C3_PASS_TO_MASTER_OBLIGATIONS",
            ConstraintOutcome.SATISFIED,
            "all three PASS_TO_MASTER obligations are met",
        )

    @classmethod
    def evaluate_run_folder(cls, bundle_dir: Path | str) -> StructureBenchReport:
        """Evaluate one run directory against the declared relational contracts."""
        return cls(bundle_dir).evaluate()

    def evaluate(self) -> StructureBenchReport:
        from .structure_bench_report import StructureBenchReport

        if not self._bundle_reader.is_bundle():
            location = self.bundle_dir if self.bundle_dir is not None else "injected reader"
            raise StructureBenchError("BUNDLE_ABSENT", f"no bundle directory at {location}")
        return StructureBenchReport(
            results=(
                self._c1_files_present(),
                self._c1_utf8_no_bom(),
                self._c1_json_parses(),
                self._c1_keys_sorted(),
                self._c1_jsonl_shape(),
                self._c2_bijection(),
                self._c2_hash_binding(),
                self._c2_novella_action_bijection(),
                self._c3_act_sections(),
                self._c3_no_truncation(),
                self._c3_pass_to_master(),
            )
        )

    def audit_gate_incidence(
        self, report: StructureBenchReport | None = None, host: Any = None
    ) -> GateIncidenceAuditReport:
        """Audit gate incidence of this evaluator's bundle directory."""
        if report is None:
            report = self.evaluate()
        return audit_gate_incidence(report, host=host)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .constraint_result import ConstraintResult
    from .gate_incidence_audit_report import GateIncidenceAuditReport
    from .structure_bench_report import StructureBenchReport
