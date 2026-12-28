"""Deterministic multi-language anti-pattern scanner under omega_engine/moscow/operads.

Zero imports from legacy `.agents/`, `.codex/`, or `omega_engine_operads/`.
AuthorityEffect: None.
"""

from __future__ import annotations

import datetime
import io
import json
import re
import tokenize
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from pathlib import Path

from .lean_comment_stripper import strip_lean_comments_by_line

FROZEN_OR_IGNORED_DIRS = frozenset(
    {
        ".lake",
        "target",
        "node_modules",
        ".venv",
        "venv",
        "site-packages",
        ".elan",
        ".git",
        "__pycache__",
        "quarantine",
        "archive",
        ".pixi",
    }
)


@dataclass(frozen=True)
class PatternFinding:
    pattern_id: str
    pattern_name: str
    category: str
    language: str
    file_path: str
    line_number: int
    matched_snippet: str
    dual_pattern: str
    remediation_advice: str


@dataclass(frozen=True)
class ScanReceipt:
    scan_id: str
    timestamp_utc: str
    authority_effect: str
    scanned_files_count: int
    findings: list[PatternFinding]
    status: str


def _scan_lean_lines(lines: Sequence[str], rel_path: str) -> list[PatternFinding]:
    code_lines = strip_lean_comments_by_line(lines)
    findings: list[PatternFinding] = []
    for idx, (orig_line, code_line) in enumerate(zip(lines, code_lines, strict=True), 1):
        if code_line.strip() and re.search(r"\bsorry\b", code_line):
            findings.append(
                PatternFinding(
                    pattern_id="AP_LN_001",
                    pattern_name="unmechanized_sorry_proof_claim",
                    category="anti_pattern",
                    language="lean4",
                    file_path=rel_path,
                    line_number=idx,
                    matched_snippet=orig_line.strip(),
                    dual_pattern="HP_LN_001_zero_sorry_axiom_allowlist",
                    remediation_advice="Close proof fully without sorry; verify via #print axioms.",
                )
            )
    return findings


def _scan_python_lines(content: str, lines: Sequence[str], rel_path: str) -> list[PatternFinding]:
    findings: list[PatternFinding] = []
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(content).readline))
        for tok in tokens:
            if tok.type == tokenize.COMMENT and re.search(r"#\s*type:\s*ignore(?!\s*\[)", tok.string):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_PY_001",
                        pattern_name="blanket_mypy_ignore",
                        category="anti_pattern",
                        language="python",
                        file_path=rel_path,
                        line_number=tok.start[0],
                        matched_snippet=tok.string.strip(),
                        dual_pattern="HP_PY_001_scoped_mypy_overrides",
                        remediation_advice="Specify explicit mypy error code, e.g. # type: ignore[arg-type]",
                    )
                )
    except (tokenize.TokenError, IndentationError):
        for i, line in enumerate(lines, 1):
            if re.search(r"#\s*type:\s*ignore(?!\s*\[)", line):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_PY_001",
                        pattern_name="blanket_mypy_ignore",
                        category="anti_pattern",
                        language="python",
                        file_path=rel_path,
                        line_number=i,
                        matched_snippet=line.strip(),
                        dual_pattern="HP_PY_001_scoped_mypy_overrides",
                        remediation_advice="Specify explicit mypy error code, e.g. # type: ignore[arg-type]",
                    )
                )
    return findings


def scan_file(file_path: Path, repo_root: Path) -> list[PatternFinding]:
    findings: list[PatternFinding] = []
    suffix = file_path.suffix.lower()
    rel_path = str(file_path.relative_to(repo_root))
    try:
        content = file_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return findings
    lines = content.splitlines()
    if suffix == ".lean":
        findings.extend(_scan_lean_lines(lines, rel_path))
    elif suffix == ".py":
        findings.extend(_scan_python_lines(content, lines, rel_path))
    elif suffix == ".sql":
        for i, line in enumerate(lines, 1):
            if re.search(r"--\s*TODO\s*transaction", line, re.IGNORECASE):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_SQL_002",
                        pattern_name="unbounded_transaction_leak",
                        category="anti_pattern",
                        language="sql",
                        file_path=rel_path,
                        line_number=i,
                        matched_snippet=line.strip(),
                        dual_pattern="HP_SQL_002_unit_of_work_transaction_fence",
                        remediation_advice="Enclose operations in atomic transaction blocks.",
                    )
                )
    return findings


def run_hunter(
    targets: Sequence[Path],
    repo_root: Path,
    output_path: Path | None = None,
    ext_filter: Sequence[str] | None = None,
) -> ScanReceipt:
    all_files: list[Path] = []
    allowed_exts = set(ext_filter) if ext_filter else {"*.py", "*.rs", "*.lean", "*.sql"}
    normalized_exts = tuple(
        e if e.startswith("*") else f"*{e}" if e.startswith(".") else f"*.{e}" for e in allowed_exts
    )
    for target in targets:
        resolved = (repo_root / target).resolve() if not target.is_absolute() else target.resolve()
        if resolved.is_file():
            if not any(part in FROZEN_OR_IGNORED_DIRS for part in resolved.parts):
                all_files.append(resolved)
        elif resolved.is_dir():
            for ext in normalized_exts:
                for path in resolved.rglob(ext):
                    if not any(part in FROZEN_OR_IGNORED_DIRS for part in path.parts):
                        all_files.append(path)
    all_files.sort()
    findings: list[PatternFinding] = []
    for path in all_files:
        findings.extend(scan_file(path, repo_root))
    now = datetime.datetime.now(datetime.timezone.utc)
    receipt = ScanReceipt(
        scan_id=f"AP_SCAN_{now.strftime('%Y%m%d_%H%M%S')}",
        timestamp_utc=now.isoformat(),
        authority_effect="None",
        scanned_files_count=len(all_files),
        findings=findings,
        status="PASS" if not findings else "FINDINGS",
    )
    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(json.dumps(asdict(receipt), indent=2), encoding="utf-8")
    return receipt

