from __future__ import annotations

import argparse
import datetime
import io
import json
import re
import sys
import tokenize
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional


def find_repo_root(start: Optional[Path] = None) -> Path:
    curr = (start or Path.cwd()).resolve()
    for _ in range(10):
        if (curr / ".git").exists() and (curr / ".agents").is_dir():
            return curr
        if curr.parent == curr:
            break
        curr = curr.parent
    return (start or Path.cwd()).resolve()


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


def scan_file(file_path: Path, repo_root: Path) -> List[PatternFinding]:
    from .pattern_finding import PatternFinding

    findings: List[PatternFinding] = []
    suffix = file_path.suffix.lower()
    rel_path = str(file_path.relative_to(repo_root))
    try:
        content = file_path.read_text(encoding="utf-8", errors="replace")
    except Exception:
        return findings
    lines = content.splitlines()
    if suffix == ".py":
        try:
            tokens = list(tokenize.generate_tokens(io.StringIO(content).readline))
            for tok in tokens:
                if tok.type == tokenize.COMMENT and re.search(
                    "#\\s*type:\\s*ignore(?!\\s*\\[)", tok.string
                ):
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
                if re.search("#\\s*type:\\s*ignore(?!\\s*\\[)", line):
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
        for i, line in enumerate(lines, 1):
            if (
                "tests" not in rel_path.replace("\\", "/").split("/")
                and (not rel_path.endswith("_test.py"))
                and (not rel_path.startswith("test_"))
                and ("anti_pattern" not in rel_path)
            ) and (
                re.search("['\\\"]file:///[a-zA-Z]:", line)
                or re.search("['\\\"][a-zA-Z]:[/\\\\]Users[/\\\\]", line)
                or re.search("['\\\"]/(?:Users|home)/[A-Za-z0-9._-]+/", line)
            ):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_PY_006",
                        pattern_name="host_absolute_path_injection",
                        category="anti_pattern",
                        language="python",
                        file_path=rel_path,
                        line_number=i,
                        matched_snippet=line.strip(),
                        dual_pattern="HP_PY_006_dynamic_repository_relative_resolution",
                        remediation_advice="Replace hardcoded host-absolute path with dynamic repository-relative resolution via Path(__file__).",
                    )
                )
            if re.search("cursor\\.execute\\s*\\(\\s*f[\\\"']", line) or re.search(
                "\\.execute\\s*\\(\\s*f[\\\"']\\s*(?:SELECT|INSERT|UPDATE|DELETE)",
                line,
                re.IGNORECASE,
            ):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_SQL_001",
                        pattern_name="unparameterized_string_query",
                        category="anti_pattern",
                        language="sql",
                        file_path=rel_path,
                        line_number=i,
                        matched_snippet=line.strip(),
                        dual_pattern="HP_SQL_001_parameterized_query_binding",
                        remediation_advice="Use parameterized query tuple/dict binding instead of f-string interpolation.",
                    )
                )
    elif suffix == ".rs":
        for i, line in enumerate(lines, 1):
            if "crates_rs" in rel_path and re.search("^\\s*pub\\s+enum\\s+\\w+", line):
                preceding = " ".join(lines[max(0, i - 5) : i - 1])
                if "#[derive(" in preceding and "Ord" not in preceding:
                    findings.append(
                        PatternFinding(
                            pattern_id="AP_RS_002",
                            pattern_name="domain_enum_missing_ord",
                            category="anti_pattern",
                            language="rust",
                            file_path=rel_path,
                            line_number=i,
                            matched_snippet=line.strip(),
                            dual_pattern="HP_RS_002_deterministic_key_trait_derive",
                            remediation_advice="Derive PartialEq, Eq, PartialOrd, Ord, Hash on domain enums for deterministic collections.",
                        )
                    )
    elif suffix == ".lean":
        from omega_engine.moscow.operads.anti_pattern_hunter import strip_lean_comments_by_line

        code = strip_lean_comments_by_line(lines)
        for i, (line, code_line) in enumerate(zip(lines, code, strict=True), 1):
            if code_line and re.search("\\bsorry\\b", code_line):
                findings.append(
                    PatternFinding(
                        pattern_id="AP_LN_001",
                        pattern_name="unmechanized_sorry_proof_claim",
                        category="anti_pattern",
                        language="lean4",
                        file_path=rel_path,
                        line_number=i,
                        matched_snippet=line.strip(),
                        dual_pattern="HP_LN_001_zero_sorry_axiom_allowlist",
                        remediation_advice="Close proof fully without sorry; verify via #print axioms.",
                    )
                )
    elif suffix == ".sql":
        for i, line in enumerate(lines, 1):
            if re.search("--\\s*TODO\\s*transaction", line, re.IGNORECASE):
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
    targets: List[Path],
    repo_root: Path,
    output_path: Optional[Path] = None,
    ext_filter: Optional[List[str]] = None,
) -> ScanReceipt:
    from .pattern_finding import PatternFinding
    from .scan_receipt import ScanReceipt

    all_files: List[Path] = []
    allowed_exts = set(ext_filter) if ext_filter else {"*.py", "*.rs", "*.lean", "*.sql"}
    normalized_exts = tuple(
        (
            e if e.startswith("*") else f"*{e}" if e.startswith(".") else f"*.{e}"
            for e in allowed_exts
        )
    )
    for t in targets:
        resolved = (repo_root / t).resolve() if not t.is_absolute() else t.resolve()
        if resolved.is_file():
            if not any((part in FROZEN_OR_IGNORED_DIRS for part in resolved.parts)):
                all_files.append(resolved)
        elif resolved.is_dir():
            for ext in normalized_exts:
                for p in resolved.rglob(ext):
                    if any((part in FROZEN_OR_IGNORED_DIRS for part in p.parts)):
                        continue
                    all_files.append(p)
    all_files.sort()
    findings: List[PatternFinding] = []
    scanned_by_lang: Dict[str, int] = {}
    ext_to_lang = {".py": "python", ".rs": "rust", ".lean": "lean4", ".sql": "sql"}
    checked_duals: Dict[str, List[tuple[str, str]]] = {
        "python": [
            ("AP_PY_001", "HP_PY_001_scoped_mypy_overrides"),
            ("AP_PY_006", "HP_PY_006_dynamic_repository_relative_resolution"),
            ("AP_SQL_001", "HP_SQL_001_parameterized_query_binding"),
        ],
        "rust": [("AP_RS_002", "HP_RS_002_deterministic_key_trait_derive")],
        "lean4": [("AP_LN_001", "HP_LN_001_zero_sorry_axiom_allowlist")],
        "sql": [("AP_SQL_002", "HP_SQL_002_unit_of_work_transaction_fence")],
    }
    for f in all_files:
        lang = ext_to_lang.get(f.suffix.lower())
        if lang is not None:
            scanned_by_lang[lang] = scanned_by_lang.get(lang, 0) + 1
        findings.extend(scan_file(f, repo_root))
    found_ids = {finding.pattern_id for finding in findings}
    healthy_certifications: List[Dict[str, Any]] = []
    for lang, count in sorted(scanned_by_lang.items()):
        if count <= 0:
            continue
        for pat_id, dual in checked_duals.get(lang, []):
            if pat_id not in found_ids:
                healthy_certifications.append(
                    {
                        "language": lang,
                        "checked_pattern_id": pat_id,
                        "dual_pattern": dual,
                        "scanned_files_count": count,
                    }
                )
    receipt = ScanReceipt(
        scan_id=f"AP_SCAN_{datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%d_%H%M%S')}",
        timestamp_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        authority_effect="None",
        scanned_files_count=len(all_files),
        findings=findings,
        healthy_certifications=healthy_certifications,
        status="PASS" if not findings else "FINDINGS",
    )
    if output_path:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(json.dumps(asdict(receipt), indent=2), encoding="utf-8")
    return receipt


def main():
    parser = argparse.ArgumentParser(
        description="hunt_antipatterns.py: Scan codebase for colored anti-patterns."
    )
    parser.add_argument(
        "targets", nargs="*", default=["."], help="Target files or directories to scan."
    )
    parser.add_argument("--output", type=Path, default=None, help="Receipt output path.")
    parser.add_argument(
        "--ext", nargs="*", default=None, help="File extension(s) to scan (e.g. .lean .py)."
    )
    parser.add_argument("--summary", action="store_true", help="Print concise terminal summary.")
    args = parser.parse_args()
    repo_root = find_repo_root()
    target_paths = [Path(t) for t in args.targets]
    receipt = run_hunter(target_paths, repo_root, args.output, ext_filter=args.ext)
    if args.summary or not args.output:
        print(
            f"Scan ID: {receipt.scan_id} | Status: {receipt.status} | Files Scanned: {receipt.scanned_files_count}"
        )
        print(f"Total Anti-Patterns Detected: {len(receipt.findings)}")
        for f in receipt.findings[:10]:
            print(f"  [{f.pattern_id}] {f.file_path}:{f.line_number} -> {f.remediation_advice}")
        if len(receipt.findings) > 10:
            print(f"  ... and {len(receipt.findings) - 10} more findings.")
    sys.exit(0 if receipt.status == "PASS" else 1)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .pattern_finding import PatternFinding
    from .scan_receipt import ScanReceipt
