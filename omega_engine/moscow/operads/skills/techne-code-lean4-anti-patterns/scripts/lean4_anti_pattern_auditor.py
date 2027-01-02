"""Lean 4 anti-pattern auditor.

Patterns 001 to 004 are described in omega_engine_operads/patterns/anti/lean4/, and 005 and
later in omega_engine/moscow/operads/encyclopedia/patterns/anti/lean4/:
  AP_LN_001 sorry outside comments
  AP_LN_002 lake build or lake update in a shell script with no lake exe cache get
  AP_LN_003 thermodynamic_limit theorem line with no finite envelope word
  AP_LN_005 Lean file in a package folder that no Lake target builds (--package)

AP_LN_006 to AP_LN_008 need elaborated types and live in StatementCensus.lean.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Set

if __package__ in (None, ""):
    # .../omega_engine/moscow/operads/skills/<skill>/scripts, or .../.claude/skills/<skill>/scripts
    for _parent in Path(__file__).resolve().parents:
        if (_parent / "omega_engine" / "moscow" / "operads" / "anti_pattern_hunter").is_dir():
            sys.path.insert(0, str(_parent))
            break

from omega_engine.moscow.operads.anti_pattern_hunter import strip_lean_comments_by_line

SKIP_DIRS = frozenset(
    {
        ".git",
        ".lake",
        ".venv",
        "venv",
        "target",
        "node_modules",
        "__pycache__",
        "quarantine",
        "archive",
        "omega_engine_library",
    }
)
SHELL_SUFFIXES = {".ps1", ".sh", ".bat", ".cmd"}
LAKE_CMD = re.compile(r"^\s*lake\s+(build|update)\b")
THEOREM_LIMIT = re.compile(r"\btheorem\b.*thermodynamic_limit\b")
FINITE_ENVELOPE = re.compile(r"\b(finite|envelope|residual)\b")


def _walk(root: Path) -> Iterable[Path]:
    if root.is_file():
        yield root
        return
    for path in root.rglob("*"):
        if not path.is_file():
            continue
        if any(part in SKIP_DIRS or part.startswith(".") for part in path.relative_to(root).parts):
            continue
        yield path


def _lean_code(text: str) -> List[tuple[int, str]]:
    """Return (line_number, code) with comments and string text removed. Holes of
    interpolated strings are code and stay."""
    return [
        (number, code.strip())
        for number, code in enumerate(strip_lean_comments_by_line(text.splitlines()), 1)
    ]


IMPORT = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([^\s]+)")


def _module_path(source: Path, module: str) -> Path:
    """Path of a module without its suffix."""
    return source.joinpath(*(quoted or plain for quoted, plain in re.findall(r"«([^»]*)»|([^.«»]+)", module)))


def _module_file(source: Path, module: str) -> Path:
    path = _module_path(source, module)
    return path.with_name(path.name + ".lean")


def _glob_files(source: Path, glob: str) -> List[Path]:
    """Lake's three globs: `A` is A, `A.+` is its submodules, `A.*` is both."""
    if not glob.endswith((".*", ".+")):
        return [_module_file(source, glob)]
    inside = sorted(_module_path(source, glob[:-2]).rglob("*.lean"))
    return inside if glob.endswith(".+") else [_module_file(source, glob[:-2]), *inside]


def _names(value: Any) -> List[str]:
    return [value] if isinstance(value, str) else list(value)


def _target_files(config: Path, package: Path) -> List[Path]:
    """Files that the targets of `config` with source folder `package` build directly."""
    data = tomllib.loads(config.read_text(encoding="utf-8"))
    base = config.parent / data.get("srcDir", ".")
    files: List[Path] = []
    for lib in data.get("lean_lib", []):
        if (base / lib.get("srcDir", ".")).resolve() == package:
            for glob in _names(lib.get("globs", lib.get("roots", lib["name"]))):
                files += _glob_files(package, glob)
    for exe in data.get("lean_exe", []):
        if (base / exe.get("srcDir", ".")).resolve() == package:
            files.append(_module_file(package, exe.get("root", exe["name"])))
    return files


def unbuilt_files(package: Path) -> List[Path]:
    """Lean files of `package` that no target of its lakefile, or of a child lakefile whose
    `srcDir` is `package`, builds or imports, and that its README does not list as not built."""
    package = package.resolve()
    reached: Set[Path] = set()
    queue: List[Path] = []
    for config in [package / "lakefile.toml", *sorted(package.glob("*/lakefile.toml"))]:
        if not config.is_file():
            continue
        queue += _target_files(config, package)
    while queue:
        path = queue.pop()
        if path in reached or not path.is_file():
            continue
        reached.add(path)
        for _, code in _lean_code(path.read_text(encoding="utf-8", errors="replace")):
            match = IMPORT.match(code)
            if match:
                queue.append(_module_file(package, match.group(1)))
    readme = package / "README.md"
    listed = ""
    if readme.is_file():
        section = re.split(r"^#+\s*Not built\b.*$", readme.read_text(encoding="utf-8"), flags=re.M | re.I)
        listed = re.split(r"^#", section[1], flags=re.M)[0] if len(section) > 1 else ""
    return sorted(
        path for path in package.glob("*.lean")
        if path not in reached and not re.search(rf"(?<![\w.]){re.escape(path.name)}(?!\w)", listed)
    )


def audit_package(package: Path) -> List[Dict[str, Any]]:
    return [
        {
            "id": "AP_LN_005",
            "file": path.as_posix(),
            "line": 1,
            "severity": "MAJOR",
            "anti_pattern": "lean_file_outside_build_targets",
            "repair": "Add the module to a Lake target, or list it under 'Not built' in the package README.",
        }
        for path in unbuilt_files(package)
    ]


def audit(root: Path) -> List[Dict[str, Any]]:
    findings: List[Dict[str, Any]] = []
    for path in _walk(root):
        suffix = path.suffix.lower()
        if suffix == ".lean":
            text = path.read_text(encoding="utf-8", errors="replace")
            for number, code in _lean_code(text):
                if re.search(r"\bsorry\b", code):
                    findings.append(
                        {
                            "id": "AP_LN_001",
                            "file": path.as_posix(),
                            "line": number,
                            "severity": "BLOCKER",
                            "anti_pattern": "unmechanized_sorry_proof_claim",
                            "repair": "Remove sorry and check the axiom list.",
                        }
                    )
                if THEOREM_LIMIT.search(code) and not FINITE_ENVELOPE.search(code):
                    findings.append(
                        {
                            "id": "AP_LN_003",
                            "file": path.as_posix(),
                            "line": number,
                            "severity": "MAJOR",
                            "anti_pattern": "unhedged_thermodynamic_limit_assertion",
                            "repair": "Name the finite envelope or residual on the theorem line.",
                        }
                    )
        elif suffix in SHELL_SUFFIXES:
            text = path.read_text(encoding="utf-8", errors="replace")
            if "lake exe cache get" in text:
                continue
            for number, line in enumerate(text.splitlines(), 1):
                if LAKE_CMD.search(line):
                    findings.append(
                        {
                            "id": "AP_LN_002",
                            "file": path.as_posix(),
                            "line": number,
                            "severity": "MAJOR",
                            "anti_pattern": "unconstrained_lake_mathlib_rebuild",
                            "repair": "Run lake exe cache get before lake build or lake update.",
                        }
                    )
                    break
    return findings


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Lean 4 anti-pattern auditor")
    parser.add_argument("--path", default=".", help="File or directory to audit")
    parser.add_argument(
        "--package",
        default=None,
        help="Lake package folder: also report its Lean files that no target builds",
    )
    parser.add_argument("--report-out", default=None, help="JSON receipt path")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit 1 when any finding is present",
    )
    args = parser.parse_args(argv)
    target = Path(args.path)
    if not target.exists():
        print(f"Target path does not exist: {target}", file=sys.stderr)
        return 2
    findings = audit(target)
    if args.package:
        package = Path(args.package)
        if not (package / "lakefile.toml").is_file():
            print(f"No lakefile.toml in {package}", file=sys.stderr)
            return 2
        findings += audit_package(package)
    payload = {
        "authority_effect": "None",
        "audited_path": str(target),
        "total_findings": len(findings),
        "findings": findings,
    }
    if args.report_out:
        out = Path(args.report_out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Lean 4 anti-pattern findings: {len(findings)}")
    if args.package:
        for row in findings:
            print(f"{row['id']} {row['file']}:{row['line']}")
    if args.check and findings:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
