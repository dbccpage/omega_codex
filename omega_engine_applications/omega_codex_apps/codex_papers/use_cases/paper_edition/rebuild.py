"""Deterministic rebuild and harmonization engine for research paper packages.

Eliminates iterative review loops by synchronizing figures, Lean census,
manifests, checksums, and deterministic release archives in one pass.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from decimal import ROUND_DOWN, Decimal
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules  # noqa: F401  (registers the native paper-rules adapter)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.pandoc_build_rules import (
    describe_missing_glyphs,
    parse_missing_glyphs,
)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.ports import PaperRulesUnavailableError

# ==============================================================================
# PIPELINE ENUMERATIONS & TYPED STATUSES
# ==============================================================================

class StepStatus(str, Enum):
    """Execution status for an individual rebuild pipeline step."""
    PASS = "PASS"
    FAIL = "FAIL"
    SKIPPED = "SKIPPED"
    UPDATED = "UPDATED"


class PipelineStepName(str, Enum):
    """Strongly typed names for each step of the harmonization pipeline."""
    GENERATE_FIGURES = "generate_figures"
    LEAN_BUILD = "lean_build"
    LEAN_CENSUS = "lean_census"
    TEX_TABLE_WIDTHS = "tex_table_widths"
    PDF_REBUILD = "pdf_rebuild"
    REBUILD_RELEASE = "rebuild_release"
    REGEN_SHA256SUMS = "regen_sha256sums"
    BUILD_DEPOSIT_ZIP = "build_deposit_zip"
    CHECKSUM_MANIFESTS = "checksum_manifests"
    VERIFY_DEPOSIT = "verify_deposit"


# ==============================================================================
# CANONICAL PACKAGE PATHS & MANUSCRIPT PATTERNS
# ==============================================================================

class PaperPackagePaths:
    """Canonical relative file paths within a research paper package."""
    FIGURES_SCRIPT = Path("code/generate_figures.py")
    LEAN4_DIR = Path("lean4")
    LAKEFILE_LEAN = Path("lakefile.lean")
    LAKEFILE_TOML = Path("lakefile.toml")
    LEAN_CENSUS_TOOL = Path("tools/replay_lean_axiom_census.py")
    REBUILD_RELEASE_TOOL = Path("tools/rebuild_release.py")
    REGEN_SHA256_SCRIPT = Path("scripts/regen_sha256sums.py")
    BUILD_DEPOSIT_ZIP_SCRIPT = Path("scripts/build_deposit_zip.py")
    BUILD_PDF_SCRIPT = Path("scripts/build_pdf.py")
    VERIFY_DEPOSIT_SCRIPT = Path("verify_deposit.py")


class ManuscriptPatterns:
    """Canonical manuscript extensions and filtering rules."""
    EXT_MD = ".md"
    EXT_TEX = ".tex"
    EXT_PDF = ".pdf"
    EXT_LEAN = ".lean"

    EXCLUDED_FILENAMES = frozenset({
        "readme.md",
        "review_scope.md",
    })

    EXCLUDED_SUFFIXES = (
        "_change_log.md",
        "_claim_ledger.md",
        "_math_spine.md",
        "_supplement.md",
        "supplement.md",
    )


class ExecutionConstants:
    """Timeouts, buffer limits, and command flags."""
    DEFAULT_TIMEOUT_SEC = 120
    LEAN_BUILD_TIMEOUT_SEC = 300
    XELATEX_TIMEOUT_SEC = 180
    PDFTOTEXT_TIMEOUT_SEC = 60

    MAX_ERROR_CHARS_LEAN = 4000
    MAX_ERROR_CHARS_TEX = 2400
    TEX_PASS_COUNT = 3

    OVERFULL_HBOX_TOKEN = "Overfull \\hbox"
    MISSING_CHARACTER_TOKEN = "Missing character:"
    CENSUS_WRITE_FLAG = "--write"

    LAKE_BUILD_CMD = ("lake", "build")
    XELATEX_BASE_ARGS = (
        "xelatex",
        "-interaction=nonstopmode",
        "-halt-on-error",
        "-no-shell-escape",
    )
    PDFTOTEXT_LAYOUT_ARGS = ("pdftotext", "-layout")


class TableWidthConstants:
    """Decimal thresholds for normalizing Pandoc four-decimal equal widths."""
    SUM_UPPER_BOUND = Decimal("1.001")
    SUM_LOWER_BOUND = Decimal("1")
    TARGET_REDUCTION = Decimal("0.9999")
    QUANTIZE_FOUR_PLACES = Decimal("0.0001")


# Pre-compiled module-level regular expressions to avoid runtime compilation
RE_LONGTABLE_BLOCK = re.compile(r"\\begin\{longtable\}(.*?)(?=\\toprule)", re.DOTALL)
RE_REAL_FRACTION = re.compile(r"\\real\{(0\.\d{4})\}")
RE_WHITESPACE = re.compile(r"\s+")


# ==============================================================================
# STRUCTURED REBUILD RESULT MODELS
# ==============================================================================

@dataclass(frozen=True)
class RebuildStepRecord:
    """Typed record of an individual step execution."""
    step: PipelineStepName | str
    status: StepStatus
    details: str = ""

    def to_dict(self) -> Dict[str, str]:
        step_val = self.step.value if isinstance(self.step, Enum) else str(self.step)
        status_val = self.status.value if isinstance(self.status, Enum) else str(self.status)
        return {
            "step": step_val,
            "status": status_val,
            "details": self.details,
        }


class RebuildPackageResult(dict):
    """Typed result dictionary for paper package rebuild executions.

    Inherits from dict to ensure 100% transparent serialization with json.dumps(res)
    and backwards compatibility with dict-style indexing (res['success']) across all CLIs.
    """

    def __init__(self, paper_dir: Path) -> None:
        resolved_path = str(paper_dir.resolve())
        super().__init__(
            paper_dir=resolved_path,
            steps=[],
            success=True,
            errors=[],
        )

    @property
    def is_success(self) -> bool:
        return bool(self.get("success", False))

    @property
    def errors(self) -> List[str]:
        return self["errors"]

    @property
    def steps(self) -> List[Dict[str, str]]:
        return self["steps"]

    def record_step(
        self,
        step: PipelineStepName | str,
        status: StepStatus,
        details: str = "",
        verbose: bool = False,
    ) -> None:
        rec = RebuildStepRecord(step=step, status=status, details=details)
        self["steps"].append(rec.to_dict())
        if verbose:
            step_name = step.value if isinstance(step, Enum) else str(step)
            print(f"[{status.value}] {step_name}: {details}")

    def record_failure(
        self,
        step: PipelineStepName | str,
        error_message: str,
        details: str = "",
        verbose: bool = False,
    ) -> None:
        self["success"] = False
        self["errors"].append(error_message)
        self.record_step(step, StepStatus.FAIL, details=details or error_message, verbose=verbose)


# ==============================================================================
# PROCESS EXECUTION & ENVIRONMENT RESOLUTION
# ==============================================================================

def _run(cmd: List[str], cwd: Path, timeout: int = ExecutionConstants.DEFAULT_TIMEOUT_SEC) -> Tuple[int, str, str]:
    """Execute a subprocess command with UTF-8 capture and timeout handling."""
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            encoding="utf-8",
            errors="replace",
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return -1, "", f"Command timed out after {timeout}s: {' '.join(cmd)}"
    except Exception as exc:
        return -1, "", str(exc)


def _get_python_runner() -> List[str]:
    """Resolve Python interpreter honoring the Windows Python 3.12 pinning directive."""
    if sys.platform == "win32" and sys.version_info >= (3, 14):
        try:
            res = subprocess.run(["py", "-3.12", "--version"], capture_output=True, text=True)
            if res.returncode == 0:
                return ["py", "-3.12"]
        except Exception:
            pass
    return [sys.executable]


# ==============================================================================
# MANUSCRIPT RESOLUTION & TEX NORMALIZATION
# ==============================================================================

def find_root_manuscript(paper_dir: Path) -> Tuple[Optional[Path], List[str]]:
    """Locate the single authoritative manuscript Markdown file in the package root.

    Returns:
        (manuscript_path, all_found_candidates)
    """
    candidates = sorted(
        path for path in paper_dir.glob(f"*{ManuscriptPatterns.EXT_MD}")
        if path.name.lower() not in ManuscriptPatterns.EXCLUDED_FILENAMES
        and not path.name.lower().endswith(ManuscriptPatterns.EXCLUDED_SUFFIXES)
    )
    if len(candidates) == 1:
        return candidates[0], [c.name for c in candidates]
    return None, [c.name for c in candidates]


def _fix_rounded_equal_table_widths(tex: Path) -> bool:
    """Correct Pandoc's four-decimal equal widths only when rounding exceeds 1.0000."""
    original = tex.read_text(encoding="utf-8")

    def normalize(match: re.Match[str]) -> str:
        block = match.group(0)
        widths = RE_REAL_FRACTION.findall(block)
        if len(widths) < 2 or len(set(widths)) != 1:
            return block
        total = Decimal(widths[0]) * len(widths)
        if not (TableWidthConstants.SUM_LOWER_BOUND < total <= TableWidthConstants.SUM_UPPER_BOUND):
            return block
        replacement = (TableWidthConstants.TARGET_REDUCTION / len(widths)).quantize(
            TableWidthConstants.QUANTIZE_FOUR_PLACES, rounding=ROUND_DOWN
        )
        return block.replace(f"\\real{{{widths[0]}}}", f"\\real{{{replacement}}}")

    revised = RE_LONGTABLE_BLOCK.sub(normalize, original)
    if revised != original:
        tex.write_text(revised, encoding="utf-8", newline="")
        return True
    return False


def _extract_pdf_layout_text(pdf_path: Path, cwd: Path) -> Optional[str]:
    """Extract normalized plain text from a compiled PDF using pdftotext."""
    cmd = list(ExecutionConstants.PDFTOTEXT_LAYOUT_ARGS) + [str(pdf_path), "-"]
    code, stdout, _ = _run(cmd, cwd=cwd, timeout=ExecutionConstants.PDFTOTEXT_TIMEOUT_SEC)
    if code == 0 and stdout.strip():
        return RE_WHITESPACE.sub(" ", stdout).strip()
    return None


# ==============================================================================
# PIPELINE STEP IMPLEMENTATIONS
# ==============================================================================

def _execute_figures_step(paper_dir: Path, py_runner: List[str], res: RebuildPackageResult, verbose: bool) -> None:
    """Step 1: Execute figure generation script if present."""
    fig_script = paper_dir / PaperPackagePaths.FIGURES_SCRIPT
    if not fig_script.is_file():
        res.record_step(
            PipelineStepName.GENERATE_FIGURES,
            StepStatus.SKIPPED,
            f"No {PaperPackagePaths.FIGURES_SCRIPT.as_posix()} present",
            verbose=verbose,
        )
        return

    code, stdout, stderr = _run(py_runner + [str(fig_script)], cwd=paper_dir)
    if code != 0:
        err = f"Figure generation failed: {stderr or stdout}"
        res.record_failure(PipelineStepName.GENERATE_FIGURES, err, verbose=verbose)
    else:
        res.record_step(PipelineStepName.GENERATE_FIGURES, StepStatus.PASS, stdout.strip(), verbose=verbose)


def _execute_lean_step(paper_dir: Path, py_runner: List[str], res: RebuildPackageResult, verbose: bool) -> None:
    """Step 2: Build Lean 4 package and regenerate axiom census."""
    lean_dir = paper_dir / PaperPackagePaths.LEAN4_DIR
    has_lakefile = (
        lean_dir.is_dir()
        and (
            (lean_dir / PaperPackagePaths.LAKEFILE_LEAN).is_file()
            or (lean_dir / PaperPackagePaths.LAKEFILE_TOML).is_file()
        )
    )
    if not has_lakefile:
        res.record_step(
            PipelineStepName.LEAN_BUILD,
            StepStatus.SKIPPED,
            f"No {PaperPackagePaths.LEAN4_DIR.as_posix()} lakefile present",
            verbose=verbose,
        )
        return

    # Execute lake build
    cmd = list(ExecutionConstants.LAKE_BUILD_CMD)
    code, stdout, stderr = _run(cmd, cwd=lean_dir, timeout=ExecutionConstants.LEAN_BUILD_TIMEOUT_SEC)

    if code != 0:
        err_snippet = (stdout + "\n" + stderr)[-ExecutionConstants.MAX_ERROR_CHARS_LEAN:]
        err = f"lake build failed; historical axiom reports cannot replace a current build: {err_snippet}"
        res.record_failure(PipelineStepName.LEAN_BUILD, err, details=stderr or stdout, verbose=verbose)
        return

    # Lake build passed; regenerate census if census tool is present
    census_tool = paper_dir / PaperPackagePaths.LEAN_CENSUS_TOOL
    if census_tool.is_file():
        ccode, cstdout, cstderr = _run(
            py_runner + [str(census_tool), ExecutionConstants.CENSUS_WRITE_FLAG],
            cwd=paper_dir,
        )
        if ccode != 0:
            err = f"Lean census generation failed: {cstderr or cstdout}"
            res.record_failure(PipelineStepName.LEAN_CENSUS, err, details=cstderr or cstdout, verbose=verbose)
        else:
            res.record_step(
                PipelineStepName.LEAN_CENSUS,
                StepStatus.PASS,
                "Census.lean regenerated",
                verbose=verbose,
            )
    else:
        res.record_step(
            PipelineStepName.LEAN_CENSUS,
            StepStatus.PASS,
            "lake build passed (no census tool)",
            verbose=verbose,
        )


def _missing_glyph_report(log: str) -> str:
    """Describe dropped characters, or return an empty string when the log reports none.

    XeLaTeX exits 0 while dropping these characters from the PDF. The log line
    alone decides the failure, so a build needs no native host. The host, when
    it is there, adds the counts and the suggested preamble mapping.
    """
    lines = [line.strip() for line in log.splitlines() if ExecutionConstants.MISSING_CHARACTER_TOKEN in line]
    if not lines:
        return ""
    try:
        counts = parse_missing_glyphs(log)
        if counts:
            return describe_missing_glyphs(counts)
    except PaperRulesUnavailableError:
        pass
    distinct = list(dict.fromkeys(lines))
    more = f"; and {len(distinct) - 10} more" if len(distinct) > 10 else ""
    return "; ".join(distinct[:10]) + more


def _execute_pdf_rebuild_step(paper_dir: Path, res: RebuildPackageResult, verbose: bool) -> None:
    """Step 3: Regenerate from Markdown when a builder is supplied, then compile TeX."""
    manuscript, candidates = find_root_manuscript(paper_dir)
    if manuscript is None:
        err = f"Expected one root manuscript Markdown, found {candidates}"
        res.record_failure(PipelineStepName.PDF_REBUILD, err, details="Ambiguous or missing manuscript", verbose=verbose)
        return

    tex = manuscript.with_suffix(ManuscriptPatterns.EXT_TEX)
    pdf = manuscript.with_suffix(ManuscriptPatterns.EXT_PDF)
    builder = paper_dir / PaperPackagePaths.BUILD_PDF_SCRIPT
    if builder.is_file():
        code, stdout, stderr = _run(_get_python_runner() + [str(builder)], cwd=paper_dir,
                                    timeout=ExecutionConstants.LEAN_BUILD_TIMEOUT_SEC)
        if code != 0:
            res.record_failure(PipelineStepName.PDF_REBUILD,
                               f"Markdown PDF builder failed: {stderr or stdout}",
                               details="Manuscript regeneration failed", verbose=verbose)
            return
    if not tex.is_file():
        err = f"Missing TeX source for {manuscript.name}"
        res.record_failure(PipelineStepName.PDF_REBUILD, err, details="TeX source missing", verbose=verbose)
        return

    if builder.is_file():
        binding = re.search(r"(?m)^% manuscript-sha256: ([0-9a-f]{64})$", tex.read_text(encoding="utf-8"))
        if binding is None or binding[1] != hashlib.sha256(manuscript.read_bytes()).hexdigest():
            res.record_failure(PipelineStepName.PDF_REBUILD,
                               "TeX is not bound to the current Markdown manuscript",
                               details="Missing or stale manuscript SHA-256", verbose=verbose)
            return

    if builder.is_file() and (paper_dir / "scripts/paper_spine.py").is_file():
        code, stdout, stderr = _run(
            _get_python_runner() + [str(paper_dir / "scripts/paper_spine.py"), "verify"],
            cwd=paper_dir, timeout=ExecutionConstants.LEAN_BUILD_TIMEOUT_SEC)
        if code != 0:
            res.record_failure(PipelineStepName.PDF_REBUILD, stderr or stdout, verbose=verbose)
            return
        res.record_step(PipelineStepName.PDF_REBUILD, StepStatus.UPDATED,
                        "Canonical spine checked; fresh PDF and ordered MD/TeX/text formula checks bound to file hashes",
                        verbose=verbose)
        return

    if _fix_rounded_equal_table_widths(tex):
        res.record_step(
            PipelineStepName.TEX_TABLE_WIDTHS,
            StepStatus.UPDATED,
            "Corrected rounded equal widths exceeding the table line",
            verbose=verbose,
        )

    with tempfile.TemporaryDirectory(prefix=f"{paper_dir.name}-pdf-") as output_dir:
        compiled_pdf = Path(output_dir) / pdf.name
        for pass_index in range(1, ExecutionConstants.TEX_PASS_COUNT + 1):
            cmd = list(ExecutionConstants.XELATEX_BASE_ARGS) + [f"-output-directory={output_dir}", tex.name]
            code, stdout, stderr = _run(cmd, cwd=paper_dir, timeout=ExecutionConstants.XELATEX_TIMEOUT_SEC)
            if code != 0 or ExecutionConstants.OVERFULL_HBOX_TOKEN in stdout:
                err_snippet = (stdout + "\n" + stderr)[-ExecutionConstants.MAX_ERROR_CHARS_TEX:]
                err = f"TeX pass {pass_index} failed or overfull: {err_snippet}"
                res.record_failure(
                    PipelineStepName.PDF_REBUILD,
                    err,
                    details=f"TeX pass {pass_index} did not pass",
                    verbose=verbose,
                )
                return

        compiled_log = Path(output_dir) / f"{tex.stem}.log"
        if compiled_log.is_file():
            missing = _missing_glyph_report(compiled_log.read_text(encoding="utf-8", errors="replace"))
            if missing:
                res.record_failure(
                    PipelineStepName.PDF_REBUILD,
                    f"TeX log reports missing glyphs: {missing}",
                    details="Glyphs dropped from PDF",
                    verbose=verbose,
                )
                return

        if not compiled_pdf.is_file():
            res.record_failure(
                PipelineStepName.PDF_REBUILD,
                "TeX produced no PDF",
                details="PDF missing",
                verbose=verbose,
            )
            return

        compiled_text = _extract_pdf_layout_text(compiled_pdf, cwd=paper_dir)
        if compiled_text is None:
            res.record_failure(
                PipelineStepName.PDF_REBUILD,
                "Cannot extract current TeX PDF text",
                details="PDF text extraction failed",
                verbose=verbose,
            )
            return

        # Text equality cannot detect changed diagrams, signs without text mappings,
        # fonts, or geometry. Always retain the freshly compiled artifact.
        if not pdf.is_file() or pdf.read_bytes() != compiled_pdf.read_bytes():
            shutil.copyfile(compiled_pdf, pdf)
            res.record_step(
                PipelineStepName.PDF_REBUILD,
                StepStatus.UPDATED,
                "Deposited PDF text synchronized with TeX",
                verbose=verbose,
            )
        else:
            res.record_step(
                PipelineStepName.PDF_REBUILD,
                StepStatus.PASS,
                "Deposited PDF text matches current TeX" + (" regenerated from Markdown" if builder.is_file() else ""),
                verbose=verbose,
            )


def _execute_manifests_step(paper_dir: Path, py_runner: List[str], res: RebuildPackageResult, verbose: bool) -> None:
    """Step 4: Regenerate SHA-256 checksum manifests and release zip."""
    rebuild_tool = paper_dir / PaperPackagePaths.REBUILD_RELEASE_TOOL
    regen_script = paper_dir / PaperPackagePaths.REGEN_SHA256_SCRIPT

    if rebuild_tool.is_file():
        code, stdout, stderr = _run(py_runner + [str(rebuild_tool)], cwd=paper_dir)
        if code != 0:
            err = f"rebuild_release failed: {stderr or stdout}"
            res.record_failure(PipelineStepName.REBUILD_RELEASE, err, details=stderr or stdout, verbose=verbose)
        else:
            res.record_step(PipelineStepName.REBUILD_RELEASE, StepStatus.PASS, stdout.strip(), verbose=verbose)
    elif regen_script.is_file():
        code, stdout, stderr = _run(py_runner + [str(regen_script)], cwd=paper_dir)
        if code != 0:
            err = f"regen_sha256sums failed: {stderr or stdout}"
            res.record_failure(PipelineStepName.REGEN_SHA256SUMS, err, details=stderr or stdout, verbose=verbose)
            return

        res.record_step(PipelineStepName.REGEN_SHA256SUMS, StepStatus.PASS, stdout.strip(), verbose=verbose)

        # Build deposit zip if script is present
        zip_script = paper_dir / PaperPackagePaths.BUILD_DEPOSIT_ZIP_SCRIPT
        if zip_script.is_file():
            zcode, zstdout, zstderr = _run(py_runner + [str(zip_script)], cwd=paper_dir)
            if zcode != 0:
                err = f"build_deposit_zip failed: {zstderr or zstdout}"
                res.record_failure(PipelineStepName.BUILD_DEPOSIT_ZIP, err, details=zstderr or zstdout, verbose=verbose)
            else:
                res.record_step(PipelineStepName.BUILD_DEPOSIT_ZIP, StepStatus.PASS, zstdout.strip(), verbose=verbose)
    else:
        err = "No rebuild_release.py or regen_sha256sums.py found in package"
        res.record_failure(
            PipelineStepName.CHECKSUM_MANIFESTS,
            err,
            details="Missing manifest update script",
            verbose=verbose,
        )


def _execute_deposit_verification_step(paper_dir: Path, py_runner: List[str], res: RebuildPackageResult, verbose: bool) -> None:
    """Step 5: Execute deposit verification script if present."""
    verifier = paper_dir / PaperPackagePaths.VERIFY_DEPOSIT_SCRIPT
    if not verifier.is_file():
        res.record_step(
            PipelineStepName.VERIFY_DEPOSIT,
            StepStatus.SKIPPED,
            f"No {PaperPackagePaths.VERIFY_DEPOSIT_SCRIPT.as_posix()} present",
            verbose=verbose,
        )
        return

    code, stdout, stderr = _run(py_runner + [str(verifier)], cwd=paper_dir)
    if code != 0:
        err = f"verify_deposit failed: {stderr or stdout}"
        res.record_failure(PipelineStepName.VERIFY_DEPOSIT, err, details=stderr or stdout, verbose=verbose)
    else:
        res.record_step(PipelineStepName.VERIFY_DEPOSIT, StepStatus.PASS, stdout.strip(), verbose=verbose)


# ==============================================================================
# PRIMARY HARMONIZATION ENTRY POINT
# ==============================================================================

def rebuild_package(paper_dir: Path, verbose: bool = False) -> Dict[str, Any]:
    """Execute the deterministic harmonization pipeline on a research paper package.

    Returns:
        RebuildPackageResult containing execution steps, success status, and collected errors.
    """
    paper_dir = paper_dir.resolve()
    if not paper_dir.is_dir():
        raise FileNotFoundError(f"Paper directory not found: {paper_dir}")

    py_runner = _get_python_runner()
    res = RebuildPackageResult(paper_dir=paper_dir)

    # 1. Figures generation
    _execute_figures_step(paper_dir, py_runner, res, verbose)

    # 2. Lean Lake build & Census regeneration
    _execute_lean_step(paper_dir, py_runner, res, verbose)

    # 3. PDF Rebuild & Table Normalization
    _execute_pdf_rebuild_step(paper_dir, res, verbose)

    # Abort downstream manifest hashing if upstream build failed
    if not res.is_success:
        return res

    # 4. Checksum manifests and release zip
    _execute_manifests_step(paper_dir, py_runner, res, verbose)

    # 5. Deposit verification
    _execute_deposit_verification_step(paper_dir, py_runner, res, verbose)

    return res
