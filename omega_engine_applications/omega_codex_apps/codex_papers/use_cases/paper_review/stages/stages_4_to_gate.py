"""Stages 4 through 6 and republication gate for paper review swarm.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple

import omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules  # noqa: F401  (registers the native paper-rules adapter)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.pandoc_build_rules import (
    describe_missing_glyphs,
    parse_missing_glyphs,
)

from ..checklist import CACHES, audit
from .common import _get_python_runner, _run_cmd
from .models import StageResult


def run_stage_4(paper_dir: pathlib.Path, dev_only: bool = False) -> StageResult:
    res = StageResult(4, "interactive_pedagogy_and_replay", "PASS")
    if dev_only:
        res.status = "NOT_APPLICABLE"
        res.details["note"] = "Notebook replay skipped in dev-only mode."
        return res
    notebooks = sorted((paper_dir / "jupyter_notebooks").glob("*.ipynb"))
    if not notebooks:
        res.status = "NOT_APPLICABLE"
        res.details["note"] = "No local notebooks found."
        return res
    try:
        import nbformat
        from nbclient import NotebookClient
    except ImportError as exc:
        res.status = "FAIL"
        res.errors.append(f"Notebook replay dependencies unavailable: {exc}")
        return res
    kernel_python = pathlib.Path(os.environ.get("OMEGA_REVIEW_KERNEL_PYTHON", sys.executable)).absolute()
    if not kernel_python.is_file():
        res.status = "FAIL"
        res.errors.append(f"Configured notebook kernel interpreter does not exist: {kernel_python}")
        return res
    with tempfile.TemporaryDirectory(prefix="omega-review-kernel-") as kernel_root:
        spec_dir = pathlib.Path(kernel_root) / "kernels" / "omega-review-python"
        spec_dir.mkdir(parents=True)
        (spec_dir / "kernel.json").write_text(
            json.dumps({
                "argv": [str(kernel_python), "-m", "ipykernel_launcher", "-f", "{connection_file}"],
                "display_name": "Omega review Python", "language": "python",
            }), encoding="utf-8"
        )
        prior_jupyter_path = os.environ.get("JUPYTER_PATH")
        os.environ["JUPYTER_PATH"] = kernel_root + (os.pathsep + prior_jupyter_path if prior_jupyter_path else "")
        try:
            res.details["kernel_python"] = str(kernel_python)
            for notebook in notebooks:
                try:
                    stored = nbformat.read(notebook, as_version=4)
                    executed = nbformat.read(notebook, as_version=4)
                    NotebookClient(
                        executed,
                        timeout=180,
                        kernel_name="omega-review-python",
                        resources={"metadata": {"path": str(paper_dir)}},
                    ).execute()
                    stored_cells = [cell for cell in stored.cells if cell.cell_type == "code"]
                    executed_cells = [cell for cell in executed.cells if cell.cell_type == "code"]
                    if len(stored_cells) != len(executed_cells) or any(
                        old.execution_count != new.execution_count
                        or json.dumps(old.outputs, sort_keys=True) != json.dumps(new.outputs, sort_keys=True)
                        for old, new in zip(stored_cells, executed_cells)
                    ):
                        res.status = "FAIL"
                        res.errors.append(f"Fresh notebook output differs from deposited cells: {notebook.name}")
                    else:
                        res.details[notebook.name] = {"status": "PASS", "code_cells": len(stored_cells)}
                except Exception as exc:
                    res.status = "FAIL"
                    res.errors.append(f"Notebook replay failed for {notebook.name}: {exc}")
        finally:
            if prior_jupyter_path is None:
                os.environ.pop("JUPYTER_PATH", None)
            else:
                os.environ["JUPYTER_PATH"] = prior_jupyter_path
    return res


# -----------------------------------------------------------------------------
# Stage 5: Documentation, Formatting & Monograph
# -----------------------------------------------------------------------------
def run_stage_5(paper_dir: pathlib.Path, monograph: pathlib.Path) -> StageResult:
    res = StageResult(5, "documentation_and_monograph", "PASS")
    changelogs = list(paper_dir.glob("*change_log.md"))
    if not changelogs:
        res.warnings.append("Missing companion change log (*_change_log.md)")
    else:
        res.details["change_log"] = changelogs[0].name
    tex = monograph.with_suffix(".tex")
    deposited_pdf = monograph.with_suffix(".pdf")
    if not tex.is_file() or not deposited_pdf.is_file():
        res.status = "FAIL"
        res.errors.append("Matching TeX source and deposited PDF are required for current-source review")
        return res

    if (paper_dir / "scripts/build_pdf.py").is_file():
        binding = re.search(r"(?m)^% manuscript-sha256: ([0-9a-f]{64})$", tex.read_text(encoding="utf-8"))
        current_sha = hashlib.sha256(monograph.read_bytes()).hexdigest()
        if binding is None or binding[1] != current_sha:
            res.status = "FAIL"
            res.errors.append("TeX is not bound to the current Markdown manuscript")
            return res
        res.details["manuscript_sha256"] = current_sha
    with tempfile.TemporaryDirectory(prefix=f"{paper_dir.name}-tex-") as output_dir:
        for pass_index in range(1, 4):
            code, stdout, stderr = _run_cmd(
                ["xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape",
                 f"-output-directory={output_dir}", tex.name],
                cwd=paper_dir,
                timeout=180,
            )
            if code != 0:
                res.status = "FAIL"
                res.errors.append(f"TeX pass {pass_index} failed (exit {code}): {(stdout + chr(10) + stderr)[-2400:]}")
                return res
            if "Overfull \\hbox" in stdout:
                res.status = "FAIL"
                res.errors.append(f"TeX pass {pass_index} reports overfull lines")
        compiled_pdf = pathlib.Path(output_dir) / deposited_pdf.name
        if not compiled_pdf.is_file():
            res.status = "FAIL"
            res.errors.append("Three TeX passes completed without producing the expected PDF")
            return res
        compiled_log = pathlib.Path(output_dir) / f"{tex.stem}.log"
        missing = (
            parse_missing_glyphs(compiled_log.read_text(encoding="utf-8", errors="replace"))
            if compiled_log.is_file()
            else {}
        )
        res.details["missing_glyphs"] = sum(missing.values())
        if missing:
            res.status = "FAIL"
            res.errors.append(f"TeX log reports glyphs dropped from the PDF: {describe_missing_glyphs(missing)}")
        extracted = []
        for pdf in (deposited_pdf, compiled_pdf):
            code, stdout, stderr = _run_cmd(["pdftotext", "-layout", str(pdf), "-"], cwd=paper_dir, timeout=60)
            if code != 0 or not stdout.strip():
                res.status = "FAIL"
                res.errors.append(f"PDF text extraction failed for {pdf.name}: {stderr or stdout}")
                return res
            extracted.append(re.sub(r"\s+", " ", stdout).strip())
        if extracted[0] != extracted[1]:
            res.status = "FAIL"
            res.errors.append("Deposited PDF text differs from the current three-pass TeX build")
        res.details["pdf_text_sha256"] = hashlib.sha256(extracted[1].encode("utf-8")).hexdigest()
        res.details["visual_inspection"] = "NOT_VERIFIED"
    return res


# -----------------------------------------------------------------------------
# Stage 6: Packaging, Release ZIP Bundling & Checksum Witness
# -----------------------------------------------------------------------------
def run_stage_6(
    paper_dir: pathlib.Path,
    prior_stages: List[StageResult],
    verbose: bool = False,
) -> StageResult:
    """Verify the frozen release without modifying any package bytes."""
    res = StageResult(6, "packaging_and_release_bundle", "PASS")
    _ = prior_stages, verbose
    py_runner = _get_python_runner()
    candidate_checks = [
        (paper_dir / "tools" / "rebuild_release.py", ["--check"]),
        (paper_dir / "verify_deposit.py", []),
    ]
    checks = [(script, args) for script, args in candidate_checks if script.is_file()]
    if not checks:
        res.status = "FAIL"
        res.errors.append("Required release verifier missing: neither tools/rebuild_release.py nor verify_deposit.py was found")
        return res
    for script, arguments in checks:
        code, stdout, stderr = _run_cmd([*py_runner, str(script), *arguments], cwd=paper_dir, timeout=180)
        if code != 0:
            res.status = "FAIL"
            res.errors.append(f"{script.name} verification failed (exit {code}): {stderr or stdout}")
        else:
            res.details[script.name] = "PASS"
    return res


# -----------------------------------------------------------------------------
# Stage Ω: Canonical Severe Zenodo Republication Gate
# -----------------------------------------------------------------------------
def run_republication_gate(
    paper_dir: pathlib.Path,
    monograph: pathlib.Path,
    evidence_path: Optional[pathlib.Path] = None,
) -> StageResult:
    details = audit(paper_dir, monograph, evidence_path)
    errors = list(details["errors"])
    errors.extend(f"{item['id']} {item['status']}: {item['requirement']}"
                  for item in details["checks"] if item["status"] not in ("PASS", "NOT_APPLICABLE"))
    return StageResult(99, "canonical_severe_zenodo_republication_gate", details["status"],
                       details=details, errors=errors)

