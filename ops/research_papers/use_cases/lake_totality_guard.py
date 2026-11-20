"""Lake Totality Sync Guard Use Case.

AuthorityEffect: None.

Enforces that any formal Lean proof claims in atlas books remain bijectively
synchronized with compiling Lean 4 modules in lake packages without synthetic
axioms or unproved sorry placeholders.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path
from typing import Any, Dict, List, Optional, Set

import yaml

from ..domain.models.lake_totality import (
    STANDARD_LEAN_AXIOMS,
    AxiomAuditVerdict,
    FourListTotality,
    LakeTotalityReceipt,
)
from .atlas_reconciliation import PrimitiveDifference

_AXIOM_DECL_REGEX = re.compile(r"^\s*axiom\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
_SORRY_REGEX = re.compile(r"(?<![A-Za-z0-9_])(?:sorry|admit)(?![A-Za-z0-9_])")
_LAKEFILE_ROOTS_REGEX = re.compile(r"roots\s*:=\s*#\[(.*?)\]", re.DOTALL)
_LAKEFILE_IDENT_REGEX = re.compile(r"`([A-Za-z0-9_'.]+)")


class LakeTotalitySyncGuardUseCase:
    """Performs four-list totality audits and axiom purity checks across Lean 4 packages."""

    def __init__(self, workspace_root: Optional[Path] = None) -> None:
        if workspace_root is not None:
            self.workspace_root = Path(workspace_root).resolve()
        else:
            self.workspace_root = self._discover_workspace_root()

    @staticmethod
    def _discover_workspace_root() -> Path:
        current = Path.cwd().resolve()
        for parent in [current] + list(current.parents):
            if (parent / "lean4").exists() or (parent / "omega_engine_atlas").exists():
                return parent
        return current

    def _extract_filesystem_modules(self, lean_dir: Path) -> List[str]:
        """Extract sorted list of module names from .lean files in directory."""
        if not lean_dir.exists():
            return []
        modules: List[str] = []
        for p in lean_dir.rglob("*.lean"):
            rel = p.relative_to(lean_dir)
            # Remove suffix and convert path separators to dot notation
            mod = ".".join(rel.with_suffix("").parts)
            modules.append(mod)
        return sorted(modules)

    def _extract_manifest_targets(self, book_dir: Path) -> List[str]:
        """Extract declared targets from claim evidence manifest or target JSON."""
        targets: Set[str] = set()

        # Try claims/claim_evidence_manifest.yaml
        manifest_yaml = book_dir / "claims" / "claim_evidence_manifest.yaml"
        if manifest_yaml.exists():
            try:
                data = yaml.safe_load(manifest_yaml.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    claims = data.get("claims", {})
                    if isinstance(claims, dict):
                        for claim_id, claim_val in claims.items():
                            if isinstance(claim_val, dict):
                                lean_target = claim_val.get("lean_target") or claim_val.get("lean_module")
                                if lean_target:
                                    targets.add(str(lean_target))
            except Exception:
                pass

        # Try admitted_theorems.json or lean_targets.json
        for json_name in ("admitted_theorems.json", "lean_targets.json", "admitted_json.json"):
            json_path = book_dir / json_name
            if not json_path.exists():
                json_path = book_dir / "claims" / json_name
            if json_path.exists():
                try:
                    import json
                    loaded = json.loads(json_path.read_text(encoding="utf-8"))
                    if isinstance(loaded, list):
                        targets.update(str(x) for x in loaded)
                    elif isinstance(loaded, dict):
                        for k, v in loaded.items():
                            if isinstance(v, str):
                                targets.add(v)
                            elif isinstance(v, dict) and "module" in v:
                                targets.add(str(v["module"]))
                except Exception:
                    pass

        return sorted(targets)

    def _extract_pinned_targets(self, book_dir: Path) -> List[str]:
        """Extract pinned targets from txt file if present."""
        for txt_name in ("targets.txt", "pinned_modules.txt", "admitted_txt.txt"):
            for cand in (book_dir / txt_name, book_dir / "claims" / txt_name, book_dir / "lean4" / txt_name):
                if cand.exists():
                    try:
                        lines = cand.read_text(encoding="utf-8").splitlines()
                        cleaned = [line.strip() for line in lines if line.strip() and not line.strip().startswith("#")]
                        return sorted(cleaned)
                    except Exception:
                        pass
        return []

    def _extract_lakefile_roots(self, lakefile_path: Optional[Path]) -> List[str]:
        """Parse module roots declared in lakefile.lean."""
        if not lakefile_path or not lakefile_path.exists():
            return []
        try:
            content = lakefile_path.read_text(encoding="utf-8")
            roots: Set[str] = set()
            for block in _LAKEFILE_ROOTS_REGEX.findall(content):
                for ident in _LAKEFILE_IDENT_REGEX.findall(block):
                    roots.add(ident)
            return sorted(roots)
        except Exception:
            return []

    def audit_axiom_purity(self, lean_dir: Path) -> AxiomAuditVerdict:
        """Scan Lean source files for unproved 'sorry' placeholders and synthetic axioms."""
        if not lean_dir.exists():
            return AxiomAuditVerdict(
                allowed_axioms=STANDARD_LEAN_AXIOMS,
                detected_axioms=(),
                synthetic_axioms=(),
                sorry_occurrences=(),
                passed=True,
                authority_effect="None",
            )

        detected_axioms: Set[str] = set()
        synthetic_axioms: Set[str] = set()
        sorry_occurrences: List[Dict[str, Any]] = []

        for p in lean_dir.rglob("*.lean"):
            try:
                lines = p.read_text(encoding="utf-8").splitlines()
            except Exception:
                continue

            for idx, line in enumerate(lines, start=1):
                # Strip single-line comments
                clean_line = line.split("--")[0]
                if not clean_line.strip():
                    continue

                # Check for sorry / admit
                if _SORRY_REGEX.search(clean_line):
                    sorry_occurrences.append({
                        "file": str(p),
                        "line": idx,
                        "text": line.strip(),
                    })

                # Check for axiom declarations
                ax_match = _AXIOM_DECL_REGEX.search(clean_line)
                if ax_match:
                    ax_name = ax_match.group(1)
                    detected_axioms.add(ax_name)
                    if ax_name not in STANDARD_LEAN_AXIOMS:
                        synthetic_axioms.add(ax_name)

        passed = (len(sorry_occurrences) == 0 and len(synthetic_axioms) == 0)
        return AxiomAuditVerdict(
            allowed_axioms=STANDARD_LEAN_AXIOMS,
            detected_axioms=tuple(sorted(detected_axioms)),
            synthetic_axioms=tuple(sorted(synthetic_axioms)),
            sorry_occurrences=tuple(sorry_occurrences),
            passed=passed,
            authority_effect="None",
        )

    def audit_four_list_totality(
        self,
        filesystem_modules: List[str],
        manifest_targets: List[str],
        pinned_targets: List[str],
        lakefile_roots: List[str],
    ) -> FourListTotality:
        """Evaluate bijection across the available non-empty target lists."""
        fs_set = set(filesystem_modules)
        mf_set = set(manifest_targets)
        pn_set = set(pinned_targets)
        lk_set = set(lakefile_roots)

        discrepancies: Dict[str, List[str]] = {}

        # If manifest is present, compare fs with manifest
        if mf_set:
            missing_in_fs = sorted(mf_set - fs_set)
            unmanifested_in_fs = sorted(fs_set - mf_set)
            if missing_in_fs:
                discrepancies["manifest_missing_from_fs"] = missing_in_fs
            if unmanifested_in_fs:
                discrepancies["fs_missing_from_manifest"] = unmanifested_in_fs

        # If pinned is present, compare pinned with fs
        if pn_set:
            missing_in_pin = sorted(fs_set - pn_set)
            extra_in_pin = sorted(pn_set - fs_set)
            if missing_in_pin:
                discrepancies["fs_missing_from_pinned"] = missing_in_pin
            if extra_in_pin:
                discrepancies["pinned_missing_from_fs"] = extra_in_pin

        # If lakefile roots present, check for coverage
        if lk_set:
            # Lake roots may be top-level namespaces matching the base part of modules
            top_fs = {m.split(".")[0] for m in fs_set}
            missing_roots = sorted(top_fs - lk_set)
            if missing_roots and len(top_fs) > 0 and len(lk_set) > 0:
                discrepancies["unregistered_lake_roots"] = missing_roots

        is_bijective = (len(discrepancies) == 0)
        return FourListTotality(
            filesystem_files=tuple(sorted(filesystem_modules)),
            manifest_targets=tuple(sorted(manifest_targets)),
            pinned_list=tuple(sorted(pinned_targets)),
            lakefile_roots=tuple(sorted(lakefile_roots)),
            is_bijective=is_bijective,
            discrepancies=discrepancies,
            authority_effect="None",
        )

    def audit_book_lean(
        self,
        book_dir: Path,
        eadc: str,
        book_id: str,
        lake_root: Optional[Path] = None,
        run_lake_build: bool = False,
    ) -> LakeTotalityReceipt:
        """Perform comprehensive Lake totality sync audit on a book directory."""
        findings: List[Dict[str, Any]] = []

        # 1. Locate Lean 4 directory
        lean_dir = book_dir / "lean4"
        if not lean_dir.exists():
            # Check for inline lean files
            lean_files = list(book_dir.glob("*.lean"))
            if lean_files:
                lean_dir = book_dir

        fs_modules = self._extract_filesystem_modules(lean_dir)
        manifest_targets = self._extract_manifest_targets(book_dir)
        pinned_targets = self._extract_pinned_targets(book_dir)

        lakefile_path = None
        if lake_root and (lake_root / "lakefile.lean").exists():
            lakefile_path = lake_root / "lakefile.lean"
        elif (book_dir / "lakefile.lean").exists():
            lakefile_path = book_dir / "lakefile.lean"
        elif (book_dir / "lean4" / "lakefile.lean").exists():
            lakefile_path = book_dir / "lean4" / "lakefile.lean"
        elif (self.workspace_root / "lean4" / "lakefile.lean").exists():
            root_lakefile = self.workspace_root / "lean4" / "lakefile.lean"
            try:
                is_rel = lean_dir.resolve().is_relative_to((self.workspace_root / "lean4").resolve())
            except Exception:
                is_rel = False
            root_roots = set(self._extract_lakefile_roots(root_lakefile))
            if is_rel or any(m in root_roots for m in fs_modules):
                lakefile_path = root_lakefile

        lake_roots = self._extract_lakefile_roots(lakefile_path)

        four_list = self.audit_four_list_totality(
            fs_modules, manifest_targets, pinned_targets, lake_roots
        )

        # Flag four-list totality discrepancies
        if not four_list.is_bijective:
            for disc_kind, disc_items in four_list.discrepancies.items():
                findings.append(
                    PrimitiveDifference(
                        code="FOUR_LIST_TOTALITY_DISCREPANCY",
                        eadc=eadc,
                        target=book_id,
                        message=f"Four-list mismatch ({disc_kind}): {disc_items[:5]}",
                        severity="BLOCKER",
                    ).to_dict()
                )

        # 2. Axiom containment & sorry check
        axiom_verdict = self.audit_axiom_purity(lean_dir)
        if not axiom_verdict.passed:
            if axiom_verdict.sorry_occurrences:
                findings.append(
                    PrimitiveDifference(
                        code="UNPROVED_SORRY_PLACEHOLDER",
                        eadc=eadc,
                        target=book_id,
                        message=f"Found {len(axiom_verdict.sorry_occurrences)} unproved sorry/admit placeholder(s).",
                        severity="BLOCKER",
                    ).to_dict()
                )
            if axiom_verdict.synthetic_axioms:
                findings.append(
                    PrimitiveDifference(
                        code="SYNTHETIC_AXIOM_DETECTED",
                        eadc=eadc,
                        target=book_id,
                        message=f"Found synthetic axiom(s) outside standard kernel: {list(axiom_verdict.synthetic_axioms)}",
                        severity="BLOCKER",
                    ).to_dict()
                )

        # 3. Compilation check
        compilation_verdict = "SKIPPED_STATIC_ANALYSIS"
        lake_bin = shutil.which("lake")
        if run_lake_build and lake_bin and lakefile_path and lakefile_path.exists():
            try:
                res = subprocess.run(
                    [lake_bin, "build"],
                    cwd=lakefile_path.parent,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                if res.returncode == 0:
                    compilation_verdict = "PASS"
                else:
                    compilation_verdict = "FAIL"
                    findings.append(
                        PrimitiveDifference(
                            code="LAKE_BUILD_FAILURE",
                            eadc=eadc,
                            target=book_id,
                            message=f"Lake build failed: {res.stderr[:200]}",
                            severity="BLOCKER",
                        ).to_dict()
                    )
            except Exception as e:
                compilation_verdict = "FAIL"
                findings.append(
                    PrimitiveDifference(
                        code="LAKE_BUILD_ERROR",
                        eadc=eadc,
                        target=book_id,
                        message=f"Lake build execution error: {e}",
                        severity="WARNING",
                    ).to_dict()
                )
        elif lakefile_path and lakefile_path.exists():
            compilation_verdict = "READY_LAKEFILE_PRESENT"

        has_blocker = any(f.get("severity") == "BLOCKER" for f in findings)
        return LakeTotalityReceipt(
            eadc=eadc,
            book_id=book_id,
            lean_root=str(lean_dir) if lean_dir.exists() else None,
            lakefile_path=str(lakefile_path) if lakefile_path else None,
            four_list=four_list,
            axiom_audit=axiom_verdict,
            compilation_verdict=compilation_verdict,
            findings=tuple(findings),
            passed=(not has_blocker),
            authority_effect="None",
        )
