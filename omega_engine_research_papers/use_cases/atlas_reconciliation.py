"""Atlas Reconciliation Use Case and PrimitiveDifference Adjudication.

AuthorityEffect: None.

Diagnostic reconciliation loop aligning code <-> product claims <-> papers <-> proofs
<-> contracts <-> doctrine across omega_engine_atlas/.
Implements EADC protocol, 6-section chapter structure checks, and PrimitiveDifference ledger.
"""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import yaml

from ..domain.models.paper_spec import EADCAddress

_SECTION_PATTERNS = [
    (1, re.compile(r"^##\s+(?:1\.\s+)?Entry(?:\s+Structure)?", re.IGNORECASE | re.MULTILINE)),
    (2, re.compile(r"^##\s+(?:2\.\s+)?Admitted(?:\s+Constructions)?", re.IGNORECASE | re.MULTILINE)),
    (3, re.compile(r"^##\s+(?:3\.\s+)?Surviving(?:\s+Invariants)?", re.IGNORECASE | re.MULTILINE)),
    (4, re.compile(r"^##\s+(?:4\.\s+)?Exit(?:\s+Structure)?", re.IGNORECASE | re.MULTILINE)),
    (5, re.compile(r"^##\s+(?:5\.\s+)?(?:Explicit\s+)?Nonclaims?", re.IGNORECASE | re.MULTILINE)),
    (6, re.compile(r"^##\s+(?:6\.\s+)?(?:Primary\s+Distillation\s+)?Sources?", re.IGNORECASE | re.MULTILINE)),
]


@dataclass(frozen=True)
class PrimitiveDifference:
    """A finite typed difference row evaluating an obstruction or drift in an atlas asset."""

    code: str
    eadc: str
    target: str
    message: str
    severity: str = "BLOCKER"  # BLOCKER | WARNING | ADVISORY
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AtlasAssetReport:
    """Reconciliation diagnosis for a single atlas asset / book chapter."""

    eadc: str
    book_id: str
    title: str
    lifecycle_state: str
    chapter_path: Optional[str]
    monograph_path: Optional[str]
    sections_found: Tuple[int, ...]
    missing_sections: Tuple[int, ...]
    has_claim_ledger: bool
    has_lean4: bool
    has_companion_notebooks: bool
    findings: Tuple[PrimitiveDifference, ...]
    passed: bool
    lake_totality: Optional[Dict[str, Any]] = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AtlasStatusReport:
    """System-level diagnostic reconciliation status across the entire atlas."""

    total_floors: int
    total_shelves: int
    total_books: int
    lifecycle_counts: Dict[str, int]
    chapters_on_disk: int
    monographs_on_disk: int
    structure_compliant_count: int
    total_findings: int
    blocker_findings: int
    warning_findings: int
    advisory_findings: int
    catalog_path: str
    lake_audited_count: int = 0
    lake_passed_count: int = 0
    lake_defect_count: int = 0
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class AtlasReconciliationUseCase:
    """Performs diagnostic-only reconciliation loops across atlas assets."""

    def __init__(self, atlas_root: Optional[Path] = None) -> None:
        if atlas_root is not None:
            self.atlas_root = Path(atlas_root).resolve()
        else:
            self.atlas_root = self._discover_atlas_root()
        self.catalog_path = self.atlas_root / "atlas_catalog.yaml"

    @staticmethod
    def _discover_atlas_root() -> Path:
        """Find the canonical atlas directory relative to workspace."""
        current = Path.cwd().resolve()
        candidates = [
            current / "omega_engine_atlas",
            current.parent / "omega_engine_atlas",
        ]
        for c in candidates:
            if c.exists() and (c / "atlas_catalog.yaml").exists():
                return c
        # Fallback to repo search from this module
        mod_root = Path(__file__).resolve().parent.parent.parent
        fallback = mod_root / "omega_engine_atlas"
        if fallback.exists() and (fallback / "atlas_catalog.yaml").exists():
            return fallback
        return candidates[0]

    def _load_catalog(self) -> Dict[str, Any]:
        if not self.catalog_path.exists():
            raise FileNotFoundError(f"Atlas catalog not found at {self.catalog_path}")
        content = self.catalog_path.read_text(encoding="utf-8")
        loaded = yaml.safe_load(content)
        if not isinstance(loaded, dict):
            raise ValueError(f"Catalog at {self.catalog_path} is not a valid YAML dictionary")
        return loaded

    def _iter_books(self, catalog: Dict[str, Any]) -> List[Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]]:
        """Iterate all (floor, shelf, book) records in catalog order."""
        books = []
        for floor in catalog.get("floors", []):
            if not isinstance(floor, dict):
                continue
            for shelf in floor.get("shelves", []):
                if not isinstance(shelf, dict):
                    continue
                for book in shelf.get("books", []):
                    if isinstance(book, dict):
                        books.append((floor, shelf, book))
        return books

    def _locate_book_path(
        self, floor_name: str, shelf_name: str, book: Dict[str, Any]
    ) -> Tuple[Optional[Path], Optional[Path]]:
        """Locate directory and monograph file for a book."""
        book_name = book.get("name", "")
        book_id = book.get("id", "")

        # Try relative paths
        candidate_dirs = []
        if "path" in book:
            raw_p = Path(book["path"])
            explicit_p = raw_p if raw_p.is_absolute() else (self.atlas_root / raw_p)
            if explicit_p.exists() and explicit_p.is_dir():
                candidate_dirs.append(explicit_p)
        if floor_name and shelf_name and book_name:
            candidate_dirs.append(self.atlas_root / floor_name / shelf_name / book_name)
        if floor_name and book_name:
            candidate_dirs.append(self.atlas_root / floor_name / book_name)
        if floor_name and book_id:
            candidate_dirs.append(self.atlas_root / floor_name / book_id)
        if book_name:
            candidate_dirs.append(self.atlas_root / book_name)

        # Also search for subdirectories with matching name
        if book_name:
            for sub in self.atlas_root.glob(f"*/{book_name}"):
                if sub.is_dir():
                    candidate_dirs.append(sub)
            for sub in self.atlas_root.glob(f"*/*/{book_name}"):
                if sub.is_dir():
                    candidate_dirs.append(sub)
            for sub in self.atlas_root.rglob(book_name):
                if sub.is_dir():
                    candidate_dirs.append(sub)

        chapter_dir = None
        for d in candidate_dirs:
            if d.exists() and d.is_dir():
                chapter_dir = d
                break

        monograph_file = None
        if chapter_dir:
            # Look for monograph markdown
            mono_candidates = [
                chapter_dir / f"{chapter_dir.name}_monograph.md",
                chapter_dir / "monograph.md",
                chapter_dir / f"{book_name}.md",
                chapter_dir / "README.md",
            ]
            for m in mono_candidates:
                if m.exists() and m.is_file():
                    monograph_file = m
                    break
            if not monograph_file:
                for md in chapter_dir.glob("*_monograph.md*"):
                    monograph_file = md
                    break
            # If book/ subfolder exists, find primary chapter markdown
            if not monograph_file and (chapter_dir / "book").is_dir():
                for md in sorted((chapter_dir / "book").glob("ch*.md")):
                    monograph_file = md
                    break
                if not monograph_file and (chapter_dir / "book" / "README.md").exists():
                    monograph_file = chapter_dir / "book" / "README.md"
        else:
            book_file = self.atlas_root / "book" / f"{book_name}.md"
            if book_file.exists():
                monograph_file = book_file

        return chapter_dir, monograph_file

    def _evaluate_monograph_sections(self, content: str) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        """Evaluate 6-section structure conformity."""
        found = []
        missing = []
        for sec_num, pat in _SECTION_PATTERNS:
            if pat.search(content):
                found.append(sec_num)
            else:
                missing.append(sec_num)
        return tuple(found), tuple(missing)

    def reconcile_asset_record(
        self,
        floor: Dict[str, Any],
        shelf: Dict[str, Any],
        book: Dict[str, Any],
        check_lake: bool = False,
    ) -> AtlasAssetReport:
        """Run full diagnostic reconciliation against a catalogued book record."""
        eadc_str = book.get("eadc", "UNKNOWN")
        book_id = book.get("id", "")
        title = book.get("title", "")
        lifecycle = book.get("lifecycle_state", "planned")
        floor_name = floor.get("name", "")

        findings: List[PrimitiveDifference] = []

        # 1. EADC decoupled identifier check
        try:
            EADCAddress.parse(eadc_str)
        except Exception as e:
            findings.append(
                PrimitiveDifference(
                    code="EADC_SYNTAX_ERROR",
                    eadc=eadc_str,
                    target=book_id,
                    message=f"Invalid EADC format: {e}",
                    severity="BLOCKER",
                )
            )

        chapter_dir, monograph_file = self._locate_book_path(floor_name, shelf.get("name", ""), book)

        sections_found: Tuple[int, ...] = ()
        missing_sections: Tuple[int, ...] = (1, 2, 3, 4, 5, 6)
        has_claim_ledger = False
        has_lean4 = False
        has_companion_notebooks = False
        lake_totality_data: Optional[Dict[str, Any]] = None

        if chapter_dir is None and monograph_file is None:
            if lifecycle in ("consolidated", "certified", "active"):
                findings.append(
                    PrimitiveDifference(
                        code="MISSING_CHAPTER_DIRECTORY",
                        eadc=eadc_str,
                        target=book.get("name", book_id),
                        message=f"Asset declared as '{lifecycle}' but directory not found on disk.",
                        severity="BLOCKER",
                    )
                )
        else:
            if chapter_dir:
                # Claim ledger presence
                if (chapter_dir / "claim_ledger.yaml").exists() or any(chapter_dir.glob("*claim_ledger*")):
                    has_claim_ledger = True

                # Lean 4 formalization presence
                if (chapter_dir / "lean4").exists() or (chapter_dir / "lakefile.lean").exists():
                    has_lean4 = True

                # Companion notebooks naming check
                nb_dir = chapter_dir / "jupyter_notebooks"
                if nb_dir.exists():
                    has_companion_notebooks = True
                    for nb in nb_dir.glob("*.ipynb"):
                        if nb.name.startswith("reviewer_") or nb.name.startswith("qm_"):
                            findings.append(
                                PrimitiveDifference(
                                    code="FORBIDDEN_NOTEBOOK_PREFIX",
                                    eadc=eadc_str,
                                    target=nb.name,
                                    message=f"Notebook '{nb.name}' uses forbidden prefix ('reviewer_' or 'qm_').",
                                    severity="WARNING",
                                )
                            )

                # Root gap register integrity check
                local_gap = chapter_dir / "gaps.yaml"
                if local_gap.exists() and not (chapter_dir / "claims" / "proposed_gaps.yaml").exists():
                    findings.append(
                        PrimitiveDifference(
                            code="SOVEREIGN_BOOK_GAP_VIOLATION",
                            eadc=eadc_str,
                            target="gaps.yaml",
                            message="Book declares sovereign gaps.yaml; protocol requires gaps belong only to root gap_register.yaml or claims/proposed_gaps.yaml.",
                            severity="WARNING",
                        )
                    )

                # Source disposition hash integrity check
                src_disp = chapter_dir / "claims" / "source_disposition.yaml"
                if src_disp.exists():
                    try:
                        disp_data = yaml.safe_load(src_disp.read_text(encoding="utf-8"))
                        if isinstance(disp_data, list):
                            for idx, item in enumerate(disp_data):
                                if isinstance(item, dict):
                                    if not item.get("sha256") and not item.get("hash"):
                                        findings.append(
                                            PrimitiveDifference(
                                                code="UNHASHED_SOURCE_DISPOSITION",
                                                eadc=eadc_str,
                                                target=item.get("path", f"source[{idx}]"),
                                                message=f"Source entry '{item.get('path', idx)}' lacks verified SHA-256 hash witness.",
                                                severity="WARNING",
                                            )
                                        )
                                        break
                    except Exception:
                        pass

                # Lake Totality Sync Guard (coda-atlas-lake-totality-sync-guard)
                if has_lean4 and (check_lake or lifecycle in ("consolidated", "certified")):
                    try:
                        from .lake_totality_guard import LakeTotalitySyncGuardUseCase

                        lake_guard = LakeTotalitySyncGuardUseCase(workspace_root=self.atlas_root.parent)
                        lake_receipt = lake_guard.audit_book_lean(
                            book_dir=chapter_dir,
                            eadc=eadc_str,
                            book_id=book_id,
                        )
                        lake_totality_data = lake_receipt.to_dict()
                        for f_dict in lake_receipt.findings:
                            findings.append(
                                PrimitiveDifference(
                                    code=f_dict.get("code", "LAKE_TOTALITY_DEFECT"),
                                    eadc=eadc_str,
                                    target=f_dict.get("target", book_id),
                                    message=f_dict.get("message", ""),
                                    severity=f_dict.get("severity", "BLOCKER"),
                                )
                            )
                    except Exception as e:
                        findings.append(
                            PrimitiveDifference(
                                code="LAKE_AUDIT_EXECUTION_ERROR",
                                eadc=eadc_str,
                                target=book_id,
                                message=f"Failed to execute Lake Totality Sync Guard: {e}",
                                severity="WARNING",
                            )
                        )

            if monograph_file:
                content = monograph_file.read_text(encoding="utf-8")
                sections_found, missing_sections = self._evaluate_monograph_sections(content)
                if missing_sections and lifecycle in ("consolidated", "certified"):
                    findings.append(
                        PrimitiveDifference(
                            code="SECTION_STRUCTURE_DEFECT",
                            eadc=eadc_str,
                            target=monograph_file.name,
                            message=f"Missing mandatory sections {missing_sections} in monograph.",
                            severity="BLOCKER",
                        )
                    )
            elif lifecycle in ("consolidated", "certified"):
                findings.append(
                    PrimitiveDifference(
                        code="MISSING_MONOGRAPH_FILE",
                        eadc=eadc_str,
                        target=book.get("name", book_id),
                        message="Monograph markdown file not found.",
                        severity="BLOCKER",
                    )
                )

        has_blocker = any(f.severity == "BLOCKER" for f in findings)
        return AtlasAssetReport(
            eadc=eadc_str,
            book_id=book_id,
            title=title,
            lifecycle_state=lifecycle,
            chapter_path=str(chapter_dir) if chapter_dir else None,
            monograph_path=str(monograph_file) if monograph_file else None,
            sections_found=sections_found,
            missing_sections=missing_sections,
            has_claim_ledger=has_claim_ledger,
            has_lean4=has_lean4,
            has_companion_notebooks=has_companion_notebooks,
            findings=tuple(findings),
            passed=(not has_blocker),
            lake_totality=lake_totality_data,
        )

    def status(self, check_lake: bool = False) -> AtlasStatusReport:
        """Compute full catalog diagnostic status."""
        catalog = self._load_catalog()
        books = self._iter_books(catalog)

        lifecycle_counts: Dict[str, int] = {}
        chapters_on_disk = 0
        monographs_on_disk = 0
        compliant_count = 0
        total_findings = 0
        blocker_count = 0
        warning_count = 0
        advisory_count = 0
        lake_audited = 0
        lake_passed = 0
        lake_defects = 0

        total_floors = len(catalog.get("floors", []))
        total_shelves = sum(len(f.get("shelves", [])) for f in catalog.get("floors", []) if isinstance(f, dict))

        for floor, shelf, book in books:
            state = book.get("lifecycle_state", "unspecified")
            lifecycle_counts[state] = lifecycle_counts.get(state, 0) + 1

            rep = self.reconcile_asset_record(floor, shelf, book, check_lake=check_lake)
            if rep.chapter_path:
                chapters_on_disk += 1
            if rep.monograph_path:
                monographs_on_disk += 1
            if rep.passed and not rep.missing_sections:
                compliant_count += 1

            if rep.lake_totality:
                lake_audited += 1
                if rep.lake_totality.get("passed", False):
                    lake_passed += 1
                else:
                    lake_defects += 1

            for f in rep.findings:
                total_findings += 1
                if f.severity == "BLOCKER":
                    blocker_count += 1
                elif f.severity == "WARNING":
                    warning_count += 1
                else:
                    advisory_count += 1

        return AtlasStatusReport(
            total_floors=total_floors,
            total_shelves=total_shelves,
            total_books=len(books),
            lifecycle_counts=lifecycle_counts,
            chapters_on_disk=chapters_on_disk,
            monographs_on_disk=monographs_on_disk,
            structure_compliant_count=compliant_count,
            total_findings=total_findings,
            blocker_findings=blocker_count,
            warning_findings=warning_count,
            advisory_findings=advisory_count,
            catalog_path=str(self.catalog_path),
            lake_audited_count=lake_audited,
            lake_passed_count=lake_passed,
            lake_defect_count=lake_defects,
        )

    def reconcile_asset(self, identifier: str, check_lake: bool = False) -> AtlasAssetReport:
        """Find and reconcile a specific asset by EADC, ID, slug, or path."""
        catalog = self._load_catalog()
        books = self._iter_books(catalog)
        clean_id = identifier.strip().lower()

        # Exact or partial match
        matched = None
        for floor, shelf, book in books:
            eadc = book.get("eadc", "").lower()
            bid = book.get("id", "").lower()
            name = book.get("name", "").lower()
            if clean_id in (eadc, bid, name) or clean_id.endswith(name) or name.endswith(clean_id):
                matched = (floor, shelf, book)
                break

        if matched is None:
            # If path was directly supplied
            p = Path(identifier).resolve()
            if p.exists():
                target_name = p.name.lower()
                for floor, shelf, book in books:
                    name = book.get("name", "").lower()
                    if name in target_name or target_name in name:
                        matched = (floor, shelf, book)
                        break

        if matched is None:
            # Check filesystem directories across atlas_root (e.g. F005_coda/coda_gtla, coda_gtla, cs_q)
            target_path = None
            if (self.atlas_root / identifier).exists():
                target_path = self.atlas_root / identifier
            else:
                for cand in self.atlas_root.glob(f"*/{clean_id}"):
                    if cand.is_dir():
                        target_path = cand
                        break
                if not target_path:
                    for cand in self.atlas_root.glob(f"*/*/{clean_id}"):
                        if cand.is_dir():
                            target_path = cand
                            break
                if not target_path:
                    for cand in self.atlas_root.rglob(clean_id):
                        if cand.is_dir():
                            target_path = cand
                            break

            if target_path and target_path.is_dir():
                floor_name = target_path.parent.name
                parent_prefix = target_path.parent.name.split("_")[0].replace("F", "").lstrip("0") or "005"
                inferred_eadc = f"EA:{parent_prefix.zfill(3)}.{target_path.name[:4]}.001"
                try:
                    EADCAddress.parse(inferred_eadc)
                except Exception:
                    inferred_eadc = "EA:005.coda.001"

                floor = {"name": floor_name}
                shelf = {"name": ""}
                book = {
                    "name": target_path.name,
                    "id": target_path.name,
                    "title": target_path.name.replace("_", " ").title(),
                    "eadc": inferred_eadc,
                    "lifecycle_state": "active",
                    "path": str(target_path),
                }
                matched = (floor, shelf, book)

        if matched is None:
            raise KeyError(f"Asset '{identifier}' not found in atlas catalog {self.catalog_path}")

        return self.reconcile_asset_record(matched[0], matched[1], matched[2], check_lake=check_lake)

    def stale(self, check_lake: bool = False) -> List[AtlasAssetReport]:
        """Return all assets with un-reconciled differences or structural defects."""
        catalog = self._load_catalog()
        books = self._iter_books(catalog)
        stale_list = []
        for floor, shelf, book in books:
            rep = self.reconcile_asset_record(floor, shelf, book, check_lake=check_lake)
            if not rep.passed or rep.findings or rep.missing_sections:
                stale_list.append(rep)
        return stale_list

    def next(self, check_lake: bool = False) -> Optional[AtlasAssetReport]:
        """Find the next chapter requiring active reconciliation work."""
        catalog = self._load_catalog()
        books = self._iter_books(catalog)
        for floor, shelf, book in books:
            state = book.get("lifecycle_state", "")
            rep = self.reconcile_asset_record(floor, shelf, book, check_lake=check_lake)
            # Prioritize scaffold or active or assets with blockers
            if state in ("scaffold", "active") or not rep.passed:
                return rep
        return None
