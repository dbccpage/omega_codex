"""C3-S3 first admit batch: apply/query review_status_index (metadata-first).

Does not mass-rewrite math YAML. AuthorityEffect: None.
"""

from __future__ import annotations
from pydantic import ConfigDict



import argparse
import json
from copy import deepcopy
from dataclasses import field
from pydantic.dataclasses import dataclass
from pathlib import Path
from typing import Any

def _find_repo_root() -> Path:
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        if (cur / "omega_engine" / "research" / "product_planning_office" / "sprints" / "sprint-oe-contract-003-s3" / "evidence" / "c3s3_admit_batch_v1.json").exists():
            return cur
        if cur.parent == cur:
            break
        cur = cur.parent
    return Path(__file__).resolve().parents[5]

def _find_anomalon_root() -> Path:
    cur = Path(__file__).resolve().parent
    while cur.parent != cur:
        if cur.name == "anomalon":
            return cur
        if (cur / "omega_engine" / "crates").exists() and cur.name != "omega_engine":
            return cur
        cur = cur.parent
    return Path(__file__).resolve().parents[6]

_REPO = _find_anomalon_root()

def _resolve_file(filename: str, default_path: Path) -> Path:
    if default_path.exists():
        return default_path
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        matches = list(cur.glob(f"**/{filename}"))
        if matches:
            return matches[0]
        if cur.parent == cur:
            break
        cur = cur.parent
    return default_path

def _resolve_dir(dirname: str, default_path: Path) -> Path:
    if default_path.exists():
        return default_path
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        matches = [d for d in cur.glob(f"**/{dirname}") if d.is_dir()]
        if matches:
            return matches[0]
        if cur.parent == cur:
            break
        cur = cur.parent
    fallback = _find_anomalon_root() / "omega_engine" / "crates" / "omega_engine_governance.contracts" / "src" / dirname
    if fallback.exists():
        return fallback
    return default_path

_CORPUS = _resolve_dir(
    "contract_canonical_definitions",
    _REPO
    / "omega_engine"
    / "crates"
    / "omega_engine_governance.contracts"
    / "src"
    / "contract_canonical_definitions",
)
_DEFAULT_BATCH = _resolve_file(
    "c3s3_admit_batch_v1.json",
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s3"
    / "evidence"
    / "c3s3_admit_batch_v1.json",
)
_DEFAULT_INDEX = _resolve_file(
    "review_status_index.json",
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s0"
    / "evidence"
    / "review_status_index.json",
)
_SPRINT_INDEX = _resolve_file(
    "review_status_index.json",
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s3"
    / "evidence"
    / "review_status_index.json",
)

VALID_DISPOSITIONS = frozenset({"suspect", "admitted", "deprecated"})


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class AdmitReport:
    authority_effect: str = "None"
    batch_id: str = ""
    batch_size: int = 0
    admitted_paths: list[str] = field(default_factory=list)
    index_path: str = ""
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Admitted does not mean theorem proved",
            "Does not mint GlobalGreen",
            "Non-batch math remains default suspect",
            "AuthorityEffect None",
        ]
    )

    def to_text(self) -> str:
        lines = [
            "C3S3 admit index report",
            f"authority_effect: {self.authority_effect}",
            f"batch_id: {self.batch_id}",
            f"batch_size: {self.batch_size}",
            f"admitted_count: {len(self.admitted_paths)}",
            f"index_path: {self.index_path}",
            "",
            "ADMITTED:",
        ]
        for p in self.admitted_paths:
            lines.append(f"  - {p}")
        lines.append("")
        lines.append("nonclaims:")
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)


def load_batch(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def load_index(path: Path) -> dict[str, Any]:
    if not path.is_file():
        return {
            "schema": "review_status_index.v1",
            "authority_effect": "None",
            "default_disposition": "suspect",
            "entries": {},
        }
    return json.loads(path.read_text(encoding="utf-8"))


def disposition_of(index: dict[str, Any], relpath: str) -> str:
    entries = index.get("entries") or {}
    if relpath in entries:
        d = str(entries[relpath])
        if d in VALID_DISPOSITIONS:
            return d
    return str(index.get("default_disposition") or "suspect")


def validate_batch(batch: dict[str, Any], corpus: Path) -> list[str]:
    entries = batch.get("entries") or []
    n = len(entries)
    if n < 5 or n > 15:
        raise ValueError(f"batch size {n} outside [5,15]")
    paths: list[str] = []
    for e in entries:
        rel = str(e["path"]).replace("\\", "/")
        if rel in paths:
            raise ValueError(f"duplicate path: {rel}")
        paths.append(rel)
        full = corpus / rel
        if not full.is_file():
            raise ValueError(f"missing corpus file: {rel}")
    return paths


def apply_admit(
    batch_path: Path | None = None,
    base_index_path: Path | None = None,
    out_index_path: Path | None = None,
    corpus: Path | None = None,
) -> AdmitReport:
    batch_path = batch_path or _DEFAULT_BATCH
    base_index_path = base_index_path or _DEFAULT_INDEX
    out_index_path = out_index_path or _SPRINT_INDEX
    corpus = corpus or _CORPUS

    batch = load_batch(batch_path)
    paths = validate_batch(batch, corpus)
    index = load_index(base_index_path)
    index = deepcopy(index)
    index["authority_effect"] = "None"
    index.setdefault("default_disposition", "suspect")
    index.setdefault("schema", "review_status_index.v1")
    entries = dict(index.get("entries") or {})
    for rel in paths:
        entries[rel] = "admitted"
    index["entries"] = entries
    index["note"] = (
        "C3-S3 batch applied: listed paths admitted; all others default suspect."
    )
    out_index_path.parent.mkdir(parents=True, exist_ok=True)
    out_index_path.write_text(
        json.dumps(index, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return AdmitReport(
        batch_id=str(batch.get("batch_id") or ""),
        batch_size=len(paths),
        admitted_paths=paths,
        index_path=str(out_index_path),
    )


def kill_fake_code_claim(
    code_claim: str,
    repo: Path | None = None,
) -> None:
    """Raise if code_claim is non-none and path missing (theater)."""
    repo = repo or _REPO
    claim = (code_claim or "none").strip()
    if claim.lower() in {"none", "", "n/a", "na"}:
        return
    path = repo / claim
    if not path.is_file():
        raise FileNotFoundError(f"kill-fake: code_claim path missing: {claim}")


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="C3-S3 apply admit batch to index")
    p.add_argument("--batch", type=Path, default=_DEFAULT_BATCH)
    p.add_argument("--base-index", type=Path, default=_DEFAULT_INDEX)
    p.add_argument("--out-index", type=Path, default=_SPRINT_INDEX)
    p.add_argument("--corpus", type=Path, default=_CORPUS)
    p.add_argument("--report", type=Path, default=None)
    args = p.parse_args(argv)
    try:
        report = apply_admit(
            batch_path=args.batch,
            base_index_path=args.base_index,
            out_index_path=args.out_index,
            corpus=args.corpus,
        )
    except (OSError, ValueError, FileNotFoundError) as e:
        print(f"c3s3 admit index: FAILURE: {e}")
        return 1
    text = report.to_text()
    print(text)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())




