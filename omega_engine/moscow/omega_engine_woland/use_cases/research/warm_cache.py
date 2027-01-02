"""Local warm-cache probe for lake/cargo (SCALE-005 S1).

- Prefer local warm cache over cloud-under-kill
- Never reintroduce shared target-dir across worktrees
- Measurements are diagnostic; green cache ≠ AuthorityEffect / GlobalGreen

AuthorityEffect: None.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.warm_cache_receipt.v1"
SPRINT = "sprint_ort_oears_scale_005_s1"

RESIDUAL_COLD_LAKE = "OEARS-SCALE-005-LAKE-COLD"
RESIDUAL_COLD_CARGO = "OEARS-SCALE-005-CARGO-TARGET-COLD"
RESIDUAL_SHARED_TARGET_FORBIDDEN = "OEARS-SCALE-005-SHARED-TARGET-DIR-FORBIDDEN"


class WarmCacheError(ValueError):
    """Illegal warm-cache probe or policy breach."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def guess_repo_root(start: Optional[Path] = None) -> Path:
    cur = (start or Path.cwd()).resolve()
    if cur.is_file():
        cur = cur.parent
    for p in [cur, *cur.parents]:
        if (p / "omega_engine").is_dir() and (p / "omega_engine_py").is_dir():
            return p
    return cur


@dataclass(frozen=True)
class WarmCacheReceipt:
    """Diagnostic warm-cache probe receipt (not a build certificate)."""

    lean4_path: str
    lean4_exists: bool
    lake_dir_exists: bool
    oleans_count: int
    cargo_config_jobs_one: bool
    cargo_target_exists: bool
    shared_target_dir_forbidden: bool
    probe_elapsed_ms: int
    residual_open_ids: tuple[str, ...]
    notes: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)
    measured_rebuild: bool = False
    rebuild_kind: str = "probe_only"

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise WarmCacheError("authority_effect must be None")
        if self.claims_global_green:
            raise WarmCacheError("warm cache must not claim GlobalGreen")
        if not self.shared_target_dir_forbidden:
            raise WarmCacheError(
                "shared_target_dir_forbidden must be True "
                "(shared target-dir remains policy-forbidden)"
            )

    @property
    def warm_enough_for_interactive(self) -> bool:
        """Heuristic: lean4 present and (lake warm or cargo target present)."""
        return self.lean4_exists and (self.lake_dir_exists or self.cargo_target_exists)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "lean4_path": self.lean4_path,
            "lean4_exists": self.lean4_exists,
            "lake_dir_exists": self.lake_dir_exists,
            "oleans_count": self.oleans_count,
            "cargo_config_jobs_one": self.cargo_config_jobs_one,
            "cargo_target_exists": self.cargo_target_exists,
            "shared_target_dir_forbidden": self.shared_target_dir_forbidden,
            "probe_elapsed_ms": self.probe_elapsed_ms,
            "warm_enough_for_interactive": self.warm_enough_for_interactive,
            "measured_rebuild": self.measured_rebuild,
            "rebuild_kind": self.rebuild_kind,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "created_at_utc": self.created_at_utc,
            "law": (
                "Warm cache is local-first diagnostic; jobs=1 local law; "
                "no shared target-dir; build green ≠ AuthorityEffect"
            ),
        }


def _count_oleans(lake_dir: Path, limit: int = 5000) -> int:
    if not lake_dir.is_dir():
        return 0
    n = 0
    for p in lake_dir.rglob("*.olean"):
        n += 1
        if n >= limit:
            break
    return n


def _cargo_jobs_is_one(cargo_config: Path) -> bool:
    if not cargo_config.is_file():
        return False
    text = cargo_config.read_text(encoding="utf-8", errors="replace")
    # Accept jobs = 1 or jobs=1
    for line in text.splitlines():
        s = line.split("#", 1)[0].strip()
        if s.replace(" ", "") in {"jobs=1", "jobs=01"}:
            return True
    return False


def probe_warm_cache(
    *,
    repo_root: Optional[Path | str] = None,
    measure_rebuild_probe: bool = True,
) -> WarmCacheReceipt:
    """Probe local lake/cargo cache readiness without deploying cloud workers."""
    t0 = time.perf_counter()
    root = Path(repo_root) if repo_root is not None else guess_repo_root()
    root = root.resolve()

    lean4 = root / "omega_engine" / "lean4"
    lake_dir = lean4 / ".lake"
    cargo_cfg = root / ".cargo" / "config.toml"
    if not cargo_cfg.is_file():
        cargo_cfg = root / "omega_engine" / ".cargo" / "config.toml"
    cargo_target = root / "omega_engine" / "target"
    if not cargo_target.is_dir():
        cargo_target = root / "target"

    lean4_exists = lean4.is_dir()
    lake_exists = lake_dir.is_dir()
    oleans = _count_oleans(lake_dir) if lake_exists else 0
    jobs_one = _cargo_jobs_is_one(cargo_cfg)
    target_exists = cargo_target.is_dir()

    residuals: List[str] = [RESIDUAL_SHARED_TARGET_FORBIDDEN]
    if not lake_exists:
        residuals.append(RESIDUAL_COLD_LAKE)
    if not target_exists:
        residuals.append(RESIDUAL_COLD_CARGO)

    notes: List[str] = [
        "Prefer local warm cache before cloud-under-kill",
        "Do not share target/ across worktrees",
        "Always cd omega_engine/lean4 before lake",
    ]
    if not jobs_one:
        notes.append("WARNING: cargo jobs=1 not detected in config — verify local law")

    elapsed_ms = int((time.perf_counter() - t0) * 1000)

    # Path re-stat timing only. Never set measured_rebuild=True for probe-only
    # (OMC scale_v1_0001: greppable overclaim vs full lake/cargo/Mathlib rebuild).
    rebuild_kind = "probe_only"
    if measure_rebuild_probe:
        t1 = time.perf_counter()
        _ = lean4.is_dir()
        _ = lake_dir.is_dir()
        _ = cargo_target.is_dir()
        re_ms = int((time.perf_counter() - t1) * 1000)
        rebuild_kind = "path_restat_probe"
        notes.append(
            f"measured_probe_ms={re_ms} "
            "(path re-stat only; measured_rebuild=False; not full lake/cargo rebuild)"
        )
        elapsed_ms = int((time.perf_counter() - t0) * 1000)

    return WarmCacheReceipt(
        lean4_path=str(lean4),
        lean4_exists=lean4_exists,
        lake_dir_exists=lake_exists,
        oleans_count=oleans,
        cargo_config_jobs_one=jobs_one,
        cargo_target_exists=target_exists,
        shared_target_dir_forbidden=True,
        probe_elapsed_ms=elapsed_ms,
        residual_open_ids=tuple(residuals),
        notes=tuple(notes),
        measured_rebuild=False,
        rebuild_kind=rebuild_kind,
    )
