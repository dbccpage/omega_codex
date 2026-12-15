"""Check the Lean source relocation table and replay the recovered-source SHA-256 lists."""
from __future__ import annotations

from pathlib import Path
import sys

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_verify_derivation_sources, unwrap_or_value_error
from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers.container import AtlasContainer


def verify() -> tuple[int, int]:
    root = Path(__file__).resolve().parents[4]
    report = unwrap_or_value_error(AtlasContainer(repo_root=root).verify_derivation_sources().execute(root))
    return report.relocated_lean_files, report.recovered_sha256_entries


if __name__ == "__main__":
    raise SystemExit(run_verify_derivation_sources(sys.argv[1:]))
