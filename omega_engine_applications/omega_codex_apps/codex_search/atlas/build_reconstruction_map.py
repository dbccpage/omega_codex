"""Refresh the embedded snapshot in atlas/reconstruction_map.html from the working tree."""
from __future__ import annotations

from pathlib import Path
import sys

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_build_reconstruction_map


def main() -> None:
    raise SystemExit(run_build_reconstruction_map(sys.argv[1:]))


if __name__ == "__main__":
    main()
