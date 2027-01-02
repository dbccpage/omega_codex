"""Run the Omega Engine — Subobject Classifier (Ω).

All logic lives in the courage clean architecture:
    courage/cli.py                   — command dispatch
    courage/application/             — use-case modules:
        crystallize.py, stamp.py, normalize.py, ingest.py, govern.py, solve.py
    courage/bridges/                 — typed FFI wrappers

Usage:
    python -m courage <command> [flags]              (preferred)
    python courage/scripts/omega_cli.py <command> [flags]

Commands:
    crystallize [--execute]      Autopoietic cycle (dry-run by default)
    stamp [--execute]            Stamp sovereign headers
    normalize [--dry-run]        Normalize prep_area → headed markdown
    ingest [--dry-run]           Parse raw knowledge → JSONL
    govern [--json]              Audit hardened lambdas
    classify [--json]            Classify codebase
    manifold [--work-to-zero]    View manifold
    perceive "prompt"            Perceive prompt geometry
    solve --file path.md         Full pipeline: perceive → retinue → trace
    self-observe [--repair]      Self-observation + optional repair
    metrics [--json]             Epidemiological metrics dashboard
    registry [--propose]         View rules registry
    bezdomny                     Bezdomny antibody cycle
"""

import sys
from pathlib import Path

# Ensure project root (anomalon/) and kernel root (anomalon_kernel/) are importable
# Layout: anomalon/anomalon_kernel/courage/scripts/omega_cli.py
_here = Path(__file__).resolve().parent
sys.path.insert(0, str(_here.parent.parent.parent))  # anomalon/
sys.path.insert(0, str(_here.parent.parent))          # anomalon_kernel/


def main() -> None:
    from courage.cli import main as cli_main
    cli_main()


if __name__ == "__main__":
    main()
