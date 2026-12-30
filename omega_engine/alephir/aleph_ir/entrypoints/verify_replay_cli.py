"""CLI entrypoint for the hardened Lean replay verifier (`aleph-ir audit --verify-top`).

AuthorityEffect: None. Runs `infrastructure.verify_replay.main`: trial compile,
clean recompile and axiom audit per candidate pair; rows are written to `--out`.
"""
from __future__ import annotations

from ..infrastructure.verify_replay import main

if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
