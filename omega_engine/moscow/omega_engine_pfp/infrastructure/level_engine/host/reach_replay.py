"""Verify historical reach records; new certifications require the Rust path.

The CLI needs an explicit history repository, never the Level Engine vendor.
The replay status and the generation refusal remain for scoped verification.
AuthorityEffect: None.
"""

from __future__ import annotations

if __name__ == "__main__":
    import runpy
    import sys

    sys.argv = [sys.argv[0], "reach_replay", *sys.argv[1:]]
    raise SystemExit(runpy.run_module(
        "omega_engine_pfp.infrastructure.level_engine.host",
        run_name="__main__",
    ))

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    LevelEngineOperationPorts,
    current_context,
)


def replay_level(level: int, commit: str | None, store: bool, tag: str | None = None, *,
                 ports: LevelEngineOperationPorts) -> tuple[str, str]:
    """One record: the level's first (``L``), or its research-tree replay (``T``)."""
    from .bind import record_tag
    reach = ports.reach
    tag = tag or record_tag(level)
    found = reach.checker_for(level)
    if found is None:
        return "AWAITING_CHECKER", "no checker of record for this level"
    checker_id, entry = found
    adapter = reach.load_adapter(reach.adapter_path(level, tag))
    if adapter is None:
        return "AWAITING_ADAPTER", f"checker {checker_id} is registered; no adapter states the fixtures in its schema"
    if adapter.CHECKER_ID != checker_id:
        return "AWAITING_ADAPTER", f"the adapter is written for {adapter.CHECKER_ID}, not the registered {checker_id}"
    if commit is None:
        return "NOT_REPLAYED", "the tree is not clean or HEAD is not on origin"
    return "NOT_REPLAYED", "REACH_V2_GENERATION_UNAVAILABLE: historical reach-receipt/1 is verification-only"


def regenerate_ledger() -> int:
    raise ValueError("REACH_V2_GENERATION_UNAVAILABLE: historical reach-receipt/1 is verification-only")


def main(argv: list[str] | None = None, ports: LevelEngineOperationPorts | None = None) -> int:
    if ports is None:
        raise ValueError("LEVEL_ENGINE_PORTS_REQUIRED")
    arguments = list(argv or [])
    return ports.reach_main(["replay", "--workspace", str(current_context().require_repository()), *arguments])
