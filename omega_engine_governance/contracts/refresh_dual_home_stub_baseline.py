"""Regenerate or verify the deterministic dual-home inventory baseline."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Sequence

from omega_engine_governance.contracts.dual_home_stub_ratchet import (
    baseline_from_inventory,
    baseline_path,
    load_baseline,
    measured_inventory,
)


def expected_bytes() -> bytes:
    current = load_baseline()
    refreshed = baseline_from_inventory(current, measured_inventory())
    return (
        json.dumps(refreshed, ensure_ascii=False, indent=2, sort_keys=False) + "\n"
    ).encode("utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Refuse when the committed baseline differs from the live inventory.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    target: Path = baseline_path()
    expected = expected_bytes()
    if args.check:
        if not target.is_file() or target.read_bytes() != expected:
            print(f"STALE {target}")
            return 1
        print(f"PASS {target}")
        return 0

    target.write_bytes(expected)
    print(f"WROTE {target}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
