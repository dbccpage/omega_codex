#!/usr/bin/env python3
"""Check independent PFP invariants.

These are finite checks, not mathematical certification.
AuthorityEffect: None.
"""
import runpy
from pathlib import Path


def main() -> int:
    pfp = runpy.run_path(str(Path(__file__).with_name("check_pfp.py")))
    pfp_failed = pfp["main"]()
    return int(bool(pfp_failed))


if __name__ == "__main__":
    raise SystemExit(main())
