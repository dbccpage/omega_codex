"""Opaque-box 4-tier E2E verification package for the `code/rust` 8-tier inheritance architecture."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

__version__ = "0.1.0"
__all__ = ["fixtures", "harness", "run_e2e"]
