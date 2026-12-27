"""Aleph IR Python controller package (4-layer Clean Architecture).

AuthorityEffect: None.

Canonical layers (zero re-export shims):
- `aleph_ir.domain` — pure mathematical & DDD core (zero I/O, CLI, or infra)
- `aleph_ir.use_cases` — thin application orchestration (depends only on domain)
- `aleph_ir.infrastructure` — SQLite, subprocess, Lean, and Rust IPC adapters
- `aleph_ir.entrypoints` — CLI entrypoints and composition roots
"""

__all__: list[str] = []
