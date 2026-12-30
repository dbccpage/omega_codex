"""Print the pure domain reference checks (entrypoint).

AuthorityEffect: None.

    python -m aleph_ir.entrypoints.domain_reference_checks llr
    python -m aleph_ir.entrypoints.domain_reference_checks cochain

Before ALEPHIR_REFACTOR_006 these were `main()` functions inside
`domain/llr_oracle.py` and `domain/cochain_obstruction.py`; the domain
modules now return lines and this module owns stdout and the exit code.
Output lines are unchanged.
"""
from __future__ import annotations

import sys

from ..domain import cochain_obstruction, llr_oracle


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args == ["llr"]:
        lines, ok = llr_oracle.sweep_lines()
    elif args == ["cochain"]:
        lines, ok = cochain_obstruction.report_lines(), True
    else:
        print("usage: domain_reference_checks {llr|cochain}", file=sys.stderr)
        return 2
    for line in lines:
        print(line)
    return 0 if ok else 1


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
