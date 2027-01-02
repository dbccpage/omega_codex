"""Pre-flight one generated checker-input bundle against a draft checker.

    python tools/preflight_draft.py <records root> <L###> <checker.py>

Prints one row per disagreement and exits 1 when there is any.  A draft
checker is never the replay of record.

AuthorityEffect: None
"""

from __future__ import annotations

import sys
from pathlib import Path

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    current_context,
)
from omega_engine_pfp.infrastructure.level_engine.host.native_port import check

ROOT = current_context().runtime_root

from omega_engine_pfp.infrastructure.level_engine.host.research_engine.canon import (  # noqa: E402
    load_path,
)
from omega_engine_pfp.infrastructure.level_engine.host.research_engine.preflight import (  # noqa: E402
    CheckerPin,
    preflight,
)


def main(argv: list[str]) -> int:
    root, level, checker = Path(argv[0]), argv[1], Path(argv[2])
    doc = load_path(root / "bindings" / "generated" / "checker_input" / f"{level}.json")
    assert isinstance(doc, dict)
    out = preflight(doc, CheckerPin(checker, str(check("file_digest", path=str(checker)))))
    rows = out["rows"]
    assert isinstance(rows, list)
    for r in rows:
        print(r)
    print(f"target {out['target']}")
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
