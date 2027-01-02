"""Council actor corpus CLI composition root.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
from pathlib import Path

from omega_engine_cognitive_operations.infrastructure.corpus_paths import LADDER_SUBPATH
from omega_engine_governance.domain.actor_corpus.competence_ladder import (
    COMPETENCE_STAGES,
    render,
)
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.use_cases.actor_corpus.competence_ladder import build


def main() -> None:
    parser = argparse.ArgumentParser(description="Build the council competence ladder.")
    parser.add_argument(
        "--write",
        action="store_true",
        help="Write the rendered artifact to its canonical location.",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parents[3]
    ladder, actors = build(repo_root, corpus=FileActorCorpus())
    rendered = render(ladder, actors)

    if args.write:
        target = repo_root / LADDER_SUBPATH
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"wrote {target} with {len(actors)} actors across {len(COMPETENCE_STAGES)} stages")
    else:
        print(rendered)


if __name__ == "__main__":
    main()
