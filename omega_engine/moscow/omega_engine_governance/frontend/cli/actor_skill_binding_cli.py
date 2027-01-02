"""Council actor corpus CLI composition root.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Sequence

from omega_engine_cognitive_operations.infrastructure.corpus_paths import BINDING_SUBPATH
from omega_engine_governance.infrastructure.actor_corpus.actor_skill_binding import render
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.use_cases.actor_corpus.actor_skill_binding import build


def main(argv: Sequence[str] | None = None) -> int:
    import argparse
    import sys

    parser = argparse.ArgumentParser(description="Build the actor-skill binding.")
    parser.add_argument("--repo-root", default=".", help="repository root")
    parser.add_argument("--write", action="store_true", help="write the binding artifact")
    args = parser.parse_args(argv)

    root = Path(args.repo_root).resolve()
    bound, unbound, actors, skills, findings = build(root, corpus=FileActorCorpus())

    if findings:
        print(f"REFUSED: {len(findings)} findings")
        for finding in findings[:20]:
            print(f"  {finding}")
        return 1

    print(f"actors {len(actors)}, skills {len(skills)}")
    print(f"  bound   {len(bound)}")
    print(f"  unbound {len(unbound)} (council not readable from the skill name)")
    families: dict[str, int] = {}
    for entry in unbound:
        families[entry.family] = families.get(entry.family, 0) + 1
    for family, count in sorted(families.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"    {family + '-*':12s} {count}")

    if args.write:
        target = root / BINDING_SUBPATH
        target.write_text(render(bound, unbound, actors, skills), encoding="utf-8", newline="\n")
        print(f"wrote {target}")
    else:
        print("(dry run; pass --write to emit the artifact)")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
