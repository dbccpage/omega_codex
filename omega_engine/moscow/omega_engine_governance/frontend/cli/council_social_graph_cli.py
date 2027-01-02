"""Council actor corpus CLI composition root.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Sequence

from omega_engine_cognitive_operations.infrastructure.corpus_paths import GRAPH_SUBPATH
from omega_engine_governance.infrastructure.actor_corpus.file_actor_corpus import (
    FileActorCorpus,
)
from omega_engine_governance.infrastructure.actor_corpus.social_graph import render
from omega_engine_governance.use_cases.actor_corpus.social_graph import build


def main(argv: Sequence[str] | None = None) -> int:
    import argparse
    import sys

    parser = argparse.ArgumentParser(description="Build the council social graph.")
    parser.add_argument("--repo-root", default=".", help="repository root")
    parser.add_argument("--write", action="store_true", help="write the graph artifact")
    args = parser.parse_args(argv)

    root = Path(args.repo_root).resolve()
    graph, actors, findings = build(root, corpus=FileActorCorpus())

    if findings:
        print(f"REFUSED: {len(findings)} findings")
        for finding in findings[:20]:
            print(f"  {finding}")
        return 1

    summary = {}
    for edge in graph.edges:
        summary[edge.kind] = summary.get(edge.kind, 0) + 1
    print(f"actors {len(actors)}, edges {len(graph.edges)}")
    for kind, count in sorted(summary.items()):
        print(f"  {kind:20s} {count}")
    print(f"  external ancestry recorded for {len(graph.external_ancestors)} actors")

    if args.write:
        target = root / GRAPH_SUBPATH
        target.write_text(render(graph, actors), encoding="utf-8", newline="\n")
        print(f"wrote {target}")
    else:
        print("(dry run; pass --write to emit the artifact)")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
