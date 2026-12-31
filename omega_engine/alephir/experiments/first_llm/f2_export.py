"""Turn a factory dataset generation into the text pairs the F2 (Qwen LoRA) notebook reads.

  python -m experiments.first_llm.f2_export --dataset dataset.jsonl.gz --out f2_pairs.jsonl.gz

Deterministic. Same splits as F0, so the two profiles are scored on the same targets.
AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
from pathlib import Path

from .manifest import GzJsonlWriter, read_jsonl, sha256_file

PROMPT = "Lean 4 statement (prefix form):\n{stmt}\nUseful earlier lemmas:\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dataset", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    w = GzJsonlWriter(Path(a.out))
    for r in read_jsonl(Path(a.dataset)):
        stmt = " ".join(t[2:] if t.startswith("c:") else t for t in r["input"])
        w.write({"id": r["id"], "split": r["split"], "prompt": PROMPT.format(stmt=stmt),
                 "completion": "\n".join(r["labels"][:8])})
    w.close()
    print(f"{w.count} rows, sha256 {sha256_file(Path(a.out))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
