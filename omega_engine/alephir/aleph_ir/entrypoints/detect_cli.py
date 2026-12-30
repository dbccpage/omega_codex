"""CLI entrypoint for candidate + law-pattern detection over IR JSONL.

AuthorityEffect: None. Syntactic leads only.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from ..domain.detect_laws import detect_all
from ..domain.detect_records import CONFIDENCE
from ..infrastructure.corpus_files import load_alias_whitelist
from ..infrastructure.corpus_files import load_records_from_file as load_records


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Candidate + law-pattern detection over IR JSONL "
                    "(syntactic leads only; AuthorityEffect: None)")
    parser.add_argument("input", help="IR JSONL (pilot rows or DeclRecord dicts)")
    parser.add_argument("--mode", choices=("cross", "within", "all"),
                        default="cross")
    parser.add_argument("--max-pairs-per-bucket", type=int, default=None)
    parser.add_argument("--max-scores", type=int, default=None,
                        help="stop after this many scored candidates in a bucket")
    parser.add_argument("--max-postings", type=int, default=None,
                        help="stop after this many index postings in a bucket")
    parser.add_argument("--aliases", default=None,
                        help="alias whitelist file (JSON or text)")
    parser.add_argument("--max-rare-df", type=int, default=4)
    parser.add_argument("--out", default=None, help="write JSON here")
    args = parser.parse_args(argv)
    records = load_records(args.input)
    aliases = load_alias_whitelist(args.aliases) if args.aliases else None
    result = detect_all(records, mode=args.mode,
                        max_pairs_per_bucket=args.max_pairs_per_bucket,
                        aliases=aliases, max_rare_df=args.max_rare_df,
                        max_scores=args.max_scores,
                        max_postings=args.max_postings)
    bucket = result["candidate_pairs"]
    payload = {
        "records": result["records"],
        "candidate_pairs": [p.to_dict() for p in bucket["pairs"]],
        "buckets": [s.to_dict() for s in bucket["buckets"]],
        "total_pairs": bucket["total_pairs"],
        "emitted_pairs": bucket["emitted_pairs"],
        "omitted_pairs": bucket["omitted_pairs"],
        "incomplete": bucket["incomplete"],
        "eligible_pairs": bucket["eligible_pairs"],
        "visited_pairs": bucket["visited_pairs"],
        "generated_candidates": bucket["generated_candidates"],
        "duplicate_candidates": bucket["duplicate_candidates"],
        "verified_pairs": bucket["verified_pairs"],
        "scores_evaluated": bucket["scores_evaluated"],
        "postings_visited": bucket["postings_visited"],
        "incomplete_recall": bucket["incomplete_recall"],
        "omitted_establishes_inequivalence":
            bucket["omitted_establishes_inequivalence"],
        "retrieval": bucket["retrieval"],
        "law_hits": [h.to_dict() for h in result["law_hits"]],
        "law_counts": result["law_counts"],
        "pilot_role_counts": result["pilot_role_counts"],
        "joined_profiles": result["joined_profiles"],
        "subterm_pairs": [p.to_dict()
                          for p in result["subterm_pairs"]["pairs"]],
        "confidence": CONFIDENCE,
        "authority_effect": "None",
    }
    text = json.dumps(payload, indent=2) + "\n"
    if args.out:
        Path(args.out).write_text(text)
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
