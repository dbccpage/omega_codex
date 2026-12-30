"""CLI entrypoint for Aleph IR evaluation harness.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from ..domain.evaluate_records import DEFAULT_TOOLCHAIN
from ..domain.evaluate_scoring import evaluate, markdown_table
from ..domain.evaluate_synthetic import synthetic_corpus
from ..infrastructure.corpus_files import load_edges, load_ir


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Evaluate Aleph IR candidate/verification outputs.")
    ap.add_argument("--ir", help="IR JSONL (pilot decl.jsonl format)")
    ap.add_argument("--ground-truth", help="adjudicated.tsv or generic edge TSV/JSONL")
    ap.add_argument("--verification", help="results.tsv or generic verification rows")
    ap.add_argument("--verification-toolchain",
                    help="toolchain stamp for verification rows lacking one")
    ap.add_argument("--expected-toolchain", default=DEFAULT_TOOLCHAIN)
    ap.add_argument("--synthetic", action="store_true",
                    help="use the seeded synthetic corpus (fence: harness check only)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", help="write JSON report here")
    args = ap.parse_args(argv)

    fence = None
    if args.synthetic or not args.ir:
        decls, gt, verification = synthetic_corpus(args.seed)
        fence = ("SYNTHETIC corpus (seed=%d): numbers measure the harness on "
                 "pilot-shaped fixtures, not corpus recall." % args.seed)
        if not args.synthetic:
            fence += " No --ir supplied (pilot decl.jsonl not present)."
    else:
        decls = load_ir(args.ir)
        gt = load_edges(args.ground_truth) if args.ground_truth else []
        verification = (load_edges(args.verification,
                                   toolchain=args.verification_toolchain)
                        if args.verification else [])
    report = evaluate(decls, gt, verification, args.expected_toolchain,
                      clock=time.perf_counter)
    if fence:
        report["fence"] = fence
        print(fence)
    print(f"decls={report['decls']} eligible_defs={report['eligible_defs']} "
          f"gt_edges={report['ground_truth_edges']} "
          f"positives={report['positive_bridges']} separated={report['separated']} "
          f"unresolved_gt={report['unresolved_gt']} "
          f"eligible_coverage={report['eligible_coverage']:.3f} "
          f"({report['queries_in_ir']}/{report['queries_total']} queries in IR)")
    print(markdown_table(report))
    if args.out:
        Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
