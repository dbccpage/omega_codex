#!/usr/bin/env python3
"""Benchmark all deterministic solvers against the full competition dataset.

Runs classify_prompt() + solve_* for each problem, compares to ground truth,
and outputs per-category solve rates + failed IDs for debugging.

Usage:
    python benchmark_solvers.py --input ../OpenMathReasoning/nvidia_training.csv \
                                --output benchmark_results.json

Output JSON schema:
    {
      "summary": {"total": N, "routed": N, "solved": N, "combined_rate": float},
      "categories": {
        "numeral": {"total": N, "solved": N, "failed": N, "rate": float, "failed_ids": [...]},
        ...
      }
    }
"""

import argparse
import csv
import json
import sys
import time
from pathlib import Path

# Add script directory to path for local imports
sys.path.insert(0, str(Path(__file__).parent))

from kaggle_inference import classify_prompt
from kaggle_solvers import solve_cipher, solve_gravity, solve_numeral, solve_unit

_SOLVERS = {
    "numeral": solve_numeral,
    "cipher": solve_cipher,
    "unit": solve_unit,
    "gravity": solve_gravity,
}

_DETERMINISTIC_CATEGORIES = set(_SOLVERS.keys())


def run_benchmark(input_csv: str) -> dict:
    """Run all solvers against the competition dataset.

    Returns a results dict with summary and per-category breakdown.
    """
    results = {
        "summary": {
            "total": 0,
            "routed": 0,
            "deterministic": 0,
            "solved": 0,
            "combined_rate": 0.0,
        },
        "categories": {},
    }

    with open(input_csv, encoding="utf-8") as f:
        reader = csv.reader(f)
        header = next(reader)

        for row in reader:
            pid, prompt, expected = row[0], row[1], row[2]
            results["summary"]["total"] += 1

            category = classify_prompt(prompt)
            if category != "unknown":
                results["summary"]["routed"] += 1

            if category not in results["categories"]:
                results["categories"][category] = {
                    "total": 0,
                    "solved": 0,
                    "failed": 0,
                    "rate": 0.0,
                    "failed_ids": [],
                }

            cat_stats = results["categories"][category]
            cat_stats["total"] += 1

            # Only benchmark deterministic categories
            if category not in _DETERMINISTIC_CATEGORIES:
                continue

            results["summary"]["deterministic"] += 1
            solver = _SOLVERS[category]
            result = solver(prompt)

            if result is not None and result.strip() == expected.strip():
                cat_stats["solved"] += 1
                results["summary"]["solved"] += 1
            else:
                cat_stats["failed"] += 1
                cat_stats["failed_ids"].append(pid)

    # Compute rates
    for cat_stats in results["categories"].values():
        total = cat_stats["total"]
        if total > 0:
            cat_stats["rate"] = cat_stats["solved"] / total

    det = results["summary"]["deterministic"]
    if det > 0:
        results["summary"]["combined_rate"] = results["summary"]["solved"] / det

    return results


def main():
    parser = argparse.ArgumentParser(description="Benchmark solvers against competition data")
    parser.add_argument(
        "--input",
        required=True,
        help="Input CSV (id, prompt, answer) -- nvidia_training.csv",
    )
    parser.add_argument(
        "--output",
        default="benchmark_results.json",
        help="Output JSON with per-category results (default: benchmark_results.json)",
    )
    args = parser.parse_args()

    if not Path(args.input).exists():
        print(f"ERROR: Input file not found: {args.input}", file=sys.stderr)
        sys.exit(1)

    print(f"Benchmarking solvers against {args.input}...")
    start = time.time()
    results = run_benchmark(args.input)
    elapsed = time.time() - start

    # Print summary
    s = results["summary"]
    print(f"\nCompleted in {elapsed:.1f}s")
    print(f"Total problems: {s['total']}")
    print(f"Routed (non-unknown): {s['routed']}")
    print(f"Deterministic categories: {s['deterministic']}")
    print(f"Solved correctly: {s['solved']}")
    print(f"Combined solve rate: {s['combined_rate']:.4f} ({s['combined_rate']*100:.2f}%)")
    print()

    # Per-category breakdown
    for cat in sorted(results["categories"].keys()):
        cs = results["categories"][cat]
        rate_str = f"{cs['rate']*100:.2f}%" if cs["total"] > 0 else "N/A"
        print(f"  {cat}: {cs['solved']}/{cs['total']} ({rate_str})")
        if cs["failed_ids"] and len(cs["failed_ids"]) <= 20:
            print(f"    Failed IDs: {cs['failed_ids']}")
        elif cs["failed_ids"]:
            print(f"    Failed: {len(cs['failed_ids'])} problems (first 10: {cs['failed_ids'][:10]})")

    # Write JSON (strip large failed_ids lists for readability, keep in file)
    with open(args.output, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nResults written to {args.output}")


if __name__ == "__main__":
    main()
