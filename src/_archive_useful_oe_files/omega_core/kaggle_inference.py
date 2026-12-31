#!/usr/bin/env python3
"""Data curation pipeline for the NVIDIA Nemotron Model Reasoning Challenge.

Replaces the previous zero-shot inference script. The competition evaluates
a LoRA adapter, not pre-computed answers, so this pipeline curates training
data rather than running inference.

Pipeline stages (omega_core Rust -> Python translations):
  Stage 1: EpistemicSieve   -> Remove structurally flawed traces   [Impact #2]
  Stage 2: SBE Metrics      -> Rank traces by reasoning quality    [Impact #4]
  Stage 3: EverettAmplifier -> Weight diverse correct traces       [Impact #1]

Utility functions (importable, not part of main pipeline):
  - QUIP ablation_study()          -> Prompt fragment optimization [Impact #3]
  - CoboundaryNorm consistency     -> Post-training validation     [Impact #6]

Sits between kaggle_data_generator.py (upstream) and lora_trainer.py (downstream).

Usage:
    # Full pipeline: Generate -> Curate -> Train
    python kaggle_data_generator.py --num-puzzles 5000 --output-jsonl traces.jsonl
    python kaggle_inference.py --input traces.jsonl --output curated_train.csv
    python lora_trainer.py --train-csv curated_train.csv

    # With thresholds:
    python kaggle_inference.py --input traces.jsonl --sbe-threshold 0.3 --max-examples 3000

    # Full metadata output:
    python kaggle_inference.py --input traces.jsonl --output-jsonl curated.jsonl
"""

import argparse
import csv
import json
import math
import re
import sys
from collections import defaultdict
from pathlib import Path


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 1: Epistemic Sieve — 4 Trap Detectors
# Rust source: omega_core/src/ascent/engine/pipeline/epistemic_sieve.rs
# TrapDetector enum: HiddenBoundaryCondition, RenormalizedRestatement,
#                    ConceptualAttractorLoop, ElegantNonsense
# Impact rank: 2/7
# ═══════════════════════════════════════════════════════════════════════════════

def detect_hidden_assumption(trace: str) -> bool:
    """Trap 1: HiddenBoundaryCondition.

    Flags traces that introduce assumptions not present in the puzzle.
    """
    patterns = [
        r"\b(assume|assuming|let us suppose|without loss of generality)\b",
        r"\b(clearly|obviously|trivially)\b",
    ]
    return any(re.search(p, trace, re.IGNORECASE) for p in patterns)


def detect_restated_problem(trace: str, prompt: str) -> bool:
    """Trap 2: RenormalizedRestatement.

    Flags traces where >60% of words overlap the prompt without new structure.
    """
    prompt_words = set(prompt.lower().split())
    trace_words = trace.lower().split()
    if not trace_words:
        return True
    overlap = sum(1 for w in trace_words if w in prompt_words)
    return overlap / len(trace_words) > 0.6


def detect_circular_reasoning(trace: str) -> bool:
    """Trap 3: ConceptualAttractorLoop.

    Flags traces with repeated step patterns (>30% lines are duplicates
    after normalizing numbers). Excludes example enumeration lines
    (e.g., "Example 1: ...") which naturally repeat in structure.
    """
    lines = [line.strip() for line in trace.split("\n") if line.strip()]
    if len(lines) < 4:
        return False
    # Skip lines that enumerate examples — these repeat by design
    example_pattern = re.compile(r"^\s*example\s+\d+", re.IGNORECASE)
    reasoning_lines = [l for l in lines if not example_pattern.match(l)]
    if len(reasoning_lines) < 4:
        return False
    seen: set[str] = set()
    repeats = 0
    for line in reasoning_lines:
        normalized = re.sub(r"\d+", "N", line.lower())
        if normalized in seen:
            repeats += 1
        seen.add(normalized)
    return repeats / len(reasoning_lines) > 0.3


def detect_elegant_nonsense(trace: str, expected_answer: str) -> bool:
    r"""Trap 4: ElegantNonsense.

    Flags coherent traces that arrive at the wrong answer.
    Checks the last \boxed{} occurrence to match competition extraction.
    """
    matches = re.findall(r"\\boxed\{([^}]+)\}", trace)
    if not matches:
        return True  # no boxed answer = unusable
    return matches[-1].strip() != expected_answer.strip()


def epistemic_filter(traces: list[dict]) -> tuple[list[dict], dict]:
    """Run all 4 trap detectors. Returns (clean_traces, rejection_stats)."""
    stats = {
        "input": len(traces),
        "hidden_assumption": 0,
        "restated_problem": 0,
        "circular_reasoning": 0,
        "elegant_nonsense": 0,
        "passed": 0,
    }
    clean = []
    for t in traces:
        cot = t.get("chain_of_thought", "")
        prompt = t.get("prompt", "")
        answer = t.get("answer", "")

        if detect_hidden_assumption(cot):
            stats["hidden_assumption"] += 1
            continue
        if detect_restated_problem(cot, prompt):
            stats["restated_problem"] += 1
            continue
        if detect_circular_reasoning(cot):
            stats["circular_reasoning"] += 1
            continue
        if detect_elegant_nonsense(cot, answer):
            stats["elegant_nonsense"] += 1
            continue

        clean.append(t)

    stats["passed"] = len(clean)
    return clean, stats


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 2: SBE Quality Metrics
# Rust source: omega_core/src/ascent/algebra/lambdas/l097/sbe/density_matrix.rs
# DensityMatrix::von_neumann_entropy() and DensityMatrix::purity()
# Impact rank: 4/7
# ═══════════════════════════════════════════════════════════════════════════════

def compute_step_scores(trace: str) -> list[float]:
    """Derive per-step confidence scores from trace structure.

    When LLM token probabilities are unavailable, score each line by
    structural quality:
      1.0 — computation, result, or final answer
      0.7 — observation or pattern identification
      0.3 — label-only or transition
    """
    lines = [line.strip() for line in trace.split("\n") if line.strip()]
    scores = []
    for line in lines:
        has_computation = bool(re.search(r"\d+\s*[+\-*/^%&|<>]=?\s*\d+", line))
        has_result = bool(
            re.search(r"(?:result|output|answer|=)\s*[:=]?\s*\S", line, re.IGNORECASE)
        )
        has_arrow = "->" in line or "=>" in line
        has_boxed = "\\boxed" in line

        if has_boxed or has_computation or has_result or has_arrow:
            scores.append(1.0)
        elif re.search(
            r"(pattern|transform|rule|observe|examine|identify)", line, re.IGNORECASE
        ):
            scores.append(0.7)
        else:
            scores.append(0.3)
    return scores if scores else [0.5]


def trace_purity(step_scores: list[float]) -> float:
    """Purity Tr(rho^2). Maps DensityMatrix::purity().

    1.0 = perfectly coherent. 1/d = maximally mixed.
    """
    if not step_scores:
        return 0.0
    total = sum(step_scores)
    if total == 0:
        return 0.0
    probs = [s / total for s in step_scores]
    return sum(p * p for p in probs)


def trace_entropy(step_scores: list[float]) -> float:
    """Von Neumann entropy S = -sum(p_i log p_i).

    Maps DensityMatrix::von_neumann_entropy(). Lower = more focused.
    """
    if not step_scores:
        return 0.0
    total = sum(step_scores)
    if total == 0:
        return 0.0
    probs = [s / total for s in step_scores]
    return -sum(p * math.log(p) for p in probs if p > 1e-12)


def computational_density(step_scores: list[float]) -> float:
    """Fraction of steps that contain actual computation (score == 1.0).

    Rewards traces that DO math over traces that merely DESCRIBE steps.
    A trace where 8/10 lines have concrete calculations scores 0.8.
    """
    if not step_scores:
        return 0.0
    return sum(1 for s in step_scores if s >= 1.0) / len(step_scores)


def rank_traces_by_quality(
    traces: list[dict], threshold: float = 0.0
) -> list[dict]:
    """Rank by SBE quality = density + purity - entropy. Filter by threshold.

    Density (fraction of computational lines) is the primary signal.
    This rewards traces with concrete calculations over generic descriptions.
    """
    for t in traces:
        scores = compute_step_scores(t.get("chain_of_thought", ""))
        t["step_scores"] = scores
        t["sbe_purity"] = trace_purity(scores)
        t["sbe_entropy"] = trace_entropy(scores)
        t["sbe_density"] = computational_density(scores)
        t["sbe_quality"] = 0.5 * t["sbe_density"] + 0.3 * t["sbe_purity"] - 0.1 * t["sbe_entropy"]

    ranked = sorted(traces, key=lambda t: -t["sbe_quality"])
    if threshold > 0:
        ranked = [t for t in ranked if t["sbe_quality"] >= threshold]
    return ranked


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 3: Everett Diversity Weighting
# Rust source: omega_core/src/ascent/engine/reasoning/everett_amplifier.rs
# EverettAmplifier::amplify() — Born rule branch selection
# Impact rank: 1/7
# ═══════════════════════════════════════════════════════════════════════════════

def everett_diversity_weight(
    traces: list[dict], temperature: float = 1.0
) -> list[float]:
    """Weight traces by diversity. Mirrors EverettAmplifier Born amplitude.

    Puzzle groups with multiple distinct correct reasoning paths get a
    log(1 + unique_paths) diversity bonus. Weights are softmax-normalized.
    """
    groups: dict[str, list[int]] = defaultdict(list)
    for i, t in enumerate(traces):
        if not t.get("is_correct", True):
            continue
        pid = t.get("id", t.get("puzzle_id", str(i)))
        groups[pid].append(i)

    raw_weights = [1.0] * len(traces)
    for _pid, indices in groups.items():
        cots = [traces[i].get("chain_of_thought", "") for i in indices]
        unique_paths = len(set(cots))
        bonus = math.log1p(unique_paths)
        for i in indices:
            raw_weights[i] *= bonus

    # Softmax normalization (Born rule analog)
    if not raw_weights:
        return []
    max_w = max(raw_weights)
    exp_w = [math.exp((w - max_w) / max(temperature, 1e-8)) for w in raw_weights]
    total = sum(exp_w)
    if total == 0:
        return [1.0 / len(raw_weights)] * len(raw_weights)
    return [w / total for w in exp_w]


# ═══════════════════════════════════════════════════════════════════════════════
# Utility: QUIP Prompt Fragment Ablation
# Rust source: omega_core/src/ascent/algebra/lambdas/l097/quip/ablation.rs
# AblationResult with FragmentImportance: Structural / Decorative / Conflicting
# Impact rank: 3/7
# ═══════════════════════════════════════════════════════════════════════════════

def ablation_study(
    prompt_fragments: list[str],
    evaluate_fn,
    test_puzzles: list[dict],
) -> list[dict]:
    """Systematic prompt fragment ablation.

    evaluate_fn(prompt: str, puzzles: list) -> float (accuracy).
    Returns fragments classified as Structural, Decorative, or Conflicting.
    """
    full_prompt = "\n".join(prompt_fragments)
    baseline_acc = evaluate_fn(full_prompt, test_puzzles)

    results = []
    for i, fragment in enumerate(prompt_fragments):
        reduced = "\n".join(f for j, f in enumerate(prompt_fragments) if j != i)
        reduced_acc = evaluate_fn(reduced, test_puzzles)
        delta = reduced_acc - baseline_acc

        if delta < -0.02:
            importance = "Structural"  # removing it hurts
        elif delta > 0.02:
            importance = "Conflicting"  # removing it helps
        else:
            importance = "Decorative"  # no measurable effect

        results.append(
            {
                "fragment_index": i,
                "fragment": fragment[:80],
                "baseline_acc": baseline_acc,
                "reduced_acc": reduced_acc,
                "delta": delta,
                "importance": importance,
            }
        )

    return sorted(results, key=lambda r: r["delta"])


def optimize_prompt(fragments: list[str], ablation_results: list[dict]) -> str:
    """Remove Conflicting fragments, keep Structural + Decorative."""
    conflicting = {
        r["fragment_index"]
        for r in ablation_results
        if r["importance"] == "Conflicting"
    }
    return "\n".join(f for i, f in enumerate(fragments) if i not in conflicting)


# ═══════════════════════════════════════════════════════════════════════════════
# Utility: Coboundary Norm — Post-Training Validation
# Rust source: omega_core/src/ascent/algebra/lambdas/l028/coboundary.rs
# CoboundaryNorm::compute_l1_rigidity()
# Impact rank: 6/7
# ═══════════════════════════════════════════════════════════════════════════════

def answer_consistency_score(answers: list[str]) -> float:
    """L1 coboundary norm for answer consistency.

    Run each puzzle N times, check agreement.
    Returns 0.0 (perfect agreement) to 1.0 (total disagreement).
    """
    n = len(answers)
    if n <= 1:
        return 0.0
    pairs = [(i, i + 1) for i in range(n - 1)]
    defect = sum(0.0 if answers[a] == answers[b] else 1.0 for a, b in pairs)
    return defect / len(pairs)


def find_inconsistent_puzzles(
    puzzle_answers: dict[str, list[str]], threshold: float = 0.3
) -> list[str]:
    """Return puzzle IDs where the model gives inconsistent answers.

    Use to identify training data gaps for targeted data generation.
    """
    inconsistent = []
    for pid, answers in puzzle_answers.items():
        if answer_consistency_score(answers) > threshold:
            inconsistent.append(pid)
    return inconsistent


# ═══════════════════════════════════════════════════════════════════════════════
# Pipeline: Load -> Filter -> Rank -> Weight -> Output
# ═══════════════════════════════════════════════════════════════════════════════

def load_traces(path: str) -> list[dict]:
    """Load traces from JSONL (kaggle_data_generator.py output) or CSV."""
    traces = []
    p = Path(path)

    if p.suffix == ".jsonl":
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line:
                    traces.append(json.loads(line))
    elif p.suffix == ".csv":
        with open(path, "r", encoding="utf-8") as f:
            reader = csv.DictReader(f)
            for row in reader:
                traces.append(dict(row))
    else:
        print(f"ERROR: Unsupported format: {p.suffix} (use .jsonl or .csv)", file=sys.stderr)
        sys.exit(1)

    return traces


def write_curated_csv(traces: list[dict], path: str) -> None:
    """Write curated traces to CSV for lora_trainer.py.

    Columns: id, prompt, answer, chain_of_thought, sbe_quality, weight.
    lora_trainer.py reads id/prompt/answer; chain_of_thought and metrics
    are available for an enhanced trainer that includes CoT in training.
    """
    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer", "chain_of_thought", "sbe_quality", "weight"])
        for t in traces:
            writer.writerow([
                t.get("id", ""),
                t.get("prompt", ""),
                t.get("answer", ""),
                t.get("chain_of_thought", ""),
                f"{t.get('sbe_quality', 0.0):.4f}",
                f"{t.get('weight', 1.0):.6f}",
            ])


def write_curated_jsonl(traces: list[dict], path: str) -> None:
    """Write curated traces to JSONL with full metadata."""
    with open(path, "w", encoding="utf-8") as f:
        for t in traces:
            record = {
                "id": t.get("id", ""),
                "domain": t.get("domain", ""),
                "transform": t.get("transform", ""),
                "prompt": t.get("prompt", ""),
                "answer": t.get("answer", ""),
                "chain_of_thought": t.get("chain_of_thought", ""),
                "sbe_purity": round(t.get("sbe_purity", 0.0), 4),
                "sbe_entropy": round(t.get("sbe_entropy", 0.0), 4),
                "sbe_quality": round(t.get("sbe_quality", 0.0), 4),
                "weight": round(t.get("weight", 1.0), 6),
            }
            f.write(json.dumps(record, ensure_ascii=False) + "\n")


def curate(traces: list[dict], args: argparse.Namespace) -> list[dict]:
    """Run the full 3-stage curation pipeline."""
    sep = "=" * 60
    print(f"\n{sep}")
    print(f"  Data Curation Pipeline")
    print(f"  Input: {len(traces)} traces")
    print(f"{sep}\n")

    # Stage 1: Epistemic Sieve
    print("Stage 1: Epistemic Sieve (4 trap detectors)")
    print("-" * 40)
    filtered, stats = epistemic_filter(traces)
    print(f"  Hidden assumptions: {stats['hidden_assumption']} removed")
    print(f"  Restated problems:  {stats['restated_problem']} removed")
    print(f"  Circular reasoning: {stats['circular_reasoning']} removed")
    print(f"  Elegant nonsense:   {stats['elegant_nonsense']} removed")
    print(f"  Passed: {stats['passed']}/{stats['input']}")
    print()

    # Stage 2: SBE Quality Ranking
    print(f"Stage 2: SBE Quality Ranking (threshold={args.sbe_threshold})")
    print("-" * 40)
    ranked = rank_traces_by_quality(filtered, threshold=args.sbe_threshold)
    print(f"  Traces above threshold: {len(ranked)}/{len(filtered)}")
    if ranked:
        qualities = [t["sbe_quality"] for t in ranked]
        print(f"  Quality range: [{min(qualities):.4f}, {max(qualities):.4f}]")
        print(f"  Mean quality:  {sum(qualities) / len(qualities):.4f}")
    print()

    # Stage 3: Everett Diversity Weighting
    print("Stage 3: Everett Diversity Weighting")
    print("-" * 40)
    weights = everett_diversity_weight(ranked, temperature=args.everett_temp)
    for i, w in enumerate(weights):
        ranked[i]["weight"] = w
    if weights:
        print(f"  Weight range: [{min(weights):.6f}, {max(weights):.6f}]")
    print()

    # Cap output size
    if args.max_examples and len(ranked) > args.max_examples:
        print(f"Capping to {args.max_examples} examples (from {len(ranked)})")
        ranked = ranked[: args.max_examples]

    # Domain distribution
    domains: dict[str, int] = defaultdict(int)
    for t in ranked:
        domains[t.get("domain", "unknown")] += 1
    print("Output distribution:")
    for domain, count in sorted(domains.items()):
        print(f"  {domain}: {count}")

    print(f"\n{sep}")
    print(f"  Output: {len(ranked)} curated traces")
    print(f"{sep}\n")

    return ranked


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Data curation pipeline for NVIDIA Nemotron Reasoning Challenge"
    )
    parser.add_argument(
        "--input",
        required=True,
        help="Input traces (.jsonl from kaggle_data_generator.py, or .csv)",
    )
    parser.add_argument(
        "--output",
        default="curated_train.csv",
        help="Output CSV for lora_trainer.py (default: curated_train.csv)",
    )
    parser.add_argument(
        "--output-jsonl",
        default=None,
        help="Also write curated JSONL with full metadata",
    )
    parser.add_argument(
        "--sbe-threshold",
        type=float,
        default=0.0,
        help="Minimum SBE quality score (0.0 = keep all)",
    )
    parser.add_argument(
        "--everett-temp",
        type=float,
        default=1.0,
        help="Temperature for Everett diversity weighting",
    )
    parser.add_argument(
        "--max-examples",
        type=int,
        default=0,
        help="Maximum output examples (0 = no limit)",
    )
    args = parser.parse_args()

    # Load
    traces = load_traces(args.input)
    if not traces:
        print("ERROR: No traces loaded.", file=sys.stderr)
        sys.exit(1)

    # Curate
    curated = curate(traces, args)
    if not curated:
        print("ERROR: All traces filtered out. Loosen thresholds.", file=sys.stderr)
        sys.exit(1)

    # Write outputs
    write_curated_csv(curated, args.output)
    print(f"Wrote {len(curated)} examples to {args.output}")

    if args.output_jsonl:
        write_curated_jsonl(curated, args.output_jsonl)
        print(f"Wrote {len(curated)} traces to {args.output_jsonl}")

    print(f"\nNext step: python lora_trainer.py --train-csv {args.output}")


if __name__ == "__main__":
    main()
