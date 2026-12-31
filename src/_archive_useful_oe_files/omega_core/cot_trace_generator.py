#!/usr/bin/env python3
"""Chain-of-Thought trace generator for the Kaggle Nemotron Reasoning Challenge.

Generates verified CoT training examples by combining:
  - classify_prompt() from kaggle_inference.py (category router)
  - Deterministic solvers from kaggle_solvers.py
  - Category-specific prompt templates from kaggle_solvers.py
  - Epistemic sieve from kaggle_inference.py (quality filter)

For the 4 deterministic categories (numeral, cipher, unit, gravity), the solver
provides a verified answer and the trace walks through the solution steps.

For the 3 non-deterministic categories (bit, numeric_equation, symbol_equation),
a strategy template is generated with a placeholder answer.

Usage:
    python cot_trace_generator.py --input ../OpenMathReasoning/nvidia_training.csv \\
                                  --output synthetic_train.csv
"""

import argparse
import csv
import json
import re
import sys
from pathlib import Path

from kaggle_inference import (
    classify_prompt,
    detect_circular_reasoning,
    detect_elegant_nonsense,
    detect_hidden_assumption,
    detect_restated_problem,
)
from kaggle_solvers import (
    PROMPT_TEMPLATES,
    solve_cipher,
    solve_gravity,
    solve_numeral,
    solve_unit,
)

# Map category -> solver function (None for non-deterministic categories)
_SOLVERS = {
    "numeral": solve_numeral,
    "cipher": solve_cipher,
    "unit": solve_unit,
    "gravity": solve_gravity,
    "bit": None,
    "numeric_equation": None,
    "symbol_equation": None,
}


def _build_numeral_trace(prompt: str, answer: str) -> str:
    """Build a step-by-step CoT trace for numeral conversion."""
    m = re.search(r"(?:write|convert|express)\s+(?:the\s+)?number\s+(\d+)", prompt, re.IGNORECASE)
    if not m:
        m = re.search(r"\bNow[,:]?\s+(\d+)", prompt)
    if not m:
        return f"Convert the number to Roman numerals.\n\n\\boxed{{{answer}}}"

    num = int(m.group(1))
    roman_values = [
        (1000, "M"), (900, "CM"), (500, "D"), (400, "CD"),
        (100, "C"), (90, "XC"), (50, "L"), (40, "XL"),
        (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"),
    ]

    # Build concise decomposition instead of per-step lines
    remaining = num
    decomposition = []
    for value, numeral in roman_values:
        count = remaining // value
        if count > 0:
            decomposition.append(f"{numeral}*{count}={value*count}")
            remaining -= value * count

    steps = [
        f"Convert {num} to Roman numerals using standard rules.",
        f"Decompose: {', '.join(decomposition)}.",
        f"Concatenate: {answer}",
        f"\n\\boxed{{{answer}}}",
    ]
    return "\n".join(steps)


def _build_cipher_trace(prompt: str, answer: str) -> str:
    """Build a step-by-step CoT trace for cipher decryption."""
    # Count example pairs
    n_examples = sum(1 for line in prompt.strip().split("\n")
                     if " -> " in line and "secret" not in line.lower()
                     and "example" not in line.lower())

    lines = [
        f"This is a substitution cipher with {n_examples} example pairs.",
        "Build a character mapping from each encrypted-to-plaintext pair.",
        "Apply known mappings to partially decrypt the test sentence.",
        "Match partially-decrypted words against the vocabulary by length and known positions.",
        "Iterate until all characters are resolved.",
        f"Decrypted: {answer}",
        f"\n\\boxed{{{answer}}}",
    ]
    return "\n".join(lines)


def _build_unit_trace(prompt: str, answer: str) -> str:
    """Build a step-by-step CoT trace for unit conversion."""
    lines = []
    examples = []

    for line in prompt.strip().split("\n"):
        line = line.strip()
        m = re.search(r"([\d.]+)\s*\w*\s+becomes\s+([\d.]+)", line)
        if m:
            inp = m.group(1)
            out = m.group(2)
            examples.append((inp, out))

    if examples:
        factors = [float(o) / float(i) for i, o in examples]
        avg = sum(factors) / len(factors)
        lines.append(f"This is a unit conversion with {len(examples)} examples.")
        lines.append(f"Compute factor = output / input for each example pair.")
        lines.append(f"The conversion factor is approximately {avg:.6f}.")
    else:
        lines.append("No conversion examples found.")

    m = re.search(r"convert.*?:\s*([\d.]+)", prompt, re.IGNORECASE)
    if m:
        test_val = m.group(1)
        lines.append(f"Apply the factor to the test input {test_val}.")
        if examples:
            avg = sum(float(o) / float(i) for i, o in examples) / len(examples)
            lines.append(f"Result: {test_val} * {avg:.6f} = {answer}")

    lines.append(f"\n\\boxed{{{answer}}}")
    return "\n".join(lines)


def _build_gravity_trace(prompt: str, answer: str) -> str:
    """Build a step-by-step CoT trace for gravity computation."""
    lines = []
    examples = []

    for line in prompt.strip().split("\n"):
        line = line.strip()
        m = re.search(r"t\s*=\s*([\d.]+)\s*s.*?distance\s*=\s*([\d.]+)", line, re.IGNORECASE)
        if m:
            t = m.group(1)
            d = m.group(2)
            examples.append((t, d))

    if examples:
        g_vals = [2 * float(d) / (float(t) ** 2) for t, d in examples]
        avg_g = sum(g_vals) / len(g_vals)
        lines.append(f"The gravitational constant has been changed. Use d = 0.5 * g * t^2.")
        lines.append(f"From {len(examples)} example observations, compute g = 2*d/t^2 for each.")
        lines.append(f"The gravitational constant is approximately g = {avg_g:.6f}.")
    else:
        lines.append("No example observations found.")

    m = re.search(r"(?:determine|calculate|find|compute).*?t\s*=\s*([\d.]+)", prompt, re.IGNORECASE)
    if m:
        test_t = m.group(1)
        if examples:
            lines.append(f"For t = {test_t}s: d = 0.5 * {avg_g:.6f} * {test_t}^2 = {answer}")
        else:
            lines.append(f"Compute d = 0.5 * g * {test_t}^2")

    lines.append(f"\n\\boxed{{{answer}}}")
    return "\n".join(lines)


def _build_strategy_trace(category: str, prompt: str) -> str:
    """Build a strategy-only trace for non-deterministic categories."""
    template = PROMPT_TEMPLATES.get(category, "")
    lines = [
        f"Category: {category}",
        "",
        template.strip(),
        "",
        "Applying the strategy to the given problem:",
        "",
        "\\boxed{}",
    ]
    return "\n".join(lines)


_TRACE_BUILDERS = {
    "numeral": _build_numeral_trace,
    "cipher": _build_cipher_trace,
    "unit": _build_unit_trace,
    "gravity": _build_gravity_trace,
}


def generate_cot_trace(prompt: str, answer: str) -> dict:
    """Generate a chain-of-thought trace for a competition problem.

    Returns a dict with keys:
        prompt: the original problem prompt
        chain_of_thought: the CoT reasoning trace
        answer: the verified answer (or empty for strategy-only)
        category: the classified category
        solver_used: True if a deterministic solver verified the answer
    """
    category = classify_prompt(prompt)

    solver = _SOLVERS.get(category)
    solver_used = False
    verified_answer = ""

    if solver is not None:
        result = solver(prompt)
        if result is not None:
            solver_used = True
            verified_answer = result

    # Build the trace
    if solver_used and category in _TRACE_BUILDERS:
        cot = _TRACE_BUILDERS[category](prompt, verified_answer)
    else:
        cot = _build_strategy_trace(category, prompt)

    return {
        "prompt": prompt,
        "chain_of_thought": cot,
        "answer": verified_answer,
        "category": category,
        "solver_used": solver_used,
    }


def epistemic_filter(trace: str, prompt: str, expected_answer: str) -> bool:
    """Run the epistemic sieve on a trace. Returns True if the trace passes."""
    if detect_hidden_assumption(trace):
        return False
    if detect_restated_problem(trace, prompt):
        return False
    if detect_circular_reasoning(trace):
        return False
    if detect_elegant_nonsense(trace, expected_answer):
        return False
    return True


def generate_training_csv(input_csv: str, output_csv: str) -> dict:
    """Generate a curated training CSV from competition data.

    Reads input_csv (id, prompt, answer), generates CoT traces,
    filters through epistemic sieve, writes output_csv.

    Returns a summary dict with per-category statistics.
    """
    stats = {
        "total": 0,
        "solver_backed": 0,
        "strategy_only": 0,
        "sieve_passed": 0,
        "sieve_failed": 0,
        "per_category": {},
    }

    rows_out = []

    with open(input_csv, encoding="utf-8") as f:
        reader = csv.reader(f)
        header = next(reader)

        for row in reader:
            pid, prompt, answer = row[0], row[1], row[2]
            stats["total"] += 1

            trace_data = generate_cot_trace(prompt, answer)
            category = trace_data["category"]

            if category not in stats["per_category"]:
                stats["per_category"][category] = {
                    "total": 0, "solver_backed": 0,
                    "sieve_passed": 0, "sieve_failed": 0,
                }
            cat_stats = stats["per_category"][category]
            cat_stats["total"] += 1

            if trace_data["solver_used"]:
                stats["solver_backed"] += 1
                cat_stats["solver_backed"] += 1
            else:
                stats["strategy_only"] += 1

            # Only apply epistemic sieve to solver-backed traces
            if trace_data["solver_used"]:
                effective_answer = trace_data["answer"]
                passes = epistemic_filter(
                    trace_data["chain_of_thought"], prompt, effective_answer
                )
                if passes:
                    stats["sieve_passed"] += 1
                    cat_stats["sieve_passed"] += 1
                    rows_out.append({
                        "id": pid,
                        "prompt": prompt,
                        "chain_of_thought": trace_data["chain_of_thought"],
                        "answer": effective_answer,
                        "category": category,
                    })
                else:
                    stats["sieve_failed"] += 1
                    cat_stats["sieve_failed"] += 1
            else:
                # Strategy-only traces always included
                rows_out.append({
                    "id": pid,
                    "prompt": prompt,
                    "chain_of_thought": trace_data["chain_of_thought"],
                    "answer": answer,  # use ground-truth answer
                    "category": category,
                })

    # Write output CSV
    with open(output_csv, "w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["id", "prompt", "chain_of_thought", "answer", "category"])
        writer.writeheader()
        for row in rows_out:
            writer.writerow(row)

    stats["output_rows"] = len(rows_out)
    return stats


def main():
    parser = argparse.ArgumentParser(description="Generate CoT training traces")
    parser.add_argument("--input", required=True, help="Input CSV (id, prompt, answer)")
    parser.add_argument("--output", required=True, help="Output CSV")
    parser.add_argument("--stats", help="Output stats JSON file")
    args = parser.parse_args()

    stats = generate_training_csv(args.input, args.output)

    print(f"Total problems: {stats['total']}")
    print(f"Solver-backed: {stats['solver_backed']}")
    print(f"Strategy-only: {stats['strategy_only']}")
    print(f"Sieve passed: {stats['sieve_passed']}")
    print(f"Sieve failed: {stats['sieve_failed']}")
    print(f"Output rows: {stats['output_rows']}")
    print()
    for cat, cs in sorted(stats["per_category"].items()):
        print(f"  {cat}: {cs['total']} total, {cs.get('solver_backed', 0)} solver, "
              f"{cs.get('sieve_passed', 0)} passed, {cs.get('sieve_failed', 0)} failed")

    if args.stats:
        with open(args.stats, "w") as f:
            json.dump(stats, f, indent=2)
        print(f"\nStats written to {args.stats}")


if __name__ == "__main__":
    main()
