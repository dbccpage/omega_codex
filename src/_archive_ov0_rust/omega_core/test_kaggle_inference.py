#!/usr/bin/env python3
"""Tests for kaggle_inference.py curation pipeline.

Covers all 3 stages:
  Stage 1: EpistemicSieve (4 trap detectors)
  Stage 2: SBE Quality Metrics (purity, entropy, density, ranking)
  Stage 3: Everett Diversity Weighting (grouping, correctness filter, temperature)

Plus utility functions:
  - answer_consistency_score / find_inconsistent_puzzles
  - load_traces / write_curated_csv (I/O format)
"""

import csv
import json
import math
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))

from kaggle_inference import (
    answer_consistency_score,
    computational_density,
    compute_step_scores,
    detect_circular_reasoning,
    detect_elegant_nonsense,
    detect_hidden_assumption,
    detect_restated_problem,
    epistemic_filter,
    everett_diversity_weight,
    find_inconsistent_puzzles,
    load_traces,
    rank_traces_by_quality,
    trace_entropy,
    trace_purity,
    write_curated_csv,
)


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 1: Trap Detectors
# ═══════════════════════════════════════════════════════════════════════════════


def test_detect_hidden_assumption_flagged():
    """Known-bad traces with assumption keywords should be flagged."""
    assert detect_hidden_assumption("Assume x > 0, then the result follows.")
    assert detect_hidden_assumption("Obviously the answer is 42.")
    assert detect_hidden_assumption("Without loss of generality, set n=1.")
    assert detect_hidden_assumption("This is CLEARLY the pattern.")


def test_detect_hidden_assumption_clean():
    """Traces without assumption keywords should pass."""
    assert not detect_hidden_assumption("Step 1: XOR input with mask 10110011.")
    assert not detect_hidden_assumption("Compute 5 + 3 = 8. Result: 8.")
    assert not detect_hidden_assumption("")


def test_detect_restated_problem_high_overlap():
    """Trace that mostly repeats the prompt should be flagged."""
    prompt = "Given the numbers 1 2 3 find the pattern"
    trace = "the numbers 1 2 3 the pattern the numbers"
    assert detect_restated_problem(trace, prompt)


def test_detect_restated_problem_low_overlap():
    """Trace with new reasoning content should pass."""
    prompt = "Given the numbers 1 2 3 find the pattern"
    trace = "Step 1: Compute difference = 1. Step 2: Apply rule. Result = 4."
    assert not detect_restated_problem(trace, prompt)


def test_detect_restated_problem_empty_trace():
    """Empty trace should be flagged."""
    assert detect_restated_problem("", "any prompt")


def test_detect_circular_reasoning_repetitive():
    """Trace with >30% repeated normalized lines should be flagged."""
    lines = [
        "Step 1: compute value = 5",
        "Step 2: compute value = 10",
        "Step 3: compute value = 15",
        "Step 4: compute value = 20",
        "Step 5: compute value = 25",
    ]
    # After normalizing digits to N, all 5 lines become identical:
    # "step N: compute value = N"
    trace = "\n".join(lines)
    assert detect_circular_reasoning(trace)


def test_detect_circular_reasoning_diverse():
    """Trace with diverse lines should pass."""
    trace = (
        "Step 1: XOR the input with mask.\n"
        "Step 2: Verify all examples match.\n"
        "Step 3: Apply to test input.\n"
        "Step 4: Format as 8-bit binary.\n"
        "Step 5: The answer is 10110011."
    )
    assert not detect_circular_reasoning(trace)


def test_detect_circular_reasoning_short_trace():
    """Traces with fewer than 4 lines should never be flagged."""
    assert not detect_circular_reasoning("Line 1\nLine 2\nLine 3")


def test_detect_circular_reasoning_example_lines_excluded():
    """Lines matching 'Example N: ...' should be excluded from repeat counting."""
    lines = [
        "Example 1: input=101 output=010",
        "Example 2: input=110 output=001",
        "Example 3: input=111 output=000",
        "Example 4: input=100 output=011",
        "Step 1: Invert all bits.",
        "Step 2: Verify each example.",
        "Step 3: Apply to test.",
        "Result: 01010101",
    ]
    trace = "\n".join(lines)
    assert not detect_circular_reasoning(trace)


def test_detect_elegant_nonsense_wrong_answer():
    """Trace with wrong boxed answer should be flagged."""
    trace = r"Some reasoning... \boxed{42}"
    assert detect_elegant_nonsense(trace, "7")


def test_detect_elegant_nonsense_correct_answer():
    """Trace with correct boxed answer should pass."""
    trace = r"Some reasoning... \boxed{7}"
    assert not detect_elegant_nonsense(trace, "7")


def test_detect_elegant_nonsense_no_boxed():
    """Trace with no boxed answer should be flagged as unusable."""
    assert detect_elegant_nonsense("Just some text without an answer", "7")


def test_detect_elegant_nonsense_multiple_boxed():
    r"""Last \boxed{} should be used (competition extraction rule)."""
    trace = r"First attempt: \boxed{wrong}. Correction: \boxed{42}"
    assert not detect_elegant_nonsense(trace, "42")
    assert detect_elegant_nonsense(trace, "wrong")


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 1: Epistemic Filter (integration)
# ═══════════════════════════════════════════════════════════════════════════════


def test_epistemic_filter_integration():
    """Full filter pipeline: each trap type catches its trace, clean ones pass."""
    traces = [
        # Should be caught by hidden_assumption
        {"chain_of_thought": "Assume x > 0 then \\boxed{1}", "prompt": "p", "answer": "1"},
        # Should be caught by restated_problem (high overlap)
        {"chain_of_thought": "find the pattern given numbers", "prompt": "find the pattern given numbers", "answer": "1"},
        # Should be caught by circular_reasoning
        {"chain_of_thought": "step 1: val = 5\nstep 2: val = 10\nstep 3: val = 15\nstep 4: val = 20\nstep 5: val = 25", "prompt": "p", "answer": "1"},
        # Should be caught by elegant_nonsense (wrong answer)
        {"chain_of_thought": "Compute: 5+3=8. \\boxed{99}", "prompt": "p", "answer": "8"},
        # Should pass all filters
        {"chain_of_thought": "XOR mask = 10110011. Apply: result = 01001100. \\boxed{01001100}", "prompt": "test puzzle", "answer": "01001100"},
    ]
    clean, stats = epistemic_filter(traces)
    assert stats["input"] == 5
    assert stats["hidden_assumption"] >= 1
    assert stats["restated_problem"] >= 1
    assert stats["elegant_nonsense"] >= 1
    assert stats["passed"] >= 1
    assert len(clean) == stats["passed"]
    # The clean trace should be the last one
    assert any("01001100" in t["chain_of_thought"] for t in clean)


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 2: SBE Quality Metrics
# ═══════════════════════════════════════════════════════════════════════════════


def test_compute_step_scores_computation():
    """Lines with computation (digits + operators) should score 1.0."""
    scores = compute_step_scores("5 + 3 = 8")
    assert scores == [1.0]


def test_compute_step_scores_observation():
    """Lines with pattern/observation keywords should score 0.7."""
    scores = compute_step_scores("Observe the pattern here")
    assert scores == [0.7]


def test_compute_step_scores_label():
    """Generic label lines should score 0.3."""
    scores = compute_step_scores("This is some text")
    assert scores == [0.3]


def test_compute_step_scores_empty():
    """Empty trace should return [0.5] default."""
    assert compute_step_scores("") == [0.5]


def test_trace_purity_uniform():
    """Uniform scores should give purity = 1/n."""
    scores = [1.0, 1.0, 1.0, 1.0]
    p = trace_purity(scores)
    assert abs(p - 0.25) < 1e-9  # 4 equal -> each prob = 0.25, purity = 4 * 0.0625 = 0.25


def test_trace_purity_single():
    """Single step should give purity = 1.0."""
    assert abs(trace_purity([1.0]) - 1.0) < 1e-9


def test_trace_purity_empty():
    """Empty scores should return 0."""
    assert trace_purity([]) == 0.0


def test_trace_entropy_single():
    """Single step: entropy should be 0 (no uncertainty)."""
    assert abs(trace_entropy([1.0]) - 0.0) < 1e-9


def test_trace_entropy_uniform():
    """Uniform distribution: entropy = log(n)."""
    scores = [1.0, 1.0, 1.0, 1.0]
    e = trace_entropy(scores)
    expected = math.log(4)  # -4 * (0.25 * log(0.25)) = log(4)
    assert abs(e - expected) < 1e-9


def test_trace_entropy_empty():
    """Empty scores should return 0."""
    assert trace_entropy([]) == 0.0


def test_computational_density_all_computation():
    """All scores >= 1.0 should give density = 1.0."""
    assert abs(computational_density([1.0, 1.0, 1.0]) - 1.0) < 1e-9


def test_computational_density_mixed():
    """2 out of 4 computational lines -> density 0.5."""
    assert abs(computational_density([1.0, 0.7, 1.0, 0.3]) - 0.5) < 1e-9


def test_computational_density_empty():
    """Empty scores should return 0."""
    assert computational_density([]) == 0.0


def test_sbe_quality_formula():
    """Verify quality = 0.5*density + 0.3*purity - 0.1*entropy with known inputs."""
    # Create a trace where we know the exact step scores
    # "5 + 3 = 8" -> score 1.0 (has computation and result)
    trace = {"chain_of_thought": "5 + 3 = 8", "prompt": "test", "answer": "8"}
    ranked = rank_traces_by_quality([trace])
    t = ranked[0]
    # Single step with score 1.0 -> density=1.0, purity=1.0, entropy=0.0
    expected_quality = 0.5 * 1.0 + 0.3 * 1.0 - 0.1 * 0.0
    assert abs(t["sbe_quality"] - expected_quality) < 1e-9
    assert abs(t["sbe_quality"] - 0.8) < 1e-9


def test_rank_traces_by_quality_ordering():
    """Higher density traces should rank first."""
    traces = [
        {"chain_of_thought": "Just some text here\nMore text\nEven more", "prompt": "p", "answer": "a"},
        {"chain_of_thought": "5 + 3 = 8\n10 * 2 = 20\n\\boxed{20}", "prompt": "p", "answer": "a"},
    ]
    ranked = rank_traces_by_quality(traces)
    assert ranked[0]["sbe_quality"] > ranked[1]["sbe_quality"]


def test_rank_traces_threshold_filtering():
    """Traces below threshold should be filtered out."""
    traces = [
        {"chain_of_thought": "Just some text", "prompt": "p", "answer": "a"},
        {"chain_of_thought": "5 + 3 = 8\n\\boxed{8}", "prompt": "p", "answer": "a"},
    ]
    ranked = rank_traces_by_quality(traces, threshold=0.5)
    # Only the high-quality trace should survive
    assert all(t["sbe_quality"] >= 0.5 for t in ranked)


# ═══════════════════════════════════════════════════════════════════════════════
# Stage 3: Everett Diversity Weighting
# ═══════════════════════════════════════════════════════════════════════════════


def test_everett_single_puzzle():
    """Single trace for one puzzle: weight should be 1.0 (normalized)."""
    traces = [{"id": "p1", "chain_of_thought": "trace A"}]
    weights = everett_diversity_weight(traces)
    assert len(weights) == 1
    assert abs(weights[0] - 1.0) < 1e-9


def test_everett_multiple_puzzles_equal_distribution():
    """Multiple puzzles each with 1 trace: weights should be equal."""
    traces = [
        {"id": "p1", "chain_of_thought": "trace A"},
        {"id": "p2", "chain_of_thought": "trace B"},
        {"id": "p3", "chain_of_thought": "trace C"},
    ]
    weights = everett_diversity_weight(traces)
    assert len(weights) == 3
    # All should be equal since each puzzle has 1 unique path
    assert abs(weights[0] - weights[1]) < 1e-9
    assert abs(weights[1] - weights[2]) < 1e-9


def test_everett_diversity_bonus():
    """Puzzle with multiple unique CoT paths should get a bonus."""
    traces = [
        {"id": "p1", "chain_of_thought": "approach A"},
        {"id": "p1", "chain_of_thought": "approach B"},
        {"id": "p2", "chain_of_thought": "approach C"},
    ]
    weights = everett_diversity_weight(traces)
    # p1 has 2 unique paths -> log1p(2) bonus
    # p2 has 1 unique path -> log1p(1) bonus
    # p1 traces should have higher raw weight
    assert weights[0] > weights[2]
    assert weights[1] > weights[2]


def test_everett_groups_by_id_not_type():
    """Verify grouping is by puzzle instance ID, not puzzle type."""
    traces = [
        {"id": "p1", "puzzle_type": "bit", "chain_of_thought": "A"},
        {"id": "p2", "puzzle_type": "bit", "chain_of_thought": "B"},
        {"id": "p3", "puzzle_type": "enc", "chain_of_thought": "C"},
    ]
    weights_by_id = everett_diversity_weight(traces)
    # All have unique IDs with 1 path each -> equal weights
    assert abs(weights_by_id[0] - weights_by_id[1]) < 1e-9
    assert abs(weights_by_id[1] - weights_by_id[2]) < 1e-9

    # If grouping were by type, p1 and p2 would share a group (2 unique paths)
    # and get a bonus. Since they don't, the weights prove ID-based grouping.


def test_everett_id_vs_type_produces_different_weights():
    """Controlled data where ID-based and type-based grouping produce different results."""
    # Two traces with same type but different IDs
    traces = [
        {"id": "p1", "puzzle_type": "bit", "chain_of_thought": "method X"},
        {"id": "p2", "puzzle_type": "bit", "chain_of_thought": "method Y"},
    ]
    weights = everett_diversity_weight(traces)
    # With ID-based grouping: each ID has 1 unique path -> equal weights
    assert abs(weights[0] - weights[1]) < 1e-9
    # If it were type-based: both in "bit" group, 2 unique paths -> still equal
    # but different raw values. The key test is the next one.

    # Now: same ID, different CoTs -> grouped together, 2 unique paths
    traces2 = [
        {"id": "p1", "puzzle_type": "bit", "chain_of_thought": "method X"},
        {"id": "p1", "puzzle_type": "bit", "chain_of_thought": "method Y"},
        {"id": "p2", "puzzle_type": "enc", "chain_of_thought": "method Z"},
    ]
    weights2 = everett_diversity_weight(traces2)
    # p1 group has 2 unique paths -> log1p(2) ≈ 1.099
    # p2 group has 1 unique path -> log1p(1) ≈ 0.693
    assert weights2[0] > weights2[2]  # p1 traces weighted higher than p2


def test_everett_correctness_filter():
    """Traces with is_correct=False should get weight 1.0 (no bonus)."""
    traces = [
        {"id": "p1", "chain_of_thought": "good A", "is_correct": True},
        {"id": "p1", "chain_of_thought": "good B", "is_correct": True},
        {"id": "p1", "chain_of_thought": "bad C", "is_correct": False},
    ]
    weights = everett_diversity_weight(traces)
    assert len(weights) == 3
    # The incorrect trace (index 2) was skipped during grouping,
    # so it keeps raw weight 1.0 while correct traces get the bonus.
    # With 2 unique correct paths: bonus = log1p(2) ≈ 1.099
    # Correct traces: raw = 1.0 * log1p(2) ≈ 1.099
    # Incorrect trace: raw = 1.0 (no group membership)
    # After softmax, incorrect trace should have lower weight
    assert weights[2] < weights[0]


def test_everett_temperature_seeded():
    """Different temperatures produce different weight distributions (deterministic)."""
    traces = [
        {"id": "p1", "chain_of_thought": "A"},
        {"id": "p1", "chain_of_thought": "B"},
        {"id": "p2", "chain_of_thought": "C"},
    ]
    w_t1 = everett_diversity_weight(traces, temperature=1.0)
    w_t01 = everett_diversity_weight(traces, temperature=0.1)
    # Lower temperature -> sharper distribution (more extreme weights)
    spread_t1 = max(w_t1) - min(w_t1)
    spread_t01 = max(w_t01) - min(w_t01)
    assert spread_t01 > spread_t1


def test_everett_empty():
    """Empty traces list should return empty weights."""
    assert everett_diversity_weight([]) == []


# ═══════════════════════════════════════════════════════════════════════════════
# Utility: Coboundary Norm (answer consistency)
# ═══════════════════════════════════════════════════════════════════════════════


def test_answer_consistency_perfect():
    """All identical answers -> score 0.0 (perfect agreement)."""
    assert answer_consistency_score(["42", "42", "42"]) == 0.0


def test_answer_consistency_total_disagreement():
    """All adjacent answers differ -> score 1.0."""
    assert answer_consistency_score(["a", "b", "c"]) == 1.0


def test_answer_consistency_partial():
    """Some agreement, some not."""
    # ["a", "a", "b"] -> pairs: (a,a)=0, (a,b)=1 -> 1/2 = 0.5
    assert abs(answer_consistency_score(["a", "a", "b"]) - 0.5) < 1e-9


def test_answer_consistency_single():
    """Single answer -> score 0.0."""
    assert answer_consistency_score(["42"]) == 0.0


def test_find_inconsistent_puzzles():
    """Puzzles with high inconsistency should be returned."""
    puzzle_answers = {
        "p1": ["42", "42", "42"],       # consistent -> 0.0
        "p2": ["a", "b", "c", "d"],     # inconsistent -> 1.0
        "p3": ["x", "x", "y"],          # partial -> 0.5
    }
    result = find_inconsistent_puzzles(puzzle_answers, threshold=0.3)
    assert "p1" not in result
    assert "p2" in result
    assert "p3" in result


# ═══════════════════════════════════════════════════════════════════════════════
# I/O: load_traces and write_curated_csv
# ═══════════════════════════════════════════════════════════════════════════════


def test_load_traces_jsonl():
    """Load traces from a JSONL file."""
    with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False, encoding="utf-8") as f:
        f.write(json.dumps({"id": "1", "prompt": "p1", "answer": "a1"}) + "\n")
        f.write(json.dumps({"id": "2", "prompt": "p2", "answer": "a2"}) + "\n")
        tmp_path = f.name
    try:
        traces = load_traces(tmp_path)
        assert len(traces) == 2
        assert traces[0]["id"] == "1"
        assert traces[1]["prompt"] == "p2"
    finally:
        os.unlink(tmp_path)


def test_load_traces_csv():
    """Load traces from a CSV file."""
    with tempfile.NamedTemporaryFile(mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        writer.writerow(["1", "p1", "a1"])
        writer.writerow(["2", "p2", "a2"])
        tmp_path = f.name
    try:
        traces = load_traces(tmp_path)
        assert len(traces) == 2
        assert traces[0]["id"] == "1"
    finally:
        os.unlink(tmp_path)


def test_write_curated_csv_columns():
    """Output CSV should have the required columns."""
    traces = [
        {
            "id": "t1",
            "prompt": "puzzle prompt",
            "answer": "42",
            "chain_of_thought": "step 1 -> step 2",
            "sbe_quality": 0.75,
            "weight": 0.123456,
        }
    ]
    with tempfile.NamedTemporaryFile(mode="w", suffix=".csv", delete=False, newline="", encoding="utf-8") as f:
        tmp_path = f.name
    try:
        write_curated_csv(traces, tmp_path)
        with open(tmp_path, "r", encoding="utf-8") as f:
            reader = csv.DictReader(f)
            rows = list(reader)
        assert len(rows) == 1
        expected_cols = {"id", "prompt", "answer", "chain_of_thought", "sbe_quality", "weight"}
        assert set(reader.fieldnames) == expected_cols
        assert rows[0]["id"] == "t1"
        assert rows[0]["answer"] == "42"
        assert float(rows[0]["sbe_quality"]) == 0.75
    finally:
        os.unlink(tmp_path)


def test_write_curated_csv_roundtrip():
    """Write then load should preserve data."""
    traces = [
        {
            "id": "rt1",
            "prompt": "test prompt",
            "answer": "7",
            "chain_of_thought": "reasoning",
            "sbe_quality": 0.5,
            "weight": 0.333333,
        }
    ]
    with tempfile.NamedTemporaryFile(suffix=".csv", delete=False) as f:
        tmp_path = f.name
    try:
        write_curated_csv(traces, tmp_path)
        loaded = load_traces(tmp_path)
        assert len(loaded) == 1
        assert loaded[0]["id"] == "rt1"
        assert loaded[0]["answer"] == "7"
    finally:
        os.unlink(tmp_path)


# ═══════════════════════════════════════════════════════════════════════════════
# Runner
# ═══════════════════════════════════════════════════════════════════════════════


def _run_all_tests():
    """Discover and run all test_ functions in this module."""
    import inspect

    module = sys.modules[__name__]
    tests = [
        (name, obj)
        for name, obj in inspect.getmembers(module, inspect.isfunction)
        if name.startswith("test_")
    ]

    passed = 0
    failed = 0
    errors = []

    for name, fn in sorted(tests):
        try:
            fn()
            passed += 1
            print(f"  PASS: {name}")
        except Exception as e:
            failed += 1
            errors.append((name, e))
            print(f"  FAIL: {name}: {e}")

    print(f"\n{'=' * 60}")
    print(f"  Results: {passed} passed, {failed} failed, {passed + failed} total")
    print(f"{'=' * 60}")

    if errors:
        print("\nFailed tests:")
        for name, e in errors:
            print(f"  {name}: {e}")
        sys.exit(1)
    else:
        print("\nPASS: All tests passed.")


if __name__ == "__main__":
    _run_all_tests()
