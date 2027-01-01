#!/usr/bin/env python3
"""Tests for omr_loader.py -- OpenMathReasoning data loader.

Unit tests use synthetic data (no pyarrow dependency).
Integration tests read real parquet shards (require pyarrow/pandas).
"""

import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))

from omr_loader import (
    _count_reasoning_steps,
    _make_trace_id,
    convert_row,
    get_schema,
    load_omr_traces,
    load_shard,
)

# ---------------------------------------------------------------------------
# Required output format (must match kaggle_inference.py trace dict)
# ---------------------------------------------------------------------------

REQUIRED_FIELDS = {"id", "prompt", "answer", "chain_of_thought"}


# ---------------------------------------------------------------------------
# Unit tests: convert_row
# ---------------------------------------------------------------------------


def test_convert_row_standard_columns():
    """Row with standard OMR columns converts correctly."""
    row = {
        "problem": "What is 2+2?",
        "generated_solution": "Step 1: Add 2 and 2.\nThe answer is 4.",
        "expected_answer": "4",
    }
    trace = convert_row(row, index=0)
    assert trace is not None
    assert set(trace.keys()) == REQUIRED_FIELDS
    assert trace["prompt"] == "What is 2+2?"
    assert trace["answer"] == "4"
    assert "Step 1" in trace["chain_of_thought"]
    assert trace["id"].startswith("omr_")


def test_convert_row_alternative_columns():
    """Row with alternative column names (question/solution/answer) works."""
    row = {
        "question": "Solve x^2 = 9",
        "solution": "Step 1: Take square root.\nStep 2: x = 3 or x = -3.",
        "answer": "3",
    }
    trace = convert_row(row, index=5)
    assert trace is not None
    assert trace["prompt"] == "Solve x^2 = 9"
    assert trace["answer"] == "3"
    assert "square root" in trace["chain_of_thought"]


def test_convert_row_missing_problem_returns_none():
    """Row with no problem/question field returns None."""
    row = {
        "generated_solution": "Some solution",
        "expected_answer": "42",
    }
    trace = convert_row(row, index=0)
    assert trace is None


def test_convert_row_missing_answer_returns_empty_string():
    """Missing answer field results in empty string, not None."""
    row = {
        "problem": "What is pi?",
        "generated_solution": "Pi is approximately 3.14159",
    }
    trace = convert_row(row, index=0)
    assert trace is not None
    assert trace["answer"] == ""


def test_convert_row_output_format_matches_kaggle():
    """Output has exactly the 4 required fields, all strings."""
    row = {
        "problem": "Calculate 3! (factorial)",
        "generated_solution": "3! = 3 * 2 * 1 = 6",
        "expected_answer": "6",
    }
    trace = convert_row(row, index=0)
    assert set(trace.keys()) == REQUIRED_FIELDS
    for key in REQUIRED_FIELDS:
        assert isinstance(trace[key], str), f"{key} should be str, got {type(trace[key])}"


# ---------------------------------------------------------------------------
# Unit tests: _count_reasoning_steps
# ---------------------------------------------------------------------------


def test_count_steps_numbered():
    """Numbered steps (1., 2., 3.) are counted."""
    text = "1. First step\n2. Second step\n3. Third step"
    assert _count_reasoning_steps(text) == 3


def test_count_steps_named():
    """'Step N:' patterns are counted."""
    text = "Step 1: Identify the pattern.\nStep 2: Apply the rule.\nStep 3: Verify."
    assert _count_reasoning_steps(text) == 3


def test_count_steps_with_conclusion():
    """Conclusion markers (Therefore, Thus) are counted."""
    text = "1. Observe the data.\n2. Find pattern.\nTherefore, the answer is 42."
    assert _count_reasoning_steps(text) == 3


def test_count_steps_empty_string():
    """Empty string has 0 steps."""
    assert _count_reasoning_steps("") == 0


def test_count_steps_no_structure():
    """Plain text without step markers has 0 steps."""
    text = "The answer is clearly 42 because of basic arithmetic."
    assert _count_reasoning_steps(text) == 0


# ---------------------------------------------------------------------------
# Unit tests: _make_trace_id
# ---------------------------------------------------------------------------


def test_trace_id_format():
    """Trace ID has expected format: omr_{hash}_{index}."""
    tid = _make_trace_id("What is 2+2?", 0)
    assert tid.startswith("omr_")
    parts = tid.split("_")
    assert len(parts) == 3
    assert parts[0] == "omr"
    assert len(parts[1]) == 8  # 8-char hex hash
    assert parts[2] == "0"


def test_trace_id_deterministic():
    """Same input produces same ID."""
    id1 = _make_trace_id("What is 2+2?", 0)
    id2 = _make_trace_id("What is 2+2?", 0)
    assert id1 == id2


def test_trace_id_different_problems():
    """Different problems produce different IDs."""
    id1 = _make_trace_id("What is 2+2?", 0)
    id2 = _make_trace_id("What is 3+3?", 0)
    assert id1 != id2


# ---------------------------------------------------------------------------
# Synthetic fixture tests: parquet I/O via committed fixture
# ---------------------------------------------------------------------------

FIXTURE_PATH = os.path.join(
    os.path.dirname(__file__), "test_fixtures", "omr_sample.parquet"
)

OMR_SCHEMA = [
    "problem",
    "inference_mode",
    "problem_type",
    "expected_answer",
    "used_in_kaggle",
    "generation_model",
    "pass_rate_72b_tir",
    "generated_solution",
    "problem_source",
]


def test_fixture_load_shard_reads_all_rows():
    """load_shard reads the synthetic fixture and returns exactly 5 traces."""
    traces = load_shard(FIXTURE_PATH, min_steps=0)
    assert len(traces) == 5
    for trace in traces:
        assert set(trace.keys()) == REQUIRED_FIELDS
        assert isinstance(trace["id"], str)
        assert isinstance(trace["prompt"], str)
        assert isinstance(trace["answer"], str)
        assert isinstance(trace["chain_of_thought"], str)
        assert len(trace["prompt"]) > 0


def test_fixture_schema_matches_real_omr():
    """Synthetic fixture has the exact 9-column OMR schema."""
    columns = get_schema(FIXTURE_PATH)
    assert columns == OMR_SCHEMA


def test_fixture_min_steps_filter():
    """min_steps=3 returns exactly 2 rows (3-step and 6-step traces)."""
    filtered = load_shard(FIXTURE_PATH, min_steps=3)
    assert len(filtered) == 2
    # Verify each surviving trace has >= 3 steps
    for trace in filtered:
        step_count = _count_reasoning_steps(trace["chain_of_thought"])
        assert step_count >= 3
    # Verify specific content: the derivative problem and the induction proof
    prompts = {t["prompt"] for t in filtered}
    assert "Find the derivative of f(x) = x^3 + 2x^2 - 5x + 1" in prompts
    assert "Prove that the sum of the first n odd numbers equals n^2." in prompts


def test_fixture_convert_row_maps_columns():
    """convert_row correctly maps OMR columns to kaggle_inference format."""
    traces = load_shard(FIXTURE_PATH, min_steps=0)
    # First row: "What is 7 + 5?" -> prompt, "12" -> answer
    first = traces[0]
    assert first["prompt"] == "What is 7 + 5?"
    assert first["answer"] == "12"
    assert "The answer is 12." in first["chain_of_thought"]
    assert first["id"].startswith("omr_")


def test_fixture_output_fields_are_strings():
    """All output field values are strings, not bytes or other types."""
    traces = load_shard(FIXTURE_PATH, min_steps=0)
    for trace in traces:
        for field in REQUIRED_FIELDS:
            assert isinstance(trace[field], str), (
                f"Field '{field}' is {type(trace[field])}, expected str"
            )


# ---------------------------------------------------------------------------
# Integration test: load from real parquet shard
# ---------------------------------------------------------------------------

OMR_DATA_DIR = os.path.join(
    os.path.dirname(__file__), "..", "OpenMathReasoning", "data"
)
FIRST_SHARD = os.path.join(OMR_DATA_DIR, "cot-00000-of-00144.parquet")


def _has_parquet_support():
    """Check if pyarrow or pandas with parquet support is available."""
    try:
        import pyarrow
        return True
    except ImportError:
        pass
    try:
        import pandas
        return True
    except ImportError:
        return False


def test_load_shard_real_data():
    """Integration: load first real shard and verify output format."""
    if not os.path.exists(FIRST_SHARD):
        return  # Skip if data not available
    if not _has_parquet_support():
        return  # Skip if no parquet reader

    traces = load_shard(FIRST_SHARD, min_steps=0)
    assert len(traces) > 0

    # Every trace has required fields
    for trace in traces[:10]:
        assert set(trace.keys()) == REQUIRED_FIELDS
        assert isinstance(trace["id"], str)
        assert isinstance(trace["prompt"], str)
        assert isinstance(trace["answer"], str)
        assert isinstance(trace["chain_of_thought"], str)
        assert len(trace["id"]) > 0
        assert len(trace["prompt"]) > 0


def test_load_shard_with_min_steps_filter():
    """Integration: min_steps filter reduces trace count."""
    if not os.path.exists(FIRST_SHARD):
        return
    if not _has_parquet_support():
        return

    all_traces = load_shard(FIRST_SHARD, min_steps=0)
    filtered = load_shard(FIRST_SHARD, min_steps=3)

    # Filtering should reduce count (or at least not increase it)
    assert len(filtered) <= len(all_traces)
    # With min_steps=3, every trace should have enough reasoning
    for trace in filtered[:10]:
        step_count = _count_reasoning_steps(trace["chain_of_thought"])
        assert step_count >= 3


def test_load_omr_traces_single_shard():
    """Integration: load_omr_traces with max_shards=1 works."""
    if not os.path.exists(FIRST_SHARD):
        return
    if not _has_parquet_support():
        return

    traces = load_omr_traces(OMR_DATA_DIR, min_steps=0, max_shards=1)
    assert len(traces) > 0

    # Verify output format
    trace = traces[0]
    assert set(trace.keys()) == REQUIRED_FIELDS


def test_load_omr_traces_missing_dir():
    """FileNotFoundError raised for nonexistent directory."""
    try:
        load_omr_traces("/nonexistent/path/to/data/", min_steps=0)
        assert False, "Should have raised FileNotFoundError"
    except FileNotFoundError as e:
        assert "No parquet files" in str(e)


if __name__ == "__main__":
    import pytest
    sys.exit(pytest.main([__file__, "-v"]))
