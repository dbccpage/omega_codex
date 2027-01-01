#!/usr/bin/env python3
"""Tests for hallucination_miner.py — Sprint 320-005."""

import csv
import json
import tempfile
from pathlib import Path

import pytest

from hallucination_miner import (
    classify_trap_type,
    epistemic_filter,
    extract_poison_phrases,
    mine_hallucination_patterns,
    TRAP_TAXONOMY,
    SEVERITY_WEIGHTS,
)


def make_trace(
    content: str = "",
    failure_patterns: list | None = None,
    poison_phrases: list | None = None,
    sbe_score: float = 0.5,
    domain: str = "test",
) -> dict:
    """Build a minimal UGT trace dict."""
    return {
        "morphism_id": "test_morph",
        "problem_id": "test_prob",
        "canonical_content": content,
        "failure_patterns": failure_patterns or [],
        "poison_phrases": poison_phrases or [],
        "outcome": {"sbe_score": sbe_score, "verdict": "Falsified"},
        "signature": {"domain": domain, "operation": "test", "tier": 1},
        "geometry": {"prompt_class": "reasoning"},
    }


class TestClassifyTrapType:
    def test_hidden_assumption(self):
        traps = classify_trap_type("We assume that x > 0 for simplicity")
        assert "HiddenBoundaryCondition" in traps

    def test_elegant_nonsense(self):
        traps = classify_trap_type("Obviously, the result follows trivially")
        assert "ElegantNonsense" in traps

    def test_no_traps_clean_text(self):
        traps = classify_trap_type("The integral evaluates to 42.")
        assert len(traps) == 0

    def test_circular_definition(self):
        traps = classify_trap_type("Therefore X is true, and therefore Y follows.")
        assert "CircularDefinition" in traps

    def test_phantom_reference(self):
        traps = classify_trap_type("As shown in ref [17], the theorem holds.")
        assert "PhantomReference" in traps


class TestMinePatterns:
    def test_known_hallucination_trace(self):
        traces = [
            make_trace(
                content="Obviously the result is trivially true",
                failure_patterns=["ElegantNonsense"],
                poison_phrases=["trivially true"],
            ),
        ]
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as f:
            for t in traces:
                f.write(json.dumps(t) + "\n")
            f.flush()
            result = mine_hallucination_patterns(Path(f.name))

        assert result["total_traces"] == 1
        assert result["total_hallucinations"] == 1
        assert any(p["trap_type"] == "ElegantNonsense" for p in result["patterns"])

    def test_frequency_counts_match(self):
        traces = [
            make_trace(failure_patterns=["ElegantNonsense"]),
            make_trace(failure_patterns=["ElegantNonsense"]),
            make_trace(failure_patterns=["SignError"]),
        ]
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as f:
            for t in traces:
                f.write(json.dumps(t) + "\n")
            f.flush()
            result = mine_hallucination_patterns(Path(f.name))

        en_pattern = [p for p in result["patterns"] if p["trap_type"] == "ElegantNonsense"]
        assert len(en_pattern) == 1
        assert en_pattern[0]["frequency"] == 2

    def test_csv_output_columns(self):
        traces = [make_trace(failure_patterns=["ElegantNonsense"])]
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as inp:
            for t in traces:
                inp.write(json.dumps(t) + "\n")
            inp.flush()
            with tempfile.NamedTemporaryFile(mode="w", suffix=".csv", delete=False) as csvf:
                mine_hallucination_patterns(
                    Path(inp.name), csv_output=Path(csvf.name)
                )
                csvf.flush()
                with open(csvf.name, "r") as rf:
                    reader = csv.DictReader(rf)
                    rows = list(reader)
                    assert len(rows) > 0
                    assert set(reader.fieldnames) == {
                        "trap_type", "frequency", "example_phrase",
                        "severity", "puzzle_type_correlation",
                    }

    def test_jsonl_training_pairs(self):
        traces = [
            make_trace(
                content="Obviously this is trivially true",
                failure_patterns=["ElegantNonsense"],
            ),
        ]
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as inp:
            for t in traces:
                inp.write(json.dumps(t) + "\n")
            inp.flush()
            with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as out:
                mine_hallucination_patterns(
                    Path(inp.name), jsonl_output=Path(out.name)
                )
                with open(out.name, "r") as rf:
                    lines = [json.loads(l) for l in rf if l.strip()]
                    assert len(lines) > 0
                    assert "prompt" in lines[0]
                    assert "response" in lines[0]

    def test_empty_input(self):
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as f:
            f.write("")
            f.flush()
            result = mine_hallucination_patterns(Path(f.name))
        assert result["total_traces"] == 0
        assert result["total_hallucinations"] == 0
        assert result["patterns"] == []
        assert result["training_pairs"] == 0


class TestEpistemicFilter:
    def test_filters_low_sbe_with_traps(self):
        traces = [
            make_trace(
                content="Obviously wrong",
                failure_patterns=["ElegantNonsense"],
                sbe_score=0.1,
            ),
            make_trace(content="Clean trace", sbe_score=0.8),
        ]
        filtered = epistemic_filter(traces, min_sbe=0.3)
        assert len(filtered) == 1
        assert filtered[0]["canonical_content"] == "Clean trace"

    def test_passes_clean_low_sbe(self):
        traces = [make_trace(content="Clean but low sbe", sbe_score=0.1)]
        filtered = epistemic_filter(traces, min_sbe=0.3)
        assert len(filtered) == 1  # No traps detected, so it passes


class TestSeverityOrdering:
    def test_severity_ordering(self):
        assert SEVERITY_WEIGHTS["ElegantNonsense"] > SEVERITY_WEIGHTS["HiddenBoundaryCondition"]
        assert SEVERITY_WEIGHTS["PhantomReference"] >= SEVERITY_WEIGHTS["ElegantNonsense"]

    def test_sorted_by_severity(self):
        traces = [
            make_trace(failure_patterns=["HiddenBoundaryCondition"]),
            make_trace(failure_patterns=["ElegantNonsense"]),
        ]
        with tempfile.NamedTemporaryFile(mode="w", suffix=".jsonl", delete=False) as f:
            for t in traces:
                f.write(json.dumps(t) + "\n")
            f.flush()
            result = mine_hallucination_patterns(Path(f.name))
        if len(result["patterns"]) >= 2:
            assert result["patterns"][0]["severity"] >= result["patterns"][1]["severity"]
