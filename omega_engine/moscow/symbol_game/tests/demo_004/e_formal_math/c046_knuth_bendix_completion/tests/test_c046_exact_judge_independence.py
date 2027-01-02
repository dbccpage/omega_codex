"""Checker one must decide without importing the proposer or checker two."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_pfp.tests.demo_004.e_formal_math.c046_knuth_bendix_completion.judge_packet.checkers.exact_checker import (
    check_exact,
)

WITNESSES = (
    (
        {"case_id": "completion", "task": "COMPLETE", "equations": [["f(x)", "x"]]},
        {
            "case_id": "completion",
            "status": "SOLVED",
            "converged": True,
            "rules_count": 1,
            "rules": [{"lhs": "f(x)", "rhs": "x"}],
            "joinability_certificates_count": 0,
        },
        {
            "case_id": "completion",
            "status": "SOLVED",
            "converged": True,
            "rules_count": 1,
            "rules": [{"lhs": "f(x)", "rhs": "a"}],
            "joinability_certificates_count": 0,
        },
    ),
    (
        {
            "case_id": "confluence",
            "task": "CHECK_CONFLUENCE",
            "rules": [["f(x)", "a"], ["f(x)", "b"]],
        },
        {"case_id": "confluence", "status": "SOLVED", "is_confluent": False},
        {"case_id": "confluence", "status": "SOLVED", "is_confluent": True},
    ),
    (
        {"case_id": "reduction", "task": "REDUCE", "term": "f(f(a))", "rules": [["f(x)", "x"]]},
        {"case_id": "reduction", "status": "SOLVED", "term": "f(f(a))", "normal_form": "a"},
        {"case_id": "reduction", "status": "SOLVED", "term": "f(f(a))", "normal_form": "b"},
    ),
)


@pytest.mark.parametrize("case,valid,invalid", WITNESSES)
def test_all_tasks_accept_valid_and_reject_false_certificates(case, valid, invalid):
    assert check_exact(case, valid)[0] is True
    assert check_exact(case, invalid)[0] is False


def test_judge_one_imports_and_decides_without_either_other_implementation():
    root = next(
        parent
        for parent in Path(__file__).resolve().parents
        if (parent / "omega_engine_pfp/domain").is_dir()
    )
    script = """
import builtins
import json
import sys

original_import = builtins.__import__
def isolated_import(name, *args, **kwargs):
    if {'reference_solver', 'independent_checker'} & set(name.split('.')):
        raise ImportError('other implementation forbidden')
    return original_import(name, *args, **kwargs)
builtins.__import__ = isolated_import
from omega_engine_pfp.tests.demo_004.e_formal_math.c046_knuth_bendix_completion.judge_packet.checkers.exact_checker import check_exact
for case, valid, invalid in json.load(sys.stdin):
    assert check_exact(case, valid)[0] is True
    assert check_exact(case, invalid)[0] is False
assert not any({'reference_solver', 'independent_checker'} & set(name.split('.'))
               for name in sys.modules)
print('all three tasks decided independently')
"""
    result = subprocess.run(
        [sys.executable, "-B", "-c", script],
        cwd=root,
        input=json.dumps(WITNESSES),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=20,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.strip() == "all three tasks decided independently"


@pytest.mark.parametrize("claim", [0, 1, None, "true"])
def test_confluence_requires_actual_boolean(claim):
    case = {"case_id": "strict", "task": "CHECK_CONFLUENCE", "rules": []}
    assert (
        check_exact(case, {"case_id": "strict", "status": "SOLVED", "is_confluent": claim})[0]
        is False
    )


def test_reduction_binds_the_echoed_term_to_the_case():
    case, valid, _ = WITNESSES[2]
    assert check_exact(case, {**valid, "term": "different(a)"})[0] is False


@pytest.mark.parametrize("rules", [None, [1], [["f(x)"]], [{"lhs": "f(x)"}], [[1, "a"]]])
def test_malformed_rules_refuse_instead_of_crashing(rules):
    case = {"case_id": "malformed", "task": "REDUCE", "term": "a", "rules": rules}
    answer = {"case_id": "malformed", "status": "SOLVED", "term": "a", "normal_form": "a"}
    assert check_exact(case, answer)[0] is False


def test_nonterminating_reduction_exhausts_existing_ceiling_without_acceptance():
    case = {
        "case_id": "loop",
        "task": "REDUCE",
        "term": "f(a)",
        "rules": [["f(x)", "g(x)"], ["g(x)", "f(x)"]],
    }
    answer = {"case_id": "loop", "status": "SOLVED", "term": "f(a)", "normal_form": "a"}
    ok, reason = check_exact(case, answer)
    assert ok is False
    assert "budget exhausted" in reason
