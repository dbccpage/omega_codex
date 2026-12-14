"""Unit tests for self_judge_admission.py (STORY-034-003).

AuthorityEffect: None.
"""

from omega_engine_operations.domain.cicd.self_judge_admission import (
    detect_self_judge_admission,
)


def test_detect_self_judge_admission_clean():
    mutated = ["omega_engine_operations/domain/codebase_dag_builder.py"]
    is_self_judge, code = detect_self_judge_admission(mutated)
    assert is_self_judge is False
    assert code == "CLEAN"


def test_detect_self_judge_admission_hit():
    mutated = [
        "omega_engine_operations/domain/codebase_dag_builder.py",
        "omega_engine_operations/domain/packet_gate.py",
    ]
    is_self_judge, code = detect_self_judge_admission(mutated)
    assert is_self_judge is True
    assert "SELF_JUDGE_DETECTED" in code
    assert "packet_gate.py" in code
