from __future__ import annotations

from omega_engine_governance.domain.swarm_control.nonforce_disposal import (
    can_dispose,
)
from omega_engine_governance.domain.swarm_control.cherry_receipt import (
    CherryReceipt,
)

def _receipt(
    *,
    lines: list[str],
    candidate: str = "c" * 40,
    main: str = "m" * 40,
    exit_status: int = 0,
    argv: tuple[str, ...] | None = None,
) -> CherryReceipt:
    if argv is None:
        argv = ("git", "cherry", main, candidate)
    return CherryReceipt(
        exit_status=exit_status,
        argv=argv,
        stdout_lines=tuple(lines),
        candidate_sha=candidate,
        main_sha=main,
    )

def test_neither_proof_blocked():
    d = can_dispose(
        is_ancestor_of_main=False,
        cherry_receipt=_receipt(lines=[f"+ {'a' * 40} unique commit"]),
    )
    assert d.may_dispose is False
    assert d.residual == "DISPOSAL_BLOCKED"
    assert d.used_force is False

def test_patch_eq_may_dispose():
    d = can_dispose(
        is_ancestor_of_main=False,
        cherry_receipt=_receipt(lines=[f"- {'b' * 40} equiv"]),
    )
    assert d.may_dispose is True
    assert d.proof == "patch_equivalence"

def test_force_not_on_happy_path():
    d = can_dispose(is_ancestor_of_main=True, cherry_receipt=None)
    assert d.used_force is False

def test_empty_cherry_does_not_authorize():
    """P1: empty disposal evidence must not authorize deletion."""
    d = can_dispose(is_ancestor_of_main=False, cherry_receipt=None)
    assert d.may_dispose is False
    assert d.residual == "DISPOSAL_BLOCKED_NO_EVIDENCE"
    assert d.used_force is False

def test_arbitrary_text_does_not_authorize():
    """P1: cherry_lines=['not git cherry evidence'] must fail closed."""
    d = can_dispose(
        is_ancestor_of_main=False,
        cherry_lines=["not git cherry evidence"],
    )
    assert d.may_dispose is False
    assert d.residual == "DISPOSAL_BLOCKED_UNTYPED_LINES"

def test_malformed_receipt_stdout_blocked():
    d = can_dispose(
        is_ancestor_of_main=False,
        cherry_receipt=_receipt(lines=["not git cherry evidence"]),
    )
    assert d.may_dispose is False
    assert d.residual == "CHERRY_MALFORMED_LINE"

def test_argv_sha_mismatch_blocked():
    main, cand = "m" * 40, "c" * 40
    d = can_dispose(
        is_ancestor_of_main=False,
        cherry_receipt=CherryReceipt(
            exit_status=0,
            argv=("git", "cherry", "wrong" * 8, cand),
            stdout_lines=(f"- {cand} ok",),
            candidate_sha=cand,
            main_sha=main,
        ),
    )
    assert d.may_dispose is False
    assert d.residual == "CHERRY_ARGV_SHA_MISMATCH"
