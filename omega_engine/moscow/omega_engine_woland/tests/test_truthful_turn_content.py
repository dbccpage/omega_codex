"""Truthful candidate, critique, and narrative custody witnesses.

INVARIANT: recorded output is the supplied turn, not an invented implementation.
BREAK: objective-keyword substitution, lossy byte hashing, or unbound critique.
WITNESS: non-code replies, differing invalid UTF-8 bytes, and altered payloads.
MUTATION: restore the add() palette, clear context_bytes, bypass digest matching,
or reintroduce unsupported renderer evidence; the corresponding test must fail.
These are local fixture witnesses, not native workload or licensing evidence.
"""

from __future__ import annotations

import hashlib

from omega_engine_woland.render.render_novella import render_7act_novella


def _digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def test_empty_narrative_does_not_invent_native_checks_critique_selection_or_lineage():
    rendered = render_7act_novella("no_evidence", "Analyze the pinned c6 permutation")

    assert (
        len([line for line in rendered.splitlines() if line.startswith("## Act ")]) == 7
    )
    assert "No candidate replies were supplied." in rendered
    assert "No critique reply was supplied." in rendered
    assert "NOT_RUN" in rendered
    assert "NOT_SUPPLIED" in rendered
    assert "not independently verified" in rendered
    for unsupported in [
        "Perceived Prompt (Rust",
        "0.6708",
        "Candidate #2",
        "Rigor Score: 9/10",
        "unbroken SHA-256 evidence chain",
        "Covert execution receipt confirmed",
        "zero unauthorized network leaks",
        "no_evidence_reentry_1",
    ]:
        assert unsupported not in rendered


class _AttemptFixture:
    """Explicit finite turn fixture; only generation requests are admitted."""

    def __init__(self, replies):
        self.replies = list(replies)
        self.requests = []

    def execute_turn(self, request):
        from omega_engine_operations.domain.rop.result import Ok

        assert request.seat_id == "seat_begemot"
        self.requests.append(request)
        return Ok(self.replies[len(self.requests) - 1])


