from __future__ import annotations

from omega_engine_governance.domain.swarm_control.authority_parser import (
    parse_active_stop,
)
from omega_engine_governance.domain.swarm_control.parse_disposition import (
    ParseDisposition,
)

def test_active_yes():
    r = parse_active_stop("Active: yes")
    assert r.disposition == ParseDisposition.ACTIVE

def test_stop():
    r = parse_active_stop("STOP: hold")
    assert r.disposition == ParseDisposition.STOP

def test_malformed():
    r = parse_active_stop("")
    assert r.residual == "MALFORMED_EMPTY"

def test_duplicate_active_conflict():
    r = parse_active_stop("Active: yes\nActive: no")
    assert r.residual == "AMBIGUOUS_DUPLICATE_ACTIVE"

def test_stop_precedence():
    r = parse_active_stop("Active: yes\nSTOP")
    assert r.disposition == ParseDisposition.STOP
