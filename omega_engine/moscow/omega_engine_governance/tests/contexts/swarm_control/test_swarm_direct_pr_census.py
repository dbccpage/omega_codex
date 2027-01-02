"""STORY-030-001: direct repository census."""

from __future__ import annotations

from omega_engine_governance.domain.swarm_control.direct_pr_census import (
    census_open_pulls,
)
from omega_engine_governance.domain.swarm_control.census_source import (
    CensusSource,
)

def test_empty_open_list_zero_open_direct():
    result = census_open_pulls(
        "dbccpage/anomalon",
        direct_fetch=lambda _r: [],
        observation={"t": "1"},
    )
    assert result.source is CensusSource.DIRECT
    assert result.open_count == 0
    assert result.zero_open is True
    assert result.residual == "ZERO_OPEN"
    assert result.observation_binding["repository"] == "dbccpage/anomalon"

def test_malformed_payload_fails_closed():
    result = census_open_pulls(
        "dbccpage/anomalon",
        direct_fetch=lambda _r: [{"nope": 1}],
    )
    assert result.residual == "CENSUS_MALFORMED_PAYLOAD"
    assert result.open_count == -1
    assert result.zero_open is False

def test_search_only_cannot_claim_terminal_zero():
    result = census_open_pulls(
        "dbccpage/anomalon",
        search_fetch=lambda _r: [],
        prefer_search=True,
    )
    assert result.source is CensusSource.SEARCH
    assert result.residual == "DISCOVERY_ONLY_NOT_TERMINAL"
    assert result.zero_open is False

def test_api_failure_typed_residual_not_silent_empty():
    def boom(_r):
        raise RuntimeError("auth")

    result = census_open_pulls("dbccpage/anomalon", direct_fetch=boom)
    assert result.residual == "CENSUS_UNAVAILABLE:RuntimeError"
    assert result.open_count == -1
    assert result.zero_open is False

def test_open_prs_counted_exactly():
    result = census_open_pulls(
        "dbccpage/anomalon",
        direct_fetch=lambda _r: [{"number": 3}, {"number": 1}],
    )
    assert result.open_count == 2
    assert result.open_numbers == (1, 3)
    assert result.residual is None
