from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.cas_land_license import (
    CasHeadDriftError,
    CasLicenseExpiredError,
    issue_cas_land_license,
    validate_cas_land_license,
)


def test_cas_land_license_validation_success() -> None:
    license_obj = issue_cas_land_license(
        candidate_id="cand_001",
        expected_head_sha="commit_main_123",
        current_epoch=1000.0,
        ttl_seconds=120.0,
        nonce="nonce_abc",
    )
    assert validate_cas_land_license(license_obj, observed_head_sha="commit_main_123", current_epoch=1050.0) is True


def test_cas_land_license_head_drift_refuses() -> None:
    license_obj = issue_cas_land_license(
        candidate_id="cand_001",
        expected_head_sha="commit_main_123",
        current_epoch=1000.0,
        ttl_seconds=120.0,
    )
    with pytest.raises(CasHeadDriftError, match="expected main HEAD 'commit_main_123', but observed 'commit_main_456'"):
        validate_cas_land_license(license_obj, observed_head_sha="commit_main_456", current_epoch=1050.0)


def test_cas_land_license_expired_refuses() -> None:
    license_obj = issue_cas_land_license(
        candidate_id="cand_001",
        expected_head_sha="commit_main_123",
        current_epoch=1000.0,
        ttl_seconds=60.0,
    )
    with pytest.raises(CasLicenseExpiredError, match="expired at epoch 1060.0"):
        validate_cas_land_license(license_obj, observed_head_sha="commit_main_123", current_epoch=1070.0)
