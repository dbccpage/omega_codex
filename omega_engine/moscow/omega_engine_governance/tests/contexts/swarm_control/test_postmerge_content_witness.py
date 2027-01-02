from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.postmerge_content_witness import (
    PostmergeMismatchError,
    create_postmerge_content_witness,
)


def test_create_postmerge_content_witness_success() -> None:
    expected = {"domain/foo.py": "blob_hash_1", "domain/bar.py": "blob_hash_2"}
    observed = {"domain/foo.py": "blob_hash_1", "domain/bar.py": "blob_hash_2"}

    witness = create_postmerge_content_witness(
        candidate_id="cand_1",
        landed_main_head="commit_landed_tip",
        expected_path_blobs=expected,
        observed_path_blobs=observed,
    )
    assert witness.is_verified is True
    assert len(witness.witness_digest) == 64
    assert witness.witness_id.startswith("witness:")


def test_create_postmerge_content_witness_mismatch_refuses() -> None:
    expected = {"domain/foo.py": "blob_hash_1"}
    observed = {"domain/foo.py": "blob_hash_MUTATED"}

    with pytest.raises(PostmergeMismatchError, match="expected blob_hash_1, got blob_hash_MUTATED"):
        create_postmerge_content_witness(
            candidate_id="cand_1",
            landed_main_head="commit_landed_tip",
            expected_path_blobs=expected,
            observed_path_blobs=observed,
        )
