"""Regression checks for Target C3 evidence refusal. AuthorityEffect: None."""

import json

import pytest

from omega_engine_woland.use_cases import mub6_target_c3_run as runner


def test_arbitrary_digest_cannot_mint_acceptance():
    with pytest.raises(runner.Mub6CheckerUnavailable, match="MUB6_C3_CHECKER_UNAVAILABLE"):
        runner.generate_checker_receipt_bytes("sha256:" + "f" * 64)


def test_unverified_run_preserves_existing_output_and_never_dispatches(tmp_path, monkeypatch):
    run_dir = tmp_path / "runs" / runner.TASK_KEY
    run_dir.mkdir(parents=True)
    original = run_dir / "original-receipt.json"
    original.write_bytes(b"preserve prior evidence")

    def forbid_dispatch(*args, **kwargs):
        raise AssertionError("unverified candidate reached the provider")

    monkeypatch.setattr("omega_engine_woland.infrastructure.providers.adapters.model_backends.OpenRouterBackend", forbid_dispatch)
    with pytest.raises(runner.Mub6CheckerUnavailable):
        runner.execute_mub6_target_c3_run(output_root=tmp_path)
    assert original.read_bytes() == b"preserve prior evidence"
    assert list(run_dir.iterdir()) == [original]


def test_unverified_run_does_not_create_output(tmp_path):
    absent = tmp_path / "new-root"
    with pytest.raises(runner.Mub6CheckerUnavailable):
        runner.execute_mub6_target_c3_run(output_root=absent)
    assert not absent.exists()


def test_candidate_and_narrative_keep_classification_open():
    candidate = json.loads(runner.generate_candidate_payload())
    assert candidate["premise_g1_discharged"] is False
    assert candidate["claim_status"] == "UNVERIFIED_CANDIDATE"
    narrative = runner.build_novella_markdown()
    assert "Classification remains open" in narrative
    assert "PASS_TO_MASTER" not in narrative
