"""The research-paper normal form refuses dangling ids and empty digests."""

from __future__ import annotations

from pathlib import Path

import pytest
import yaml
from pydantic import ValidationError

from omega_engine_atlas.coda_atlas._kits.nf_research_paper import (
    ResearchPaperNormalForm,
    VerificationLevel,
)

SPECIMEN = Path(__file__).with_name("nf.research.paper.yaml")


def test_specimen_is_unverified_and_hashed() -> None:
    paper = ResearchPaperNormalForm.from_yaml(SPECIMEN.read_text(encoding="utf-8"))
    claim = paper.claims[0]
    assert claim.status == "UNVERIFIED"
    assert claim.verification_level is VerificationLevel.F0_UNVERIFIED
    assert claim.python_test_target is None
    assert claim.lean4_theorem_target is None
    known = {node.uuid for node in paper.formulas}
    assert known
    for section in paper.sections:
        assert set(section.formula_uuids) <= known


def test_dangling_uuid_empty_digest_and_bare_verified_claim_fail() -> None:
    text = SPECIMEN.read_text(encoding="utf-8")

    dangling = yaml.safe_load(text)
    dangling["sections"][1]["formula_uuids"] = ["f0000000-0000-0000-0000-000000000002"]
    with pytest.raises(ValidationError):
        ResearchPaperNormalForm.model_validate(dangling)

    empty = yaml.safe_load(text)
    empty["formulas"][0]["sha256"] = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    with pytest.raises(ValidationError):
        ResearchPaperNormalForm.model_validate(empty)

    bare = yaml.safe_load(text)
    bare["claims"][0]["status"] = "VERIFIED"
    bare["claims"][0]["verification_level"] = "F3_mechanically_verified"
    bare["claims"][0]["python_test_target"] = None
    bare["claims"][0]["lean4_theorem_target"] = None
    with pytest.raises(ValidationError):
        ResearchPaperNormalForm.model_validate(bare)
