"""Targeted verification for the 8 concrete defect repairs across anti-skills, autopoiesis, and DDC."""

import copy
import hashlib
import json
from types import MappingProxyType
import pytest

from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from omega_engine.moscow.operads.domain.anti_skills.ast_checkers import (
    AntiSkillAstVisitor,
    scan_candidate_ast_for_anti_skills,
)
from omega_engine.moscow.operads.domain.autopoiesis.entities import (
    HarvestRecord,
    HarvestSnapshot,
    HarvestReceipt,
    compute_merkle_root_v1,
    compute_merkle_root_v2,
    compute_record_leaf_v2,
)
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    EvidenceSource,
    FileChange,
    LearningCandidate,
    LearningEpisodeV1,
    validate_candidate_path,
)
from omega_engine.moscow.operads.domain.autopoiesis.research import (
    IncumbentDecisionV1,
    EvaluationReceiptV1,
    CampaignProfileV1,
    ConfirmationIndependencePolicy,
    PHASE_CAPS,
)
from omega_engine.moscow.operads.domain.ddc_execution.ddc_step import (
    DdcRecord,
    verify_merkle_chain,
    verify_transition_merkle_chain,
    compute_transition_hash_v2,
    LEGACY_PAYLOAD_MERKLE_PROFILE,
    TRANSITION_MERKLE_PROFILE_V2,
)


# ---------------------------------------------------------------------------
# Defect 1: Harvest snapshot hash ambiguous framing & versioned Merkle profile
# ---------------------------------------------------------------------------

def test_defect_1_harvest_snapshot_framing_collision():
    c64 = "c" * 64
    d64 = "d" * 64

    # The exact collision sequence demonstrated by the user
    rec1 = [
        HarvestRecord(relative_path="0", sha256=c64, byte_size=1, file_type="py", metadata={"k": "v"}),
        HarvestRecord(relative_path="2a", sha256=d64, byte_size=3, file_type="py", metadata={"k": "v"}),
    ]
    rec2 = [
        HarvestRecord(relative_path="0", sha256=c64, byte_size=12, file_type="py", metadata={"k": "v"}),
        HarvestRecord(relative_path="a", sha256=d64, byte_size=3, file_type="py", metadata={"k": "v"}),
    ]

    # In v1 (unframed concatenation: path + sha256 + size), the two sequences collide
    root1_v1 = compute_merkle_root_v1(rec1)
    root2_v1 = compute_merkle_root_v1(rec2)
    assert root1_v1 == root2_v1, "Expected v1 concatenation collision to reproduce"

    # In v2 (length-prefixed framing and structured leaves), collision is eliminated
    root1_v2 = compute_merkle_root_v2(rec1)
    root2_v2 = compute_merkle_root_v2(rec2)
    assert root1_v2 != root2_v2, "v2 framing must eliminate the concatenation collision"

    # Snapshots default to v2 profile
    snap_v2 = HarvestSnapshot.create(snapshot_id="s_v2", source_name="src", records=rec1)
    assert snap_v2.merkle_profile == "v2"
    assert snap_v2.merkle_root == root1_v2

    # Snapshots can explicitly select legacy v1 profile for backward compatibility
    snap_v1 = HarvestSnapshot.create(snapshot_id="s_v1", source_name="src", records=rec1, merkle_profile="v1")
    assert snap_v1.merkle_profile == "v1"
    assert snap_v1.merkle_root == root1_v1


# ---------------------------------------------------------------------------
# Defect 2: Sealed records retain mutable state
# ---------------------------------------------------------------------------

def test_defect_2_sealed_records_immutability():
    # 1. HarvestRecord metadata deep immutability
    nested_list = ["item1", "item2"]
    nested_dict = {"tags": nested_list, "count": 42}
    rec = HarvestRecord(
        relative_path="foo.py",
        sha256="a" * 64,
        byte_size=10,
        file_type="py",
        metadata=nested_dict,
    )

    # Mutating the caller's list must NOT affect rec.metadata
    nested_list.append("item3")
    assert "item3" not in rec.metadata["tags"]
    assert rec.metadata["tags"] == ("item1", "item2")

    # Attempting to mutate rec.metadata directly must fail
    with pytest.raises(TypeError):
        rec.metadata["new_key"] = "forbidden"

    # 2. HarvestReceipt merkle_roots immutability
    roots_dict = {"source": "a" * 64}
    receipt = HarvestReceipt(
        receipt_id="rec_1",
        timestamp="2026-10-28T00:00:00Z",
        teamwork_files_preserved=1,
        antibodies_cataloged=0,
        skills_mined=0,
        antibodies_mined=0,
        cas_objects_written=1,
        merkle_roots=roots_dict,
    )
    roots_dict["tampered"] = "b" * 64
    assert "tampered" not in receipt.merkle_roots
    with pytest.raises(TypeError):
        receipt.merkle_roots["hack"] = "c" * 64

    # 3. LearningCandidate changes list detachment
    fc = FileChange(
        path="omega_engine/moscow/operads/rules/test.py",
        content="new content",
    )
    changes_list = [fc]
    cand = LearningCandidate(
        kind="RULE",
        artifact_id="omega_engine/moscow/operads/rules/test.py",
        lesson="test lesson",
        rationale="test rationale",
        changes=changes_list,
        evaluation_id="eval_1",
        motivating_case="case_1",
        source_hashes=("a" * 64,),
        trigger_terms=("trigger_term",),
    )
    original_id = cand.candidate_id

    # Mutating caller list does not alter cand.candidate_id or cand.changes
    fc2 = FileChange(
        path="omega_engine/moscow/operads/rules/test2.py",
        content="new content 2",
    )
    changes_list.append(fc2)
    assert cand.candidate_id == original_id
    assert len(cand.changes) == 1
    assert isinstance(cand.changes, tuple)


# ---------------------------------------------------------------------------
# Defect 3: DDC verification scope labeling and transition binding
# ---------------------------------------------------------------------------

def test_defect_3_ddc_merkle_scope_and_transition_binding():
    base_payload = {"key": "val"}
    sorted_payload = {"key": "val"}
    mat = json.dumps(
        {"sequence": 0, "parent_sha256": None, "payload": sorted_payload},
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    payload_hash = hashlib.sha256(mat).hexdigest()

    rec_original = DdcRecord(
        sequence=0,
        letter="C",
        parent_sha256=None,
        record_sha256=payload_hash,
        carrier_hash="c_original",
        phi_1=None,
        gamma_2=None,
        payload=base_payload,
    )

    # Legacy verify_merkle_chain passes on rec_original
    valid, errors = verify_merkle_chain([rec_original])
    assert valid, f"Legacy check failed: {errors}"

    # Tamper with rune, carrier_hash, and gamma_2 while keeping record_sha256 unchanged
    rec_tampered = DdcRecord(
        sequence=0,
        letter="T",  # changed rune from C to T
        parent_sha256=None,
        record_sha256=payload_hash,
        carrier_hash="c_tampered",  # changed carrier
        phi_1=None,
        gamma_2="1/2",  # changed closure residual
        payload=base_payload,
    )

    # Legacy verify_merkle_chain still passes because it only hashes sequence, parent, and payload
    valid_legacy, _ = verify_merkle_chain([rec_tampered])
    assert valid_legacy is True, "Legacy check must remain scoped to payload compatibility"

    # But verify_transition_merkle_chain detects the mismatch under TRANSITION_MERKLE_PROFILE_V2
    valid_transition, errs_transition = verify_transition_merkle_chain([rec_tampered])
    assert valid_transition is False
    assert any("transition hash mismatch" in err for err in errs_transition)

    # When record_sha256 is properly computed via compute_transition_hash_v2, transition check passes
    valid_hash = compute_transition_hash_v2(rec_tampered)
    rec_valid_transition = DdcRecord(
        sequence=0,
        letter="T",
        parent_sha256=None,
        record_sha256=valid_hash,
        carrier_hash="c_tampered",
        phi_1=None,
        gamma_2="1/2",
        payload=base_payload,
    )
    ok, _ = verify_transition_merkle_chain([rec_valid_transition])
    assert ok is True


# ---------------------------------------------------------------------------
# Defect 4: AST scanner diff handling & swallowed exceptions
# ---------------------------------------------------------------------------

def test_defect_4_ast_checker_diff_and_swallowed_exceptions():
    # Ordinary diff with git headers should NOT cause ANTI-SYNTAX-ERROR
    unified_diff = """diff --git a/module.py b/module.py
index abcdef1..1234567 100644
--- a/module.py
+++ b/module.py
@@ -1,4 +1,5 @@
 def hello():
+    x = 42
     return x
"""
    findings = scan_candidate_ast_for_anti_skills(unified_diff)
    syntax_errors = [f for f in findings if f.kind == "ANTI-SYNTAX-ERROR"]
    assert len(syntax_errors) == 0, f"Git diff headers should not cause syntax errors: {syntax_errors}"

    # except Exception: return None must be flagged as swallowed exception
    code_return_none = """
def risky():
    try:
        do_work()
    except Exception:
        return None
"""
    findings_none = scan_candidate_ast_for_anti_skills(code_return_none)
    swallowed = [f for f in findings_none if f.kind == "ANTI-SWALLOWED-EXCEPTION"]
    assert len(swallowed) >= 1, "except Exception: return None must be caught by AntiSkillAstVisitor"


# ---------------------------------------------------------------------------
# Defect 5: Learning identity distinction (ingestion_key vs episode_digest)
# ---------------------------------------------------------------------------

def test_defect_5_learning_identity_distinction():
    sources = (EvidenceSource(reference="ref1", sha256="a" * 64),)
    revision = "rev-123"
    origin = "audit"

    # Construct two episodes from the same source bytes, one FAILED and one VALIDATED
    ep_failed = LearningEpisodeV1(
        host="test_host",
        repository_revision=revision,
        terminal_outcome="FAILED",
        sources=sources,
        errors=("Error 1: syntax error",),
        origin=origin,
    )
    ep_validated = LearningEpisodeV1(
        host="test_host",
        repository_revision=revision,
        terminal_outcome="VALIDATED",
        sources=sources,
        successes=("Check 1 passed", "Check 2 passed"),
        origin=origin,
    )

    # Ingestion key / source bundle id are identical (deduplicating identical ingestion jobs)
    assert ep_failed.ingestion_key == ep_validated.ingestion_key
    assert ep_failed.source_bundle_id == ep_validated.source_bundle_id
    assert ep_failed.episode_id == ep_validated.episode_id

    # But episode_digest distinguishes the resulting learning evidence
    assert ep_failed.episode_digest != ep_validated.episode_digest


# ---------------------------------------------------------------------------
# Defect 6: Candidate path validation prevents traversal
# ---------------------------------------------------------------------------

def test_defect_6_candidate_path_validation():
    # Traversal using .. must be rejected
    with pytest.raises(ValueError, match="PATH_TRAVERSAL_DETECTED"):
        validate_candidate_path("omega_engine/moscow/operads/rules/../../application/publish.py")

    with pytest.raises(ValueError, match="PATH_TRAVERSAL_DETECTED"):
        FileChange(
            path="omega_engine/moscow/operads/rules/../../application/publish.py",
            content="malicious",
        )

    # Relative dot references or empty segments must be rejected
    with pytest.raises(ValueError, match="PATH_SEGMENT_EMPTY_OR_DOT"):
        validate_candidate_path("omega_engine/moscow/operads/./publish.py")

    # Backslashes must be rejected (forward slash normalization required)
    with pytest.raises(ValueError, match="PATH_BACKSLASH_FORBIDDEN"):
        validate_candidate_path("omega_engine_operads\\domain\\foo.py")

    # Valid normalized paths succeed
    clean_path = validate_candidate_path("omega_engine/moscow/operads/domain/autopoiesis/learning.py")
    assert clean_path == "omega_engine/moscow/operads/domain/autopoiesis/learning.py"


# ---------------------------------------------------------------------------
# Defect 7: Research decisions internal consistency & profile immutability
# ---------------------------------------------------------------------------

def test_defect_7_research_decision_consistency():
    d1 = "1" * 64
    d2 = "2" * 64
    d3 = "3" * 64
    exp = "e" * 64
    rec1 = "a" * 64
    rec2 = "b" * 64

    # 1. RETAIN_INCUMBENT selecting proposed must fail
    with pytest.raises(ValueError, match="RETAIN_INCUMBENT_MUST_SELECT_PREVIOUS"):
        IncumbentDecisionV1(
            experiment=exp,
            previous=d1,
            proposed=d2,
            selected=d2,  # invalid for RETAIN_INCUMBENT
            selection=(rec1,),
            confirmation=(rec2,),
            reason="RETAIN_INCUMBENT",
        )

    # 2. CONFIRMED_IMPROVEMENT with overlapping receipts must fail
    with pytest.raises(ValueError, match="CONFIRMATION_RECEIPTS_MUST_BE_DISJOINT"):
        IncumbentDecisionV1(
            experiment=exp,
            previous=d1,
            proposed=d2,
            selected=d2,
            selection=(rec1,),
            confirmation=(rec1,),  # same receipt reference in confirmation!
            reason="CONFIRMED_IMPROVEMENT",
        )

    # 3. Valid CONFIRMED_IMPROVEMENT with disjoint receipts succeeds
    valid_decision = IncumbentDecisionV1(
        experiment=exp,
        previous=d1,
        proposed=d2,
        selected=d2,
        selection=(rec1,),
        confirmation=(rec2,),
        reason="CONFIRMED_IMPROVEMENT",
    )
    assert valid_decision.reason == "CONFIRMED_IMPROVEMENT"

    # 4. PHASE_CAPS is immutable
    with pytest.raises(TypeError):
        PHASE_CAPS["preflight"] = 999

    # 5. CampaignProfileV1 is immutable and versioned
    profile = CampaignProfileV1()
    assert profile.ceiling == sum(PHASE_CAPS.values())
    assert profile.inner_model == "claude-haiku-5-5"
    assert profile.outer_model == "claude-sonnet-5-5"

    # 6. ConfirmationIndependencePolicy rejects shared occurrences and candidates
    cand_id = "c" * 64
    r_sel = EvaluationReceiptV1(
        experiment=exp,
        source=d1,
        candidate=cand_id,
        parent=d1,
        checker=d2,
        split=d3,
        model="claude-haiku-5-5",
        configuration=d1,
        budget_id="b1",
        occurrence="occ_1",
        task="t1",
        family="f1",
        phase="discovery",
        repetition=0,
        reply="f" * 64,
        public_pass=True,
        private_pass=True,
        status="HOST_ACCEPTED",
        cost=100,
        evidence=(d1,),
    )
    # Confirmation receipt from the same occurrence must be rejected
    r_conf_same_occ = EvaluationReceiptV1(
        experiment=exp,
        source=d1,
        candidate=cand_id,
        parent=d1,
        checker=d2,
        split=d3,
        model="claude-sonnet-5-5",
        configuration=d1,
        budget_id="b1",
        occurrence="occ_1",  # same occurrence!
        task="t1",
        family="f1",
        phase="transfer",
        repetition=0,
        reply="e" * 64,
        public_pass=True,
        private_pass=True,
        status="HOST_ACCEPTED",
        cost=200,
        evidence=(d2,),
    )
    with pytest.raises(ValueError, match="NON_INDEPENDENT_OCCURRENCE"):
        ConfirmationIndependencePolicy.verify_independence(
            (r_sel,), (r_conf_same_occ,), proposed_candidate=cand_id, experiment=exp
        )


# ---------------------------------------------------------------------------
# Defect 8: Strict JSON loader rejects float overflow to infinity
# ---------------------------------------------------------------------------

def test_defect_8_strict_json_float_overflow():
    # 1e400 overflows 64-bit IEEE 754 float to infinity and must be rejected
    with pytest.raises(ValueError, match="non-finite JSON number or float overflow"):
        loads_strict_json('{"value": 1e400}')

    with pytest.raises(ValueError, match="non-finite JSON number or float overflow"):
        loads_strict_json('{"value": -1e400}')

    # Normal finite float succeeds
    data = loads_strict_json('{"value": 1.2345e10}')
    assert data["value"] == 1.2345e10
