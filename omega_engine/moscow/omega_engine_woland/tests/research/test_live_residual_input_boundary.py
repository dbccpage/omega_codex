"""Finite path containment and deny-only fingerprint continuity witnesses.

Portable mirrors are not estate ownership. A well-spelled lightweight panel
fingerprint is not a full-tree custody proof or an authenticated decision.
No ACCEPT/apply authority, external estate coverage, or semantic checker claim.
"""

from __future__ import annotations

import copy
import hashlib
import json
import os
import subprocess
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.domain.research import authorization
from omega_engine_woland.use_cases.research import live_residual as live
from omega_engine_woland.use_cases.research import skill_panel_driver as panel

SEGMENT = "omega_engine/research/published"
DIGEST = "abcdef0123456789" * 4
FIXTURE_FILES = {
    "000_demo.md": b"# Boundary fixture\n\nOpen residual R-BOUNDARY.\n",
    "docs/scale_claim_queue.yaml": (
        b"schema_version: urn:omega:oears:scale_claim_queue:v1\n"
        b"authority_effect: None\n"
        b"residuals:\n"
        b"  - id: R-BOUNDARY\n"
        b"    priority: 10\n"
        b"    status: open\n"
        b"    note: finite boundary fixture\n"
        b"  - id: R-LATER\n"
        b"    priority: 50\n"
        b"    status: open\n"
    ),
}


def _paper(root: Path, segment: str = SEGMENT) -> Path:
    paper = root / segment / "boundary" / "000_demo"
    for relative, payload in FIXTURE_FILES.items():
        path = paper / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)
    return paper


def _expected_fixture_fingerprint(paper: Path) -> str:
    # Independent literal fixture bytes, never the producer's fingerprint helper.
    digest = hashlib.sha256(str(paper.resolve()).encode())
    for relative, payload in sorted(FIXTURE_FILES.items()):
        digest.update(relative.encode())
        digest.update(payload)
    return digest.hexdigest()


@pytest.fixture(autouse=True)
def fixture_route(monkeypatch):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "fixture")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "fixture-model")


@pytest.fixture
def completed_round(tmp_path):
    root = tmp_path / "repo"
    paper = _paper(root)
    gateway = OearsLlmGateway.builtin()
    driver = live.LiveResidualDriver(
        gateway=gateway,
        job_id="boundary-job",
        tape_dir=tmp_path / "tape",
        repo_root=root,
    )
    receipt = driver.run_live_residual_round(paper)
    assert receipt.status == "COMPLETED"
    assert receipt.residual_id == "R-BOUNDARY"
    assert receipt.panel_receipt["tree_sha256"] == _expected_fixture_fingerprint(paper)
    return driver, receipt, paper


@pytest.mark.parametrize(
    "segment", ["omega_engine/research/published", "omega_engine/research/unpublished"]
)
def test_explicit_root_precedes_portable_mirror_match(tmp_path, segment):
    root = tmp_path / "repo"
    inside = _paper(root, segment)
    outside = _paper(tmp_path / "outside", segment)
    assert live.is_estate_paper_path(inside, repo_root=root) is True
    assert (
        live.require_estate_paper_path(inside / "000_demo.md", repo_root=root)
        == inside.resolve()
    )
    assert live.is_estate_paper_path(outside) is True
    assert live.require_estate_paper_path(outside) == outside.resolve()
    assert live.is_estate_paper_path(outside, repo_root=root) is False
    with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
        live.require_estate_paper_path(outside, repo_root=root)


def test_empty_explicit_root_means_cwd_in_all_three_entry_points(tmp_path, monkeypatch):
    root = tmp_path / "repo"
    inside = _paper(root)
    outside = _paper(tmp_path / "outside")
    monkeypatch.chdir(root)
    driver = live.LiveResidualDriver(
        gateway=OearsLlmGateway.builtin(), repo_root="", job_id="empty-root-job"
    )
    assert driver.repo_root == root.resolve()
    assert live.is_estate_paper_path(inside, repo_root="") is True
    assert live.require_estate_paper_path(inside, repo_root="") == inside.resolve()
    assert driver.run_live_residual_round(inside).status == "COMPLETED"
    assert live.is_estate_paper_path(outside, repo_root="") is False
    with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
        live.require_estate_paper_path(outside, repo_root="")
    with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
        driver.run_live_residual_round(outside)


def test_no_root_requirement_does_not_inject_a_guessed_root(tmp_path, monkeypatch):
    paper = _paper(tmp_path)
    assert not (tmp_path / "omega_engine_py").exists()
    calls = []
    original = live.is_estate_paper_path

    def observed(path, **kwargs):
        calls.append(kwargs["repo_root"])
        return original(path, **kwargs)

    monkeypatch.setattr(live, "is_estate_paper_path", observed)
    assert live.require_estate_paper_path(paper) == paper.resolve()
    assert calls == [None]


@pytest.mark.parametrize(
    "segment,parts",
    [
        ("custom/research", ("custom", "research")),
        ("custom\\research", ("custom", "research")),
        ("custom//research/", ("custom", "research")),
        ("custom/my estate", ("custom", "my estate")),
    ],
)
def test_valid_relative_custom_segments_preserve_names_and_separator_forms(
    tmp_path, segment, parts
):
    paper = tmp_path.joinpath(*parts, "paper")
    paper.mkdir(parents=True)
    assert live.is_estate_paper_path(
        paper, estate_segments=(segment,), repo_root=tmp_path
    )
    assert (
        live.require_estate_paper_path(paper, estate_segments=(segment,))
        == paper.resolve()
    )


@pytest.mark.parametrize(
    "segment",
    [
        None,
        False,
        7,
        "",
        " ",
        ".",
        "..",
        "a/./b",
        "a/../b",
        "a\\..\\b",
        "/outside",
        "\\outside",
        "C:/outside",
        "C:\\outside",
        "C:outside",
        "//server/share",
        "\\\\server\\share",
        "bad\0segment",
    ],
)
@pytest.mark.parametrize("explicit_root", [False, True])
def test_all_segments_are_validated_before_a_first_matching_segment(
    tmp_path, segment, explicit_root
):
    paper = _paper(tmp_path)
    root = tmp_path if explicit_root else None
    assert live.is_estate_paper_path(paper, repo_root=root)
    with pytest.raises(live.LiveResidualError, match="invalid estate segment"):
        live.is_estate_paper_path(
            paper, estate_segments=(SEGMENT, segment), repo_root=root
        )
    with pytest.raises(live.LiveResidualError, match="invalid estate segment"):
        live.require_estate_paper_path(
            paper, estate_segments=(SEGMENT, segment), repo_root=root
        )


@pytest.mark.parametrize("segments", [(), None, [], [SEGMENT], SEGMENT])
def test_segment_container_must_match_nonempty_tuple_contract(tmp_path, segments):
    paper = _paper(tmp_path)
    with pytest.raises(live.LiveResidualError, match="invalid estate_segments"):
        live.is_estate_paper_path(paper, estate_segments=segments)


@pytest.mark.parametrize(
    "segment",
    [
        "prefix_omega_engine/research/published",
        "omega_engine/research/published_suffix",
    ],
)
def test_portable_path_requires_complete_components(tmp_path, segment):
    paper = _paper(tmp_path, segment)
    assert live.is_estate_paper_path(paper) is False
    with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
        live.require_estate_paper_path(paper)


@contextmanager
def _directory_redirect(scope: Path, link: Path, target: Path):
    scope = scope.resolve()
    assert link.parent.resolve().is_relative_to(scope)
    assert target.resolve().is_relative_to(scope)
    assert not link.exists() and not link.is_symlink()
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            check=True,
            capture_output=True,
            timeout=20,
        )
    else:
        link.symlink_to(target, target_is_directory=True)
    try:
        assert link.resolve() == target.resolve()
        yield
    finally:
        # Detach only the named fixture redirect; never recurse into its target.
        assert link.parent.resolve().is_relative_to(scope)
        assert link.resolve() == target.resolve()
        if os.name == "nt":
            os.rmdir(link)
        else:
            link.unlink()


def test_outside_root_candidate_redirect_refuses_even_after_valid_first_segment(
    tmp_path,
):
    root = tmp_path / "repo"
    paper = _paper(root)
    outside = _paper(tmp_path / "outside")
    link = root / "omega_engine/research/unpublished"
    assert live.is_estate_paper_path(paper, repo_root=root)
    with _directory_redirect(tmp_path, link, outside):
        with pytest.raises(
            live.LiveResidualError, match="estate segment escapes repo_root"
        ):
            live.is_estate_paper_path(paper, repo_root=root)
        with pytest.raises(
            live.LiveResidualError, match="estate segment escapes repo_root"
        ):
            live.require_estate_paper_path(link, repo_root=root)
    assert live.require_estate_paper_path(paper, repo_root=root) == paper.resolve()


def test_paper_ancestor_redirect_cannot_escape_an_explicit_root(tmp_path):
    root = tmp_path / "repo"
    inside = _paper(root)
    outside = _paper(tmp_path / "outside")
    link = inside.parent / "redirected"
    with _directory_redirect(tmp_path, link, outside):
        assert live.is_estate_paper_path(link) is True
        assert live.is_estate_paper_path(link, repo_root=root) is False
        with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
            live.require_estate_paper_path(link, repo_root=root)
    assert live.is_estate_paper_path(inside, repo_root=root)


def test_within_root_candidate_redirect_is_not_blanket_refused(tmp_path):
    root = tmp_path / "repo"
    target = root / "retained" / "estate"
    paper = target / "paper"
    paper.mkdir(parents=True)
    link = root / SEGMENT
    link.parent.mkdir(parents=True)
    with _directory_redirect(tmp_path, link, target):
        assert live.is_estate_paper_path(link / "paper", repo_root=root)
        assert (
            live.require_estate_paper_path(link / "paper", repo_root=root)
            == paper.resolve()
        )


def test_candidate_redirect_to_root_itself_does_not_expand_scope(tmp_path):
    root = tmp_path / "repo"
    link = root / SEGMENT
    link.parent.mkdir(parents=True)
    with (
        _directory_redirect(tmp_path, link, root),
        pytest.raises(live.LiveResidualError, match="estate segment escapes repo_root"),
    ):
        live.is_estate_paper_path(root, repo_root=root)


def test_outside_root_refuses_before_queue_gateway_budget_and_stage_append(
    tmp_path, monkeypatch
):
    root = tmp_path / "repo"
    inside = _paper(root)
    outside = _paper(tmp_path / "outside")
    gateway = OearsLlmGateway.builtin()
    driver = live.LiveResidualDriver(
        gateway=gateway,
        job_id="boundary-job",
        tape_dir=tmp_path / "tape",
        repo_root=root,
    )
    calls = []
    from omega_engine_woland import runtime as woland_runtime
    original_queue = woland_runtime.select_one_open_from_paper
    original_complete = gateway.complete

    def queue(*args, **kwargs):
        calls.append("queue")
        return original_queue(*args, **kwargs)

    def complete(*args, **kwargs):
        calls.append("gateway")
        return original_complete(*args, **kwargs)

    monkeypatch.setattr(woland_runtime, "select_one_open_from_paper", queue)
    monkeypatch.setattr(gateway, "complete", complete)
    receipt = driver.run_live_residual_round(inside)
    assert receipt.status == "COMPLETED"
    assert calls == ["queue", "gateway"]
    tape = driver.panel.stage_driver.tape_path
    before = tape.read_bytes()
    assert [json.loads(row)["status"] for row in before.splitlines()] == [
        "STARTED",
        "COMPLETED",
    ]
    spent = gateway.policy.budget.spent_microusd
    assert spent > 0
    with pytest.raises(live.LiveResidualError, match="pathspec refuse"):
        driver.run_live_residual_round(outside)
    assert calls == ["queue", "gateway"]
    assert gateway.policy.budget.spent_microusd == spent
    assert tape.read_bytes() == before
    for paper in (inside, outside):
        assert {
            name: (paper / name).read_bytes() for name in FIXTURE_FILES
        } == FIXTURE_FILES


def _raw_panel(value):
    return panel.SkillPanelReceipt(
        receipt_id="raw-panel",
        job_id="raw-job",
        stage_id="stage_1_improver",
        skill_id="paper-improver",
        spoe_id="rip-papers",
        paper_path="fixture",
        residual_id="R-RAW",
        status="COMPLETED",
        tree_sha256=value,
    )


@pytest.mark.parametrize("carrier", ["dict", "receipt"])
@pytest.mark.parametrize(
    "value", [DIGEST, DIGEST.upper(), " \n" + DIGEST.upper() + "\t "]
)
def test_supplied_digest_normalization_does_not_claim_authenticity(carrier, value):
    record = {"tree_sha256": value} if carrier == "dict" else _raw_panel(value)
    assert live.pre_tree_hash_from_panel(record) == DIGEST


@pytest.mark.parametrize("carrier", ["dict", "receipt"])
@pytest.mark.parametrize(
    "value",
    [
        None,
        False,
        int("1" * 64),
        b"a" * 64,
        "",
        " ",
        "a" * 63,
        "a" * 65,
        "g" * 64,
        "Ａ" * 64,
    ],
)
def test_malformed_digest_never_becomes_a_fabricated_fingerprint(carrier, value):
    record = {"tree_sha256": value} if carrier == "dict" else _raw_panel(value)
    with pytest.raises(
        live.LiveResidualError,
        match="tree_sha256 must be a 64-character hexadecimal string",
    ):
        live.pre_tree_hash_from_panel(record)


def test_missing_digest_refuses():
    with pytest.raises(live.LiveResidualError, match="tree_sha256"):
        live.pre_tree_hash_from_panel({})


@pytest.mark.parametrize("carrier", ["dict", "receipt"])
def test_digest_objects_are_not_coerced_or_asked_for_truthiness(carrier):
    calls = []

    class CoercionProbe:
        def __bool__(self):
            calls.append("bool")
            raise AssertionError("unexpected digest truthiness")

        def __str__(self):
            calls.append("str")
            raise AssertionError("unexpected digest coercion")

    value = CoercionProbe()
    record = {"tree_sha256": value} if carrier == "dict" else _raw_panel(value)
    with pytest.raises(live.LiveResidualError, match="tree_sha256"):
        live.pre_tree_hash_from_panel(record)
    assert calls == []


def test_digest_string_subclasses_cannot_override_normalization():
    class Digest(str):
        def strip(self, *args, **kwargs):
            raise AssertionError("unexpected overridden normalization")

    with pytest.raises(live.LiveResidualError, match="tree_sha256"):
        live.pre_tree_hash_from_panel({"tree_sha256": Digest(DIGEST)})


class _FixedDatetime(datetime):
    @classmethod
    def now(cls, tz=None):
        assert tz is timezone.utc
        return cls(2026, 9, 6, 12, tzinfo=timezone.utc)


@pytest.mark.parametrize(
    "decision,status,token",
    [
        ("HOLD", "HOLD", "AWAITING_HUMAN_PROMOTION"),
        ("REJECT", "REJECTED", "HUMAN_PROMOTION_REFUSED"),
    ],
)
def test_actual_deny_decisions_match_independent_complete_wire_records(
    completed_round, monkeypatch, decision, status, token
):
    driver, receipt, paper = completed_round
    before = copy.deepcopy(receipt.to_dict())
    pre_hash = _expected_fixture_fingerprint(paper)
    proposal_hash = hashlib.sha256(
        json.dumps(
            before["panel_receipt"]["propose_receipt"], sort_keys=True, default=str
        ).encode()
    ).hexdigest()
    timestamp = "2026-09-06T12:00:00+00:00"
    identifiers = iter(["deny-auth-receipt", "deny-live-receipt"])
    monkeypatch.setattr(live.uuid, "uuid4", lambda: next(identifiers))
    monkeypatch.setattr(live, "_utc_now", lambda: timestamp)
    monkeypatch.setattr(authorization, "datetime", _FixedDatetime)
    expected_auth = {
        "schema_version": "omega.oears.authorization.v0",
        "receipt_id": "deny-auth-receipt",
        "job_id": "boundary-job",
        "operator_id": "ooutwire",
        "decision": decision,
        "proposal_hash": proposal_hash,
        "pre_tree_hash": pre_hash,
        "post_tree_hash": "",
        "authorized_at_utc": timestamp,
        "note": "finite deny decision",
        "result_token": token,
        "independence_class": "HUMAN_OPERATOR",
        "actor_role": "HUMAN_OPERATOR",
        "context_id": "OEARS-V1",
        "authority_effect": "None",
        "claims_global_green": False,
        "law": "Compatibility receipts are deny-only; ACCEPT and APPLY remain fenced until P3-07D/P3-07A; AuthorityEffect None",
    }
    expected = {
        "schema_version": "omega.oears.live_residual_receipt.v1",
        "receipt_id": "deny-live-receipt",
        "job_id": "boundary-job",
        "paper_path": str(paper.resolve()),
        "residual_id": "R-BOUNDARY",
        "status": status,
        "estate_path_ok": True,
        "panel_receipt": before["panel_receipt"],
        "claim_queue_receipt": before["claim_queue_receipt"],
        "one_row_selected": True,
        "authorization": expected_auth,
        "human_accept_proven": False,
        "apply_allowed": False,
        "applied": False,
        "stage_5_invoked": False,
        "stage_5": "skipped_on_demand",
        "stage_5_gate": before["stage_5_gate"],
        "residual_open_ids": before["residual_open_ids"],
        "note": f"Human {decision} by ooutwire; apply_allowed=False; compatibility apply remains fenced; stage_5=skipped_on_demand.",
        "created_at_utc": timestamp,
        "authority_effect": "None",
        "claims_global_green": False,
        "sprint": "sprint_ort_oears_scale_002_s3",
    }
    result = driver.issue_human_decision(
        receipt, operator_id="ooutwire", decision=decision, note="finite deny decision"
    )
    assert result.to_dict() == expected
    assert receipt.to_dict() == before
    with pytest.raises(live.LiveResidualError, match="package apply refused"):
        live.refuse_apply_without_accept(result)


@pytest.mark.parametrize("decision", ["HOLD", "REJECT"])
@pytest.mark.parametrize("damage", ["missing", "malformed", "nonstring"])
def test_bad_fingerprint_refuses_before_actual_issue_after_a_real_positive(
    completed_round, monkeypatch, decision, damage
):
    driver, receipt, _paper_path = completed_round
    original_issue = authorization.AuthorizationReceipt.issue
    calls = []

    def observed_issue(cls, **kwargs):
        assert cls is authorization.AuthorizationReceipt
        calls.append(dict(kwargs))
        return original_issue(**kwargs)

    monkeypatch.setattr(
        authorization.AuthorizationReceipt, "issue", classmethod(observed_issue)
    )
    result = driver.issue_human_decision(
        receipt, operator_id="ooutwire", decision=decision
    )
    assert result.authorization["pre_tree_hash"] == receipt.panel_receipt["tree_sha256"]
    assert result.apply_allowed is False and result.human_accept_proven is False
    assert len(calls) == 1
    if damage == "missing":
        receipt.panel_receipt.pop("tree_sha256")
    else:
        receipt.panel_receipt["tree_sha256"] = (
            "malformed" if damage == "malformed" else int("1" * 64)
        )
    before = copy.deepcopy(receipt.to_dict())
    tape = driver.panel.stage_driver.tape_path
    tape_before = tape.read_bytes()
    with pytest.raises(live.LiveResidualError, match="tree_sha256"):
        driver.issue_human_decision(receipt, operator_id="ooutwire", decision=decision)
    assert len(calls) == 1
    assert receipt.to_dict() == before
    assert tape.read_bytes() == tape_before
    # Malformed evidence must not move the unconditional ACCEPT fence later.
    with pytest.raises(live.LiveResidualError, match="ACCEPT is fenced until P3-07D"):
        driver.issue_human_decision(receipt, operator_id="ooutwire", decision="ACCEPT")
    assert len(calls) == 1
    with pytest.raises(live.LiveResidualError, match="package apply refused"):
        live.refuse_apply_without_accept(receipt)


def test_forged_legacy_apply_flags_do_not_open_the_apply_signal():
    with pytest.raises(live.LiveResidualError, match="package apply refused"):
        live.refuse_apply_without_accept(
            {"status": "AUTHORIZED", "human_accept_proven": True, "apply_allowed": True}
        )
