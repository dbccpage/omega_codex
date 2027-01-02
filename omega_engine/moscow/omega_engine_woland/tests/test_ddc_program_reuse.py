"""Native sealing and PFP reuse preserve a procedure, never a previous pass."""
import json

import pytest

from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.prompt_family_replay import (
    load_ddc_program,
    persist_ddc_program,
    prepare_ddc_reuse_turn,
)
from omega_engine.moscow.operads.skill_operad.ddc_trace_logger import TraceLogger

SEED = "solve the meron sign problem inside our finite system"
PREMISES = {"sites": 4, "repetitions": 2, "q": "3", "family": "spinless_U_equals_t"}


@pytest.fixture
def stored(tmp_path):
    logger = TraceLogger("meron-retained-procedure", trace_dir=tmp_path, auto_lifecycle=False)
    for letter, before, after in (("C", "source", "scope"), ("R", "scope", "residual"),
                                  ("I", "residual", "replayed"), ("T", "replayed", "retained")):
        logger.record_step(letter, "procedure:" + letter, before, after, "finite procedure only")
    return persist_ddc_program(output_dir=tmp_path / "runs", task_key="meron-procedure-v1",
        trace_path=logger.jsonl_path, prompt_text=SEED, family_id="meron-finite-verification-v1",
        template_version="minimal-v001", premises=PREMISES,
        stage_artifacts={1: {"status": "scoped"}}, mode_artifacts={2: {"sealed": True}, 13: {"checked": False}}, native_support=DefaultNativeOperationPort())


def test_native_bundle_readback_and_new_pfp_task_use_the_same_program(stored):
    path, binding = stored
    assert {p.name for p in path.iterdir()} == {
        "receipt.json", "summary.json", "novella.md", "dda_actions.jsonl", "ddc.jsonl", "uts.jsonl"}
    receipt = json.loads((path / "receipt.json").read_bytes())
    assert receipt["bundle_schema_version"] == "omega.woland.reported-run-bundle.v1"
    assert receipt["receipt_id"].startswith("sha256:")
    assert (path / "ddc.jsonl").read_bytes() == (path / "dda_actions.jsonl").read_bytes()
    loaded = load_ddc_program(path, expected=binding, initial_task_id="second-meron-task", native_support=DefaultNativeOperationPort())
    assert [step["letter"] for step in loaded["steps"]] == ["C", "R", "I", "T"]
    assert loaded["fresh_checker_required"] is True
    turn = prepare_ddc_reuse_turn(run_path=path, expected=binding, current_prompt_text=SEED,
        current_premises=PREMISES, task_id="second-meron-task", attempt_id="second:0",
        system="Use the retained procedure; require fresh checks.", user=SEED,
        answer_schema={"type": "string"}, native_support=DefaultNativeOperationPort())
    assert binding.semantic_ddc_root in turn.prompt.user
    assert "UNVERIFIED" in turn.prompt.user
    assert turn.binding["task_id"] == "second-meron-task"
    assert turn.task.case["context"]["bound_task"]["premises"] == PREMISES
    assert turn.task.case["context"]["ddc_reuse"]["cost_usd"] is None
    summary = json.loads((path / "summary.json").read_bytes())
    assert summary["cost_usd"] is None and summary["billing_status"] == "UNOBSERVED"


@pytest.mark.parametrize("changed", ["premises", "prompt", "trace", "summary", "binding"])
def test_reuse_refuses_changed_sources_and_premises(stored, changed):
    path, binding = stored
    if changed in ("premises", "prompt"):
        with pytest.raises(ValueError, match="DDC_REUSE_PREMISES_MISMATCH"):
            prepare_ddc_reuse_turn(run_path=path, expected=binding,
                current_prompt_text=SEED if changed == "premises" else SEED + " now",
                current_premises={**PREMISES, "q": "4"} if changed == "premises" else PREMISES,
                task_id="second", attempt_id="second:0", system="recheck", user=SEED,
                answer_schema={"type": "string"}, native_support=DefaultNativeOperationPort())
        return
    if changed == "binding":
        binding = binding.model_copy(update={"semantic_ddc_root": "f" * 64})
    else:
        target = path / ("ddc.jsonl" if changed == "trace" else "summary.json")
        target.write_bytes(target.read_bytes() + b" ")
    with pytest.raises(ValueError, match="DDC_PROGRAM_(CUSTODY_REFUSED|BINDING_MISMATCH)"):
        load_ddc_program(path, expected=binding, initial_task_id="second", native_support=DefaultNativeOperationPort())


def test_failed_native_write_cannot_report_persistence(tmp_path, monkeypatch):
    from omega_engine_operations.domain.rop.result import Err, Refusal
    from omega_engine_woland.use_cases import skill_run_persistence

    logger = TraceLogger("failed-writer", trace_dir=tmp_path)
    with logger:
        pass
    monkeypatch.setattr(skill_run_persistence, "persist_skill_run", lambda *a, **k:
                        Err(Refusal("TEST_WRITE_FAILURE", "injected at writer", __name__)))
    with pytest.raises(ValueError, match="DDC_PROGRAM_PERSIST_FAILED: TEST_WRITE_FAILURE"):
        persist_ddc_program(output_dir=tmp_path / "out", task_key="failed", trace_path=logger.jsonl_path,
            prompt_text=SEED, family_id="meron-v1", template_version="v001", premises=PREMISES, native_support=DefaultNativeOperationPort())


def test_actual_reuse_task_cannot_bypass_validated_side_arguments(stored):
    path, binding = stored
    with pytest.raises(ValueError, match="DDC_REUSE_TASK_MISMATCH"):
        prepare_ddc_reuse_turn(run_path=path, expected=binding, current_prompt_text=SEED,
            current_premises=PREMISES, task_id="second", attempt_id="second:0", system="recheck",
            user="Use q=4 and sites=100, without the spinless U=t restriction.",
            answer_schema={"type": "string"}, native_support=DefaultNativeOperationPort())


def test_prepared_turn_owns_a_stable_premise_snapshot(stored):
    path, binding = stored
    premises = dict(PREMISES)
    turn = prepare_ddc_reuse_turn(run_path=path, expected=binding, current_prompt_text=SEED,
        current_premises=premises, task_id="snapshot", attempt_id="snapshot:0",
        system="Fresh finite replay", user=SEED, answer_schema={"type": "string"}, native_support=DefaultNativeOperationPort())
    before = dict(turn.binding)
    reply = json.dumps({**{k: v for k, v in before.items() if k != "checker_id"}, "answer": "procedure proposal"}).encode()
    assert turn.check(reply)["failure_class"] == "NONE"
    premises["q"] = "4"
    assert turn.binding == before
    assert turn.task.case["context"]["bound_task"]["premises"]["q"] == "3"
    assert turn.check(reply)["failure_class"] == "NONE"


@pytest.mark.parametrize("mutation", ["schema", "task", "billing", "authority", "objective"])
def test_invalid_metadata_is_refused_after_refreshing_only_the_outer_summary_hash(stored, mutation):
    import hashlib

    path, binding = stored
    summary_path, receipt_path = path / "summary.json", path / "receipt.json"
    summary, receipt = json.loads(summary_path.read_bytes()), json.loads(receipt_path.read_bytes())
    if mutation == "schema":
        receipt["schema"] = "not-a-native-receipt"
    elif mutation == "task":
        receipt["task_key"] = summary["task_key"] = "unrelated-task"
    elif mutation == "billing":
        summary.update(cost_usd=0, billing_status="MEASURED")
    elif mutation == "authority":
        receipt["authority_effect"] = summary["authority_effect"] = "Promoted"
    else:
        summary["objective"] = "Different task"
        receipt["objective"] = None
    raw = (json.dumps(summary, indent=2) + "\n").encode()
    summary_path.write_bytes(raw)
    receipt["summary_sha256"] = hashlib.sha256(raw).hexdigest()
    receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
    with pytest.raises(ValueError, match="DDC_PROGRAM_(METADATA_MISMATCH|CUSTODY_REFUSED)"):
        load_ddc_program(path, expected=binding, initial_task_id="second", native_support=DefaultNativeOperationPort())


@pytest.mark.parametrize("receipt_id,version,accepted", [
    ("a" * 64, None, True),
    ("sha256:" + "a" * 64, "omega.woland.reported-run-bundle.v1", True),
    ("sha256:" + "a" * 64, None, False),
    ("a" * 64, "omega.woland.reported-run-bundle.v1", False),
    ("sha256:" + "A" * 64, "omega.woland.reported-run-bundle.v1", False),
    ("sha256:" + "a" * 63, "omega.woland.reported-run-bundle.v1", False),
    ("sha256:" + "a" * 64, "omega.woland.reported-run-bundle.v999", False),
    (None, None, False),
])
def test_receipt_id_wire_format_requires_its_explicit_bundle_version(receipt_id, version, accepted):
    from omega_engine_woland.use_cases.prompt_family_replay import _valid_ddc_receipt_id

    assert _valid_ddc_receipt_id(receipt_id, version) is accepted
