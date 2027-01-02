"""Native challenge localization and pinned replay/mining corruption controls."""
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_woland.domain.evidence import CandidateCheckV1, CheckerVerdict, sha256_ref
from omega_engine_woland.domain.graph_task import GraphTaskV1, read_json
from omega_engine_woland.domain.intelligence_mining import canonical_bytes
from omega_engine_woland.infrastructure.graph_adapter import (
    CHECKER_ID,
    GraphCandidateChecker,
    NativeGraphEvaluator,
)
from omega_engine_woland.infrastructure.graph_persistence import GraphRunPersistence
from omega_engine_woland.infrastructure.graph_replay_adapter import (
    GraphIntelligenceReplayAdapter,
    GraphReplaySource,
    GraphSourceCustody,
    PersistedGraphCustody,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import build_graph_service, replay_graph_run
from omega_engine_woland.use_cases.intelligence_miner import mine_intelligence


def task():
    return GraphTaskV1.from_bytes(
        (
            Path(__file__).resolve().parents[1] / "_fixtures" / "graph" / "triangle_repair.json"
        ).read_bytes()
    )


def test_pinned_run_replays_native_math_and_harvest(tmp_path):
    run = build_graph_service(tmp_path, fixture_mode=True).run_graph(task(), "repair").unwrap()
    replay = replay_graph_run(run.directory, run.receipt_ref).unwrap()
    expected = read_json(run.result.harvest_bytes)
    assert replay.to_dict() == expected
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    result = (
        GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator())
        .replay(next(o for o in custody.observations() if o.trigger == "EXACT_REPAIR"))
        .unwrap()
    )
    joint = read_json(result.joint_kernel_receipt_bytes)
    witness = read_json(bytes.fromhex(joint["witness_hex"]))
    assert witness["request"]["d"]["rows"] == [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]
    assert witness["replay"]["result"]["sound"] is True
    assert "witness" not in witness["replay"]["result"]  # No fabricated positive blind-spot vector.


@pytest.mark.parametrize(
    "file", ["receipt.json", "summary.json", "ddc.jsonl", "uns.md", "uts.jsonl"]
)
def test_mutating_any_persisted_file_breaks_custody_and_mining(tmp_path, file):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    observation = custody.observations()[0]
    path = Path(run.directory) / file
    path.write_bytes(path.read_bytes() + b" ")
    assert replay_graph_run(run.directory, run.receipt_ref).is_err
    replay = GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator()).replay(observation)
    assert replay.is_err and replay.unwrap_err().code == "MINING_SOURCE_CUSTODY_REFUSED"


@pytest.mark.parametrize(
    "file", ["receipt.json", "summary.json", "ddc.jsonl", "uns.md", "uts.jsonl"]
)
def test_same_bytes_in_nonregular_control_entry_refused(tmp_path, file):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    observation = custody.observations()[0]
    path = Path(run.directory) / file
    original_bytes = path.read_bytes()
    path.unlink()
    path.mkdir()
    (path / "same-bytes").write_bytes(original_bytes)
    assert replay_graph_run(run.directory, run.receipt_ref).is_err
    assert (
        GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator()).replay(observation).is_err
    )


def test_mutation_during_native_replay_is_rechecked_before_mining(tmp_path):
    from omega_engine_pfp.ffi import RustSymbolGameHost

    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    observation = next(o for o in custody.observations() if o.trigger == "EXACT_REPAIR")
    path = Path(run.directory) / "uns.md"
    real_host = RustSymbolGameHost()

    class MutatingHost:
        def invoke_runtime(self, action, payload):
            outcome = real_host.invoke_runtime(action, payload)
            path.write_bytes(path.read_bytes() + b" ")
            return outcome

    result = GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator(MutatingHost())).replay(
        observation
    )
    assert result.is_err and result.unwrap_err().code == "GRAPH_CUSTODY_RECHECK_FAILED"


def test_unreadable_run_inventory_is_fatal(tmp_path, monkeypatch):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    directory = Path(run.directory)
    original_iterdir = Path.iterdir

    def refusing_iterdir(path):
        if path == directory:
            raise PermissionError("retained run is unreadable")
        return original_iterdir(path)

    monkeypatch.setattr(Path, "iterdir", refusing_iterdir)
    result = replay_graph_run(run.directory, run.receipt_ref)
    assert result.is_err and result.unwrap_err().code == "GRAPH_REPLAY_CUSTODY_REFUSED"


@pytest.mark.parametrize("field", ["candidate_bytes", "carrier_bytes", "source_event_bytes"])
def test_observation_substitution_refused_even_with_new_self_digests(tmp_path, field):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    observation = custody.observations()[0]
    corrupt = replace(observation, **{field: getattr(observation, field) + b" "})
    replay = GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator()).replay(corrupt)
    assert replay.is_err and replay.unwrap_err().code == "MINING_SOURCE_CUSTODY_REFUSED"


@pytest.mark.parametrize("part", ["candidate_ref", "functional", "coverage", "request"])
def test_corrupted_native_certificate_cannot_replay(tmp_path, part):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    item = next(e for e in run.result.evaluations if e.verified_repair)
    raw = read_json(item.native_evidence_bytes)
    receipt = raw["evaluation"]["result"]
    if part == "candidate_ref":
        receipt["candidate_ref"] = "sha256:" + "0" * 64
    elif part == "functional":
        receipt["projection"]["functional_receipt"]["dual_witness"][0] = "1"
    elif part == "coverage":
        receipt["observer_coverage"]["qd_rank"] = 2
    else:
        raw["request"]["original_rates"][0] = "0"
    replay = NativeGraphEvaluator().replay(task(), item.candidate_bytes, canonical_bytes(raw))
    assert replay.is_err


def test_specific_critic_witness_requires_native_replay(tmp_path):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    item = run.result.original
    evaluator = NativeGraphEvaluator()
    challenge = {
        "candidate_ref": item.candidate_ref,
        "obligation": "CONSISTENCY",
        "witness": ["1", "-1", "1"],
    }
    assert (
        read_json(evaluator.challenge(task(), item, canonical_bytes(challenge)).unwrap())["result"][
            "valid"
        ]
        is True
    )
    challenge["witness"] = ["0", "0", "0"]
    assert (
        read_json(evaluator.challenge(task(), item, canonical_bytes(challenge)).unwrap())["result"][
            "valid"
        ]
        is False
    )
    challenge["candidate_ref"] = run.result.selected_candidate_ref
    assert evaluator.challenge(task(), item, canonical_bytes(challenge)).is_err
    assert evaluator.challenge(task(), item, b'{"candidate_ref":"x","candidate_ref":"y"}').is_err


def test_duplicate_defect_observations_do_not_recur_or_activate_guards(tmp_path):
    from fractions import Fraction

    from omega_engine_woland.domain.graph_task import GraphPatchV1

    declared = replace(
        task(), repair_catalog=(*task().repair_catalog, GraphPatchV1((("AB", Fraction(0)),)))
    )
    run = build_graph_service(tmp_path).run_graph(declared, "repair").unwrap()
    custody = PersistedGraphCustody(run.directory, run.receipt_ref)
    defects = tuple(o for o in custody.observations() if o.trigger == "STRUCTURAL_DEFECT")
    assert len(defects) == 1
    replay = GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator())
    harvest = mine_intelligence(
        (defects[0], defects[0], defects[0]), replay_port=replay, recurrence_threshold=2
    , native_support=DefaultNativeOperationPort())
    assert harvest.distinct_observations == 1
    assert harvest.candidates == ()
    assert all(row.code == "MINING_RECURRENCE_PENDING" for row in harvest.residuals)
    # Mining is inert: a known valid repair remains permitted and independently verifiable.
    known_valid = declared.candidate_bytes(declared.repair_catalog[1])
    check = GraphCandidateChecker().check(declared, known_valid)
    assert NativeGraphEvaluator().evaluate(declared, known_valid, check).unwrap().verified_repair


def _rejected_receipt(candidate_bytes: bytes, task_ref: str) -> CandidateCheckV1:
    reference = sha256_ref(candidate_bytes)
    payload = {
        "schema_version": "omega.woland.graph-check.v1",
        "verdict": CheckerVerdict.REJECTED.value,
        "candidate_id": reference,
        "candidate_content_sha256": reference,
        "checker_id": CHECKER_ID,
        "carrier_context_sha256": task_ref,
        "reason": "catalog patch omitted from the source-event tape",
        "authority_effect": "None",
    }
    raw = canonical_bytes(payload)
    return CandidateCheckV1(
        CheckerVerdict.REJECTED,
        reference,
        reference,
        CHECKER_ID,
        sha256_ref(raw),
        raw,
        "catalog patch omitted from the source-event tape",
    )


def test_omitted_rejected_catalog_patch_refuses_replay(tmp_path):
    """A REJECTED catalog row with no source event must not certify the search."""
    graph = task()
    run = build_graph_service(tmp_path / "live").run_graph(graph, "repair").unwrap()
    result = run.result
    assert result.optimality_certified is True
    assert result.selected_candidate_ref
    dropped = next(
        item
        for item in result.evaluations
        if item.candidate_ref != result.selected_candidate_ref
    )
    forged = replace(
        dropped,
        check=_rejected_receipt(dropped.candidate_bytes, result.task_ref),
        measurement=None,
        edit_cost=None,
        observer_sound=None,
        native_evidence_bytes=b"",
        reason="catalog patch omitted from the source-event tape",
    )
    kept_events = tuple(
        raw
        for raw in result.source_events
        if read_json(raw)["candidate_ref"] != dropped.candidate_ref
    )
    assert len(kept_events) == len(result.source_events) - 1
    forged_result = replace(
        result,
        evaluations=tuple(
            forged if item.candidate_ref == dropped.candidate_ref else item
            for item in result.evaluations
        ),
        source_events=kept_events,
    )
    sealed = GraphRunPersistence(tmp_path / "sealed").persist(graph, forged_result).unwrap()
    replay = replay_graph_run(sealed.directory, sealed.receipt_ref)
    assert replay.is_err
    assert replay.unwrap_err().code == "GRAPH_REPLAY_SEARCH_INCOMPLETE"
    print("ASSERT replay_graph_run(...).is_err")
    print("ASSERT code == GRAPH_REPLAY_SEARCH_INCOMPLETE")


def test_native_cert_corruption_prevents_same_run_mining(tmp_path):
    run = build_graph_service(tmp_path).run_graph(task(), "repair").unwrap()
    item = next(e for e in run.result.evaluations if e.verified_repair)
    event = next(
        raw
        for raw in run.result.source_events
        if read_json(raw)["candidate_ref"] == item.candidate_ref
    )
    source = GraphReplaySource(
        item.candidate_bytes,
        event,
        item.check.checker_receipt_bytes,
        item.native_evidence_bytes + b" ",
    )
    custody = GraphSourceCustody(task(), (source,))
    observation = custody.observations()[0]
    assert (
        GraphIntelligenceReplayAdapter(custody, NativeGraphEvaluator()).replay(observation).is_err
    )
