"""Real native carrier/fact/repair episodes against preserved Genesis source.

These tests require the freshly built binary, without a stub or silent skip.
The second episode uses a different question family and continuation language;
the repair algorithm is the same compiled owner for both.
"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import itertools
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.genesis_reports import (
    GenesisReportHost,
    source_bundle,
)
from omega_engine_operating_system.application.genesis_reports import GenesisReportService
from omega_engine_operating_system.infrastructure.sqlite_episode_budget import SQLiteEpisodeBudget
from omega_engine_operations.domain.rop.result import Err, Ok

ROOT = Path(__file__).resolve().parents[2]
ORACLE = (
    ROOT
    / "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus"
    / "000_witnessed_difference_programme/code/native_genesis_report_oracle.py"
)
spec = importlib.util.spec_from_file_location("_native_genesis_report_oracle", ORACLE)
assert spec is not None and spec.loader is not None
oracle = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = oracle
spec.loader.exec_module(oracle)
SOURCE = source_bundle(
    oracle.SOURCE_PATH.read_bytes(), (oracle.SOURCE_DIR / "observe.py").read_bytes()
)
SEED = {"kind": "supply", "token": "<>"}


def _history(name, *tokens):
    return {"id": name, "events": [SEED] + [{"kind": "admit_datum", "token": t} for t in tokens]}


def _request(histories):
    return {
        "schema_version": "omega.genesis.report-request.v1",
        "source_sha256": hashlib.sha256(SOURCE).hexdigest(),
        "histories": histories,
        "questions": [
            {"id": "a", "question": {"kind": "has_datum", "value": "a"}},
            {"id": "b", "question": {"kind": "has_datum", "value": "b"}},
            {"id": "count", "question": {"kind": "datum_count"}},
            {"id": "events", "question": {"kind": "event_count"}},
        ],
        "continuations": [{"id": "now", "events": []}],
        "report": ["forgotten"] * len(histories),
        "global": None,
        "repair": {"max_steps": 64, "max_pair_checks": 1_000_000},
    }


def _global(fact_column, locals_):
    return {
        "observed_columns": [1, 2],
        "contexts": [0, 1, 2, 3],
        "cover": [1, 2],
        "locals": locals_,
        "fact_column": fact_column,
        "work_limit": 1_000_000,
    }


@pytest.fixture
def host():
    binary = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    assert binary and Path(binary).is_file(), (
        "set OMEGA_SYMBOL_GAME_HOST to a freshly built native host"
    )
    return GenesisReportHost(RustSymbolGameHost(binary=Path(binary), timeout_seconds=30))


def _evaluate(host, request):
    outcome = host.evaluate(request)
    assert isinstance(outcome, Ok), outcome
    assert outcome.value["success"] is True, outcome.value
    candidate = outcome.value["result"]
    oracle.check_result(request, candidate)
    return candidate


def _refused(outcome):
    assert isinstance(outcome, Ok), outcome
    assert outcome.value["success"] is False, outcome.value


def test_original_engine_history_and_all_fields_cross_the_live_host(host):
    events = oracle.original_l_history()
    events.extend(
        [
            {"kind": "admit_form", "arity": 1},
            {"kind": "admit_form", "arity": 1},
            {"kind": "admit_inst", "form": 0, "args": [1]},
            {"kind": "admit_rule_all", "form": 1},
            {"kind": "impose", "i": 0, "j": 1},
        ]
    )
    # Every prefix checks inert Supply and repeated data, plus every retained field.
    for start in range(0, len(events) + 1, 4):
        histories = [
            {"id": str(i), "events": events[:i]}
            for i in range(start, min(start + 4, len(events) + 1))
        ]
        request = _request(histories)
        request["questions"] += [
            {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
        ]
        candidate = _evaluate(host, request)
        if candidate["states"][-1]["requirements"]:
            forged = copy.deepcopy(candidate)
            forged["states"][-1]["requirements"] = []
            with pytest.raises(ValueError, match="retained source fields"):
                oracle.check_result(request, forged)
            _refused(host.replay(request, forged))


def test_small_original_source_enumeration_and_future_composition(host):
    alphabet = [
        {"kind": "admit_datum", "token": "a"},
        {"kind": "admit_form", "arity": 1},
        {"kind": "admit_inst", "form": 0, "args": [0]},
        {"kind": "admit_rule_all", "form": 0},
    ]
    histories = []
    for length in range(4):
        for word in itertools.product(alphabet, repeat=length):
            events = [SEED, *word]
            try:
                oracle.replay(events)
            except oracle.MODEL.AdmissionError:
                continue
            histories.append({"id": str(len(histories)), "events": events})
    assert len(histories) > 20
    for start in range(0, len(histories), 4):
        request = _request(histories[start : start + 4])
        request["questions"] = [
            {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
        ]
        request["continuations"].append(
            {"id": "form", "events": [{"kind": "admit_form", "arity": 1}]}
        )
        _evaluate(host, request)


@pytest.mark.parametrize(
    "bad",
    [
        {"kind": "admit_form", "arity": 0},
        {"kind": "admit_rule_all", "form": 0},
        {"kind": "admit_inst", "form": 0, "args": [0]},
        {"kind": "impose", "i": 1, "j": 0},
        {"kind": "impose", "i": 0, "j": 0},
        {"kind": "impose", "i": 0, "j": 2},
    ],
)
def test_original_admission_refusals_are_not_converted_to_boolean_false(host, bad):
    h = _history("invalid", "a", "b")
    h["events"].append(bad)
    with pytest.raises(oracle.MODEL.AdmissionError):
        oracle.replay(h["events"])
    _refused(host.evaluate(_request([h])))
    # The same bad event as a FUTURE word is mathematical unavailability.
    h["events"].pop()
    request = _request([h])
    request["continuations"].append({"id": "unavailable", "events": [bad]})
    result = _evaluate(host, request)
    assert result["answers"][0][5] == {"kind": "boolean", "value": False}


def test_global_facts_cover_empty_unique_and_ambiguous_source_fibers(host):
    empty = _request([_history("00"), _history("11", "a", "b")])
    empty["global"] = _global(3, [0, 1])
    candidate = _evaluate(host, empty)
    assert candidate["global"]["fact"] == {"kind": "no_global_extension"}
    assert candidate["repair"]["global_rechecks"] == [candidate["global"]] * len(
        candidate["repair"]["partitions"]
    )

    unique = _request([_history("10", "a"), _history("01", "b")])
    unique["global"] = _global(3, [1, 0])
    assert _evaluate(host, unique)["global"]["histories"] == [0]

    repeated = _history("a again", "a")
    repeated["events"].append({"kind": "supply", "token": "inert"})
    ambiguous = _request([_history("a", "a"), repeated])
    ambiguous["global"] = _global(3, [0, 0])
    candidate = _evaluate(host, ambiguous)
    assert candidate["global"]["histories"] == [0, 1]
    assert candidate["global"]["fact"]["kind"] == "certified"
    ambiguous["global"]["fact_column"] = 4
    assert _evaluate(host, ambiguous)["global"]["fact"]["kind"] == "undetermined"
    ambiguous["global"]["work_limit"] = 0
    _refused(host.evaluate(ambiguous))
    ambiguous["global"]["work_limit"] = 1_000_000
    ambiguous["global"]["contexts"].remove(0)
    _refused(host.evaluate(ambiguous))


def test_two_distinct_repair_episodes_replay_and_durable_budget_does_not_reset(host, tmp_path):
    path = tmp_path / "episodes.sqlite3"
    first = _request([_history("a", "a"), _history("b", "b"), _history("ab", "a", "b")])
    first["global"] = _global(3, [1, 0])
    second = _request([_history("with datum", "a"), _history("without datum")])
    second["questions"] = [
        {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
    ]
    second["continuations"].append(
        {"id": "two forms", "events": [{"kind": "admit_form", "arity": 1}] * 2}
    )
    # Availability columns are both true; the unobserved future derivability
    # question remains undetermined across the complete two-history source.
    second["global"] = {**_global(3, [0, 0]), "observed_columns": [0, 2]}
    for episode, request in [("present-data", first), ("future-derivability", second)]:
        service = GenesisReportService(host, SQLiteEpisodeBudget(path))
        result = service.run(episode, request, source=SOURCE, allowance=1)
        assert isinstance(result, Ok), result
        candidate = result.value["result"]
        oracle.check_result(request, candidate)
        assert candidate["repair"]["steps"]
        assert candidate["repair"]["ranks"][-1] == 0
        # New objects/new connection simulate reopening after a process restart.
        resumed = GenesisReportService(host, SQLiteEpisodeBudget(path))
        exhausted = resumed.run(episode, request, source=SOURCE, allowance=1)
        assert isinstance(exhausted, Err) and exhausted.error.code == "EPISODE_EXHAUSTED"
        changed_cap = resumed.run(episode, request, source=SOURCE, allowance=2)
        assert isinstance(changed_cap, Err) and changed_cap.error.code == "EPISODE_BINDING"
        changed = copy.deepcopy(request)
        changed["histories"][0]["events"].append({"kind": "supply", "token": "changed"})
        assert isinstance(resumed.replay(changed, candidate, source=SOURCE), Err)
        changed_candidate = copy.deepcopy(candidate)
        changed_candidate["repair"]["ranks"][0] += 1
        assert isinstance(resumed.replay(request, changed_candidate, source=SOURCE), Err)
        assert isinstance(resumed.replay(request, candidate, source=SOURCE + b"changed"), Err)


def test_absent_native_host_is_not_filled_by_python_and_attempt_is_consumed(tmp_path):
    host = GenesisReportHost(RustSymbolGameHost(binary=tmp_path / "absent-host"))
    service = GenesisReportService(host, SQLiteEpisodeBudget(tmp_path / "episodes.sqlite3"))
    request = _request([_history("seed")])
    refused = service.run("missing", request, source=SOURCE, allowance=1)
    assert isinstance(refused, Err) and refused.error.code == "HOST_BINARY_NOT_FOUND"
    exhausted = service.run("missing", request, source=SOURCE, allowance=1)
    assert isinstance(exhausted, Err) and exhausted.error.code == "EPISODE_EXHAUSTED"


def test_concurrent_episode_reservations_cannot_overspend(tmp_path):
    store = SQLiteEpisodeBudget(tmp_path / "budget.sqlite3")
    with ThreadPoolExecutor(max_workers=4) as pool:
        outcomes = list(pool.map(lambda _: store.reserve("one", "a" * 64, 2), range(8)))
    assert sorted(result.value for result in outcomes if isinstance(result, Ok)) == [1, 2]
    assert sum(isinstance(result, Err) for result in outcomes) == 6
    assert isinstance(store.reserve("bool", "a" * 64, True), Err)
    assert isinstance(SQLiteEpisodeBudget(Path(":memory:")).reserve("ephemeral", "a" * 64, 1), Err)


def test_changed_observation_source_with_rewritten_request_pin_still_refuses(host, tmp_path):
    changed = source_bundle(
        oracle.SOURCE_PATH.read_bytes(),
        (oracle.SOURCE_DIR / "observe.py").read_bytes() + b"\n# changed\n",
    )
    request = _request([_history("seed")])
    request["source_sha256"] = hashlib.sha256(changed).hexdigest()
    service = GenesisReportService(host, SQLiteEpisodeBudget(tmp_path / "episodes.sqlite3"))
    result = service.run("changed observation", request, source=changed, allowance=1)
    assert isinstance(result, Err) and result.error.code == "GENESIS_NATIVE_REFUSAL"
    assert "SOURCE" in result.error.message


@pytest.mark.parametrize("field,value", [("arity", True), ("arity", -1), ("arity", 1.0)])
def test_wire_rejects_non_natural_scalars(host, field, value):
    h = _history("wire")
    h["events"].append({"kind": "admit_form", field: value})
    _refused(host.evaluate(_request([h])))
