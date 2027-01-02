"""A completed bout is the shared scheduler step, not a COMPLETED JSON copy."""

from __future__ import annotations

import inspect
import json
from dataclasses import replace
from pathlib import Path

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.models import WolandBoutOutcomeV1, WolandBoutRequestV1
from omega_engine_woland.infrastructure import native_bout
from omega_engine_woland.runtime import (
    finish_bout,
    stage_scheduler as DeterministicSchedulerV1,
)
from omega_engine_woland.domain.stage_contracts import (
    AgentResultV1,
    LicensedWorkflowPlanV1,
    NodeAssignmentV1,
    ProgressMeasureV1,
    SceneGraphV1,
    SceneSpecV1,
    SceneTransitionV1,
    SeatRequirementV1,
    StopConditionV1,
    SwarmDefinitionV1,
    SwarmProfileV1,
    WorkPacketV1,
)

_ROOT = Path(__file__).resolve().parents[2]
_FIXTURE = Path(__file__).resolve().parent / "fixtures" / "bout_advance_parity.json"
_RUST = _ROOT / "omega_engine" / "crates_rs" / "omega_woland" / "src" / "complete_bout.rs"
_DIGEST = "sha256:" + "e" * 64


def _digest(character: str) -> str:
    return "sha256:" + character * 64


def _gated_bout():
    seats = (
        SeatRequirementV1("producer", "PRODUCER", ("propose",), ("State",)),
        SeatRequirementV1("selector", "SELECTOR", ("select",), ("Receipt",)),
    )
    definition = SwarmDefinitionV1("bout-advance", seats, _digest("a"))
    scenes = (
        SceneSpecV1("entry", "Offer one result.", ("producer",), ("PASS",), 2),
        SceneSpecV1(
            "terminal",
            "Close the bout.",
            ("selector",),
            ("FINDING",),
            1,
            terminal=True,
        ),
    )
    transitions = (
        SceneTransitionV1(
            "entry-terminal",
            "entry",
            "terminal",
            ("PASS",),
            ("gate_open",),
            0,
        ),
    )
    graph = SceneGraphV1("entry", scenes, transitions)
    profile = SwarmProfileV1(
        "bout-advance-profile",
        definition.definition_id,
        graph.graph_id,
        ("propose", "select"),
    )
    plan = LicensedWorkflowPlanV1(
        "bout-advance-plan",
        definition.skill_catalog_id,
        (
            NodeAssignmentV1("entry", "producer", "producer-agent", ("propose",), _digest("1")),
            NodeAssignmentV1("terminal", "selector", "selector-agent", ("select",), _digest("2")),
        ),
        ("propose", "select"),
    )
    packet = WorkPacketV1(
        "bout-advance",
        "entry",
        "Finish by the scheduler.",
        (),
        ("The terminal scene is reached.",),
        6,
        _DIGEST,
    )
    stop = StopConditionV1(max_scene_steps=6, max_dry_rounds=2, max_total_budget=6)
    scheduler = DeterministicSchedulerV1(definition, profile, graph, plan, stop)
    return scheduler, scheduler.start("bout-advance", packet), packet


class _Spy:
    def __init__(self, inner: DeterministicSchedulerV1) -> None:
        self.inner = inner
        self.graph = inner.graph
        self.stop = inner.stop
        self.plan = inner.plan
        self.steps: list[tuple[str, str, tuple[str, ...]]] = []
        self.results: list[object] = []

    def advance(self, state, result, progress):
        self.steps.append((state.current_scene_id, result.status, result.residual_codes))
        out = self.inner.advance(state, result, progress)
        self.results.append(out)
        return out


class _FixedAdvance:
    def __init__(self, inner: DeterministicSchedulerV1, outcome) -> None:
        self.graph = inner.graph
        self.stop = inner.stop
        self.outcome = outcome
        self.advances = 0

    def advance(self, state, result, progress):
        del state, result, progress
        self.advances += 1
        return self.outcome


def _calls_scheduler_directly(source: str) -> bool:
    return ".advance(" in source.replace("advance_bout(", "")


def _rust_stamp() -> str:
    text = _RUST.read_text(encoding="utf-8")
    start = text.index("fn build_final_swarm_state")
    end = text.index("fn finalize_ddc_and_governance", start)
    return text[start:end]


def test_finish_bout_returns_the_scheduler_result() -> None:
    scheduler, started, packet = _gated_bout()
    bare = AgentResultV1("bout_step", "PRODUCER", "entry", packet.packet_id, "PASS")
    held = scheduler.advance(started, bare, ProgressMeasureV1(changed_state=1)).unwrap()
    assert held.terminal_status == "HOLD"
    assert held.current_scene_id == "entry"

    spy = _Spy(scheduler)
    finished = finish_bout(spy, started, packet)
    assert finished.is_ok
    final = finished.unwrap()
    assert final is spy.results[-1].unwrap()
    assert final.terminal_status == "COMPLETED"
    assert final.current_scene_id == "terminal"
    assert ("entry", "PASS", ("gate_open",)) in spy.steps
    assert final.scene_steps == 2

    hold_state = replace(started, terminal_status="HOLD", state_id="")
    holder = _FixedAdvance(scheduler, Ok(hold_state))
    held_bout = finish_bout(holder, started, packet)
    assert held_bout.unwrap() is hold_state
    assert held_bout.unwrap().terminal_status == "HOLD"
    assert holder.advances == 1


def _host_ok() -> Ok:
    return Ok(
        WolandBoutOutcomeV1(
            receipt_id=None,
            selected_candidate_id="",
            disposition="COMPOST",
            consecration_state="OPEN",
            terminal_verdict="COMPOSTED",
            task_key="fixture_adapter",
            status="NOT_MEASURED",
        )
    )


def test_native_execute_bout_leaves_scheduling_to_the_rust_host(tmp_path, monkeypatch) -> None:
    seen = {}

    def host(*args, **kwargs):
        seen.update(kwargs)
        return _host_ok()

    monkeypatch.setattr(
        native_bout, "intelligence_path", lambda root, rel: tmp_path / "calls.jsonl"
    )
    monkeypatch.setattr(native_bout, "run_native_bout", host)
    result = native_bout.NativeBoutExecutionAdapter().execute_bout(
        WolandBoutRequestV1("Check the task", "fixture_adapter"),
        repo_root=tmp_path,
        learning_guidance="",
    )
    assert result.is_ok
    assert result.unwrap().status == "NOT_MEASURED"
    assert "scheduler_preflight" not in seen
    source = inspect.getsource(native_bout)
    assert "omega_engine_woland.stage" not in source
    assert "scheduler_preflight" not in source
    parity = json.loads(_FIXTURE.read_text(encoding="utf-8"))
    assert "Rust host alone" in parity["native_scheduler"]


