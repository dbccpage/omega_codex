from __future__ import annotations

import json
import re
from dataclasses import replace
from pathlib import Path
from uuid import uuid4
import yaml
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnRequestV1
from omega_engine_woland.domain.providers.types import BudgetExceeded, ProviderConfigError
from omega_engine_woland.runtime import advance_bout, finish_bout, stage_scheduler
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
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    EvaluationCase,
    EvaluationObservation,
    FileChange,
    LearningBlocked,
    LearningCandidate,
    artifact_text_digest,
    canonical,
    digest,
)
from .git_learning import git_blob, safe_path
from .agent_learning_support import call_parent, compile_workflow_graph, reply_json
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError


class ArtifactRuntime:
    """Load admitted instruction artifacts and run their actual parent executor."""

    def __init__(self, root: Path, executor, context, *, deployed_ref: str | None = None):
        self.root, self.executor, self.context = (root, executor, context)
        self.deployed_ref = deployed_ref
        self.invoked: list[str] = []
        self.last_status = "HOLD"

    def _read(self, artifact: str) -> str:
        path = safe_path(self.root, artifact)
        if self.deployed_ref:
            expected = git_blob(self.root, f"{self.deployed_ref}:{artifact}")
            if artifact_text_digest(path.read_bytes()) != artifact_text_digest(expected):
                raise LearningBlocked("UNREVIEWED_ARTIFACT_DEPENDENCY")
        return path.read_text(encoding="utf-8")

    def _turn(self, artifact: str, instructions: str, prompt: str, seat="autop_artifact") -> str:
        reply = call_parent(
            self.executor,
            self.context,
            seat=seat,
            prompt=instructions
            + "\nTask:\n"
            + prompt
            + '\nReturn JSON {"output":"your answer","status":"PASS or HOLD or REFUSE"} in a json fence.',
        )
        wire = reply_json(reply)
        if type(wire.get("output")) is not str:
            raise AutopoiesisError("LEARNING_REPLY_INVALID", "Artifact output must be text")
        if wire.get("status") not in {"PASS", "HOLD", "REFUSE"}:
            raise AutopoiesisError(
                "LEARNING_REPLY_INVALID", "Artifact requires an explicit execution status"
            )
        self.last_status = wire["status"]
        self.invoked.append(artifact)
        return wire["output"]

    def _authorize_agent_slice(self, artifact: str, metadata: dict) -> None:
        relative = artifact.replace("\\", "/")
        prefix = "omega_engine_operads/agents/"
        if not relative.startswith(prefix) or not relative.endswith(".md"):
            raise LearningBlocked("AGENT_IDENTITY_UNBOUND")
        agent_id = Path(relative).stem
        if metadata.get("name") != agent_id or not agent_id:
            raise LearningBlocked("AGENT_IDENTITY_UNBOUND")
        skills = metadata.get("licensed_skills")
        colours = metadata.get("licensed_colours")
        if (
            type(skills) is not list
            or type(colours) is not list
            or not skills
            or not colours
            or any(type(item) is not str or not item for item in [*skills, *colours])
        ):
            raise LearningBlocked("AGENT_LICENSE_REFUSED")
        from omega_engine.moscow.operads.domain.ddc_execution.constants import ADMITTED_FINITE_COLOURS
        from omega_engine.moscow.operads.infrastructure.ddc_execution.registry import FileOperadRegistry

        try:
            registry = FileOperadRegistry(self.root)
            agents = registry._agents()
        except (OSError, AutopoiesisError, LearningBlocked):
            raise
        except Exception as exc:
            raise LearningBlocked("AGENT_LICENSE_UNAVAILABLE") from exc
        record = agents.get(agent_id)
        declared = record.get("sub_operad") if isinstance(record, dict) else None
        if not isinstance(declared, list):
            raise LearningBlocked("AGENT_LICENSE_REFUSED")
        admitted = set(ADMITTED_FINITE_COLOURS)
        if any(colour not in admitted or colour not in declared for colour in colours):
            raise LearningBlocked("AGENT_LICENSE_REFUSED")
        for skill in skills:
            if registry.check_agent_license(agent_id, skill).is_err:
                raise LearningBlocked("AGENT_LICENSE_REFUSED")
            if registry.resolve_operation(skill).is_err:
                raise LearningBlocked("AGENT_LICENSE_REFUSED")

    def agent(self, artifact: str, prompt: str) -> str:
        path = safe_path(self.root, artifact)
        text = self._read(artifact)
        parts = text.split("---", 2)
        if len(parts) != 3 or parts[0].strip():
            raise AutopoiesisError("LEARNING_ARTIFACT_INVALID", "Agent frontmatter missing")
        metadata = yaml.safe_load(parts[1])
        if type(metadata) is not dict:
            raise AutopoiesisError(
                "LEARNING_ARTIFACT_INVALID", "Agent frontmatter must be a mapping"
            )
        if metadata.get("tools", []) != []:
            raise LearningBlocked("AGENT_CAPABILITY_BINDING_UNAVAILABLE")
        skills = metadata.get("licensed_skills", [])
        if not skills or not metadata.get("licensed_colours"):
            raise AutopoiesisError(
                "LEARNING_ARTIFACT_INVALID", "Agent requires a bounded skill and colour licence"
            )
        self._authorize_agent_slice(artifact, metadata)
        instructions = parts[2]
        for skill in skills:
            skill_path = f"omega_engine_operads/skills/{skill}/SKILL.md"
            instructions += "\n" + self._read(skill_path)
            self.invoked.append(skill_path)
        return self._turn(artifact, instructions, prompt, seat=path.stem.replace("-", "_"))

    def run(self, kind: str, artifact: str, prompt: str) -> EvaluationObservation:
        path = safe_path(self.root, artifact)
        if not path.exists():
            output = self._turn("baseline", "", prompt)
        elif kind == "AGENT":
            output = self.agent(artifact, prompt)
        elif kind == "WORKFLOW":
            output = self.workflow(artifact, prompt)
        else:
            output = self._turn(artifact, self._read(artifact), prompt)
        return EvaluationObservation(output, tuple(self.invoked))

    def workflow(self, artifact: str, prompt: str) -> str:
        wire = json.loads(self._read(artifact))
        graph = SceneGraphV1.from_dict(wire["graph"])
        seats = wire["seats"]
        requirements = tuple(
            (
                SeatRequirementV1(
                    seat_id=seat,
                    trust_domain=info["trust_domain"],
                    required_operations=("execute",),
                    required_colours=("State",),
                    independent_from=tuple(info.get("independent_from", ())),
                )
                for seat, info in sorted(seats.items())
            )
        )
        catalog_id = "sha256:" + digest(seats)
        definition = SwarmDefinitionV1(wire["name"], requirements, catalog_id)
        profile = SwarmProfileV1(
            wire["name"], definition.definition_id, graph.graph_id, ("execute",)
        )
        assignments = tuple(
            (
                NodeAssignmentV1(
                    scene.scene_id,
                    seat,
                    "agent_" + digest(seats[seat]["agent"])[:12],
                    ("execute",),
                    catalog_id,
                )
                for scene in graph.scenes
                for seat in scene.required_seat_ids
            )
        )
        plan = LicensedWorkflowPlanV1(
            plan_name=wire["name"],
            catalog_id=catalog_id,
            assignments=assignments,
            normalized_operation_ids=("execute",),
        )
        limit = wire["max_steps"]
        scheduler = stage_scheduler(
            definition, profile, graph, plan, StopConditionV1(limit, limit, limit)
        )
        packet = WorkPacketV1(
            "autop_workflow",
            graph.entry_scene_id,
            prompt,
            (),
            ("Execute the declared workflow",),
            limit,
            catalog_id,
        )
        state = scheduler.start("autop_workflow", packet)
        output = ""
        while state.terminal_status == "RUNNING":
            scene = next((s for s in graph.scenes if s.scene_id == state.current_scene_id))
            outputs = []
            statuses = []
            for seat in scene.required_seat_ids:
                outputs.append(
                    self.agent(seats[seat]["agent"], prompt + "\nPrevious scene:\n" + output)
                )
                statuses.append(self.last_status)
            output = "\n".join(outputs)
            assignment = next((a for a in assignments if a.scene_id == scene.scene_id))
            status = "REFUSE" if "REFUSE" in statuses else "HOLD" if "HOLD" in statuses else "PASS"
            result = AgentResultV1(
                assignment.agent_id,
                seats[assignment.seat_id]["trust_domain"],
                scene.scene_id,
                packet.packet_id,
                status,
                (),
                (),
            )
            moved = scene.terminal or any(
                (
                    edge.source_scene_id == scene.scene_id
                    and status in edge.trigger_statuses
                    and (not edge.residual_codes)
                    and (edge.target_scene_id != scene.scene_id)
                    for edge in graph.transitions
                )
            )
            advanced = advance_bout(
                scheduler, state, result, ProgressMeasureV1(changed_state=int(moved))
            )
            if advanced.is_err:
                raise LearningBlocked(advanced.unwrap_err().code)
            state = advanced.unwrap()
        if state.terminal_status != "COMPLETED":
            raise LearningBlocked("WORKFLOW_" + state.terminal_status)
        self.invoked.append(artifact)
        return output
