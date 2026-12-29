from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from typing import Any
import yaml
from omega_engine.moscow.operads.domain.capability_catalog_v1 import (
    CapabilityCatalogV1,
    decode_capability_catalog,
)
from .legacy.models import (
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STRICT_EXPLICIT,
    AgentSpecV1,
    LegacyEstateSnapshotV1,
    SkillOperationV1,
    SkillSpecV1,
    WorkflowEdgeV1,
    WorkflowNodeV1,
    WorkflowSpecV1,
    normalize_estate_path,
)
from .fs_reader_support import (
    FRONTMATTER_REGEX,
    _EXPLICIT_OPERATION_FIELDS,
    _canonical_source_digest,
    parse_skill_frontmatter,
    parse_skill_operation,
)


class ReadOnlyEstateFSReader:
    """Read-only adapter parsing canonical estate files without mutating them."""

    def __init__(self, root_dir: Path | None = None) -> None:
        self.root_dir = root_dir

    def _parse_frontmatter(self, text: str) -> dict[str, Any]:
        return parse_skill_frontmatter(text)

    def _capability_catalog(self, estate_root: Path) -> CapabilityCatalogV1:
        path = estate_root / "skill_operads" / "capability_catalog.v1.json"
        if not path.is_file():
            path = estate_root / "operad" / "capability_catalog.v1.json"
        if not path.is_file():
            raise FileNotFoundError(f"Capability catalog does not exist: {path}")
        return decode_capability_catalog(path.read_bytes())

    def _parse_skill_spec(
        self, *, skill_folder_name: str, file_path: str, content: str
    ) -> SkillSpecV1:
        meta = self._parse_frontmatter(content)
        name = meta.get("name", skill_folder_name)
        operation = parse_skill_operation(content, operation_id=name, require_explicit=False)
        return SkillSpecV1(
            skill_id=name,
            name=name,
            description=meta.get("description", ""),
            invocation=meta.get("invocation", "discipline"),
            operation=operation,
            family=name.split("-")[0] if "-" in name else "default",
            atoms=(),
            file_path=file_path,
            source_digest=_canonical_source_digest(content),
            authority_effect="None",
        )

    def _parse_agent_spec(self, *, agent_name: str, file_path: str, content: str) -> AgentSpecV1:
        meta = self._parse_frontmatter(content)
        name = meta.get("name", agent_name)
        raw_licensed_skills = meta.get("licensed_skills")
        raw_licensed_colours = meta.get("licensed_colours")
        if not isinstance(raw_licensed_skills, list) or not raw_licensed_skills:
            raise TypeError("agent licensed_skills must be a non-empty list")
        if not all((type(item) is str and item for item in raw_licensed_skills)):
            raise TypeError("agent licensed_skills must contain non-empty strings")
        if tuple(raw_licensed_skills) != tuple(sorted(set(raw_licensed_skills))):
            raise ValueError("agent licensed_skills must be sorted and unique")
        if not isinstance(raw_licensed_colours, list) or not raw_licensed_colours:
            raise TypeError("agent licensed_colours must be a non-empty list")
        if not all((type(item) is str and item for item in raw_licensed_colours)):
            raise TypeError("agent licensed_colours must contain non-empty strings")
        if tuple(raw_licensed_colours) != tuple(sorted(set(raw_licensed_colours))):
            raise ValueError("agent licensed_colours must be sorted and unique")
        if "skills" in meta:
            raise ValueError("legacy agent frontmatter key 'skills' is forbidden")
        raw_tools = meta.get("tools", ())
        if not isinstance(raw_tools, (list, tuple)):
            raise TypeError("agent tools must be a list or tuple")
        return AgentSpecV1(
            agent_id=name,
            name=name,
            description=meta.get("description", ""),
            model=meta.get("model", "opus"),
            licensed_skills=tuple(raw_licensed_skills),
            licensed_colours=tuple(raw_licensed_colours),
            tools=tuple(raw_tools),
            standalone=bool(meta.get("standalone", True)),
            file_path=file_path,
            source_digest=_canonical_source_digest(content),
            authority_effect="None",
        )

    def _parse_workflow_spec(
        self, *, default_id: str, file_path: str, content: str
    ) -> WorkflowSpecV1:
        data = json.loads(content)
        if not isinstance(data, dict):
            raise TypeError("workflow JSON must contain an object")
        workflow_id = data.get("workflow_id", default_id)
        raw_pipeline = data.get("pipeline", [])
        if not isinstance(raw_pipeline, list):
            raise TypeError("workflow pipeline must be a list")
        nodes: list[WorkflowNodeV1] = []
        for index, node in enumerate(raw_pipeline):
            if not isinstance(node, dict):
                raise TypeError("workflow pipeline entries must be objects")
            nodes.append(
                WorkflowNodeV1(
                    node_id=node.get("node_id", f"node_{index}"),
                    slot=int(node.get("slot", index)),
                    operation_id=node.get("operation", ""),
                    authority_effect="None",
                )
            )
        raw_edges = data.get("edges", [])
        if not isinstance(raw_edges, list):
            raise TypeError("workflow edges must be a list")
        edges: list[WorkflowEdgeV1] = []
        for edge in raw_edges:
            if not isinstance(edge, dict):
                raise TypeError("workflow edges must be objects")
            edges.append(
                WorkflowEdgeV1(
                    from_node=edge["from_node"], to_node=edge["to_node"], colour=edge["colour"]
                )
            )
        raw_source_colours = data.get("source_colours", ())
        if not isinstance(raw_source_colours, (list, tuple)):
            raise TypeError("workflow source_colours must be a list or tuple")
        workflow_name = data.get("name", workflow_id)
        if type(workflow_name) is not str:
            raise TypeError("workflow name must be a str")
        return WorkflowSpecV1(
            workflow_id=workflow_id,
            name=workflow_name,
            source_colours=tuple(raw_source_colours),
            target_colour=data.get("target_colour", ""),
            nodes=tuple(nodes),
            edges=tuple(edges),
            file_path=file_path,
            source_digest=_canonical_source_digest(content),
            authority_effect="None",
        )

    def read_skill_frontmatters(self, skills_dir: Path) -> Mapping[str, SkillSpecV1]:
        """Read only the exact skill entrypoints named by the sealed catalog."""
        if not skills_dir.exists() or not skills_dir.is_dir():
            raise FileNotFoundError(f"Skills directory does not exist: {skills_dir}")
        skills: dict[str, SkillSpecV1] = {}
        catalog = self._capability_catalog(skills_dir.parent)
        for declaration in catalog.skills:
            skill_md = skills_dir.parent / declaration.source_path
            content = skill_md.read_bytes().decode("utf-8")
            digest = _canonical_source_digest(content).removeprefix("sha256:")
            if digest != declaration.source_digest:
                raise ValueError(f"catalog source digest drift: {declaration.source_path}")
            skill = self._parse_skill_spec(
                skill_folder_name=skill_md.parent.name,
                file_path=skill_md.relative_to(skills_dir.parent).as_posix(),
                content=content,
            )
            if skill.skill_id in skills:
                raise ValueError(f"duplicate parsed skill id: {skill.skill_id}")
            skills[skill.skill_id] = skill
        return skills

    def read_agent_specs(self, agents_dir: Path) -> Mapping[str, AgentSpecV1]:
        """Read only the exact agent entrypoints named by the sealed catalog."""
        if not agents_dir.exists() or not agents_dir.is_dir():
            raise FileNotFoundError(f"Agents directory does not exist: {agents_dir}")
        agents: dict[str, AgentSpecV1] = {}
        catalog = self._capability_catalog(agents_dir.parent)
        for declaration in catalog.agents:
            agent_md = agents_dir.parent / declaration.source_path
            content = agent_md.read_bytes().decode("utf-8")
            digest = _canonical_source_digest(content).removeprefix("sha256:")
            if digest != declaration.source_digest:
                raise ValueError(f"catalog source digest drift: {declaration.source_path}")
            agent = self._parse_agent_spec(
                agent_name=agent_md.stem,
                file_path=agent_md.relative_to(agents_dir.parent).as_posix(),
                content=content,
            )
            if agent.agent_id in agents:
                raise ValueError(f"duplicate parsed agent id: {agent.agent_id}")
            agents[agent.agent_id] = agent
        return agents

    def read_workflow_specs(self, workflows_dir: Path) -> Mapping[str, WorkflowSpecV1]:
        """Discover and parse direct JSON workflow specifications."""
        if not workflows_dir.exists() or not workflows_dir.is_dir():
            raise FileNotFoundError(f"Workflows directory does not exist: {workflows_dir}")
        workflows: dict[str, WorkflowSpecV1] = {}
        for workflow_json in sorted(workflows_dir.glob("*.json")):
            workflow = self._parse_workflow_spec(
                default_id=workflow_json.stem,
                file_path=workflow_json.relative_to(workflows_dir.parent).as_posix(),
                content=workflow_json.read_bytes().decode("utf-8"),
            )
            if workflow.workflow_id in workflows:
                raise ValueError(f"duplicate parsed workflow id: {workflow.workflow_id}")
            workflows[workflow.workflow_id] = workflow
        return workflows

    def read_snapshot(
        self, snapshot: LegacyEstateSnapshotV1
    ) -> tuple[Mapping[str, SkillSpecV1], Mapping[str, AgentSpecV1], Mapping[str, WorkflowSpecV1]]:
        """Parse canonical WAS entries from an immutable in-memory snapshot."""
        skills: dict[str, SkillSpecV1] = {}
        agents: dict[str, AgentSpecV1] = {}
        workflows: dict[str, WorkflowSpecV1] = {}
        for raw_path, raw_bytes in sorted(snapshot.raw_files.items()):
            normalized = normalize_estate_path(raw_path)
            path = PurePosixPath(normalized)
            content = raw_bytes.decode("utf-8")
            if len(path.parts) >= 3 and path.parts[-3] == "skills" and (path.name == "SKILL.md"):
                skill = self._parse_skill_spec(
                    skill_folder_name=path.parts[-2], file_path=path.as_posix(), content=content
                )
                if skill.skill_id in skills:
                    raise ValueError(f"duplicate parsed skill id: {skill.skill_id}")
                skills[skill.skill_id] = skill
            elif len(path.parts) >= 2 and path.parts[-2] == "agents" and (path.suffix == ".md"):
                agent = self._parse_agent_spec(
                    agent_name=path.stem, file_path=path.as_posix(), content=content
                )
                if agent.agent_id in agents:
                    raise ValueError(f"duplicate parsed agent id: {agent.agent_id}")
                agents[agent.agent_id] = agent
            elif (
                len(path.parts) >= 2 and path.parts[-2] == "workflows" and (path.suffix == ".json")
            ):
                workflow = self._parse_workflow_spec(
                    default_id=path.stem, file_path=path.as_posix(), content=content
                )
                if workflow.workflow_id in workflows:
                    raise ValueError(f"duplicate parsed workflow id: {workflow.workflow_id}")
                workflows[workflow.workflow_id] = workflow
        return (skills, agents, workflows)

    def write(self, *args: Any, **kwargs: Any) -> None:
        """Fail closed on all write attempts."""
        raise PermissionError(
            "WAS shadow package is strictly read-only: writing to estate is prohibited."
        )
