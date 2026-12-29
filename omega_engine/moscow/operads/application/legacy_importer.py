"""Legacy stack importer application service.

Ingests legacy AGENTS.md rules and skills/*/SKILL.md directories into
colour-typed operadic operations with token diet estimates and
thymus-screened central tolerance.

AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any, Sequence

import yaml

from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import (
    CandidateDetector,
    DetectorRule,
    NormalizedMatcher,
)
from omega_engine.moscow.operads.domain.operad.skill_source_port import SkillSourcePort
from omega_engine.moscow.operads.domain.skill_garden.imported_skill import ImportedSkill
from omega_engine.moscow.operads.domain.skill_garden.imported_stack import ImportedStack
from omega_engine.moscow.operads.domain.skill_garden.skill_definition import SkillDefinition
from omega_engine.moscow.operads.domain.skill_garden.typed_op import TypedOp
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

_DENY_PATTERN = re.compile(r"deny:\s*`([^`]+)`")
_INTERPRETED_KEYS = frozenset({"name", "description", "in_colour", "out_colour", "idempotent", "deny"})
_BULLET_PATTERN = re.compile(r"^\s*[-*]\s+(.*\S)\s*$")


class LegacyStackImporter:
    """Application use-case for ingesting legacy markdown skill stacks into operad models."""

    def __init__(
        self,
        thymus_gate: Any | None = None,
        admitted_skills: set[str] | None = None,
    ) -> None:
        self._thymus_gate = thymus_gate
        self._admitted_skills: set[str] = set(admitted_skills) if admitted_skills else set()

    @property
    def admitted_skills(self) -> frozenset[str]:
        return frozenset(self._admitted_skills)

    def parse_skill_markdown(
        self,
        md: str,
        thymus_gate: Any | None = None,
    ) -> Result[SkillDefinition, Refusal]:
        """Parse raw skill markdown with YAML frontmatter into a SkillDefinition.

        Returns:
            Ok(SkillDefinition) on successful parse and screening.
            Err(Refusal) on empty markdown, missing/malformed frontmatter, unsafe regex,
            or autoimmune apoptosis.
        """
        if not md or not md.strip():
            return Err(Refusal(code="EMPTY_SKILL", message="Skill markdown cannot be empty"))

        normalized_md = md.replace("\r\n", "\n")
        if not normalized_md.startswith("---\n"):
            return Err(Refusal(code="MISSING_FRONTMATTER", message="YAML frontmatter block required"))

        after_first = normalized_md[4:]
        if "\n---\n" in after_first:
            head, _, body = after_first.partition("\n---\n")
        elif after_first.endswith("\n---"):
            head = after_first[:-4]
            body = ""
        elif after_first == "---":
            head = ""
            body = ""
        else:
            return Err(Refusal(code="MISSING_FRONTMATTER", message="YAML frontmatter block required"))

        try:
            meta = yaml.safe_load(head)
            if meta is None:
                meta = {}
            elif not isinstance(meta, dict):
                return Err(Refusal(code="MALFORMED_FRONTMATTER", message="YAML frontmatter must be a mapping"))
        except (yaml.YAMLError, ValueError, TypeError) as err:
            return Err(Refusal(code="MALFORMED_FRONTMATTER", message=f"YAML decode failure: {err}"))

        name = str(meta.get("name", "unnamed_skill")).strip()
        if not name:
            name = "unnamed_skill"

        if name in self._admitted_skills:
            return Err(Refusal(code="DUPLICATE_SKILL_REFUSED", message=f"Skill '{name}' is already admitted"))

        in_colour = str(meta.get("in_colour", "RawDraft"))
        out_colour = str(meta.get("out_colour", "NormalizedWire"))
        raw_idem = meta.get("idempotent", False)
        if isinstance(raw_idem, bool):
            is_idempotent = raw_idem
        elif isinstance(raw_idem, str) and raw_idem.strip().casefold() in ("true", "false"):
            is_idempotent = raw_idem.strip().casefold() == "true"
        else:
            return Err(
                Refusal(
                    code="MALFORMED_FRONTMATTER",
                    message=f"idempotent must be a boolean or 'true'/'false', got {raw_idem!r}",
                )
            )

        raw_deny = meta.get("deny", [])
        if isinstance(raw_deny, str):
            deny_list = [raw_deny]
        elif isinstance(raw_deny, (list, tuple)):
            deny_list = [str(p) for p in raw_deny]
        elif raw_deny is None:
            deny_list = []
        else:
            return Err(Refusal(code="MALFORMED_FRONTMATTER", message="deny must be a string or a list of strings"))

        # Extract any embedded deny: `...` patterns from the body prose
        for body_pat in _DENY_PATTERN.findall(body):
            if body_pat not in deny_list:
                deny_list.append(body_pat)

        deny_patterns = tuple(deny_list)

        # Screen deny patterns for ReDoS and safe complexity bounds
        for pat in deny_patterns:
            try:
                compile_safe_pattern(pat)
            except UnsafePatternRefusal:
                return Err(Refusal(code="SKILL_ADMISSION_REFUSED", message=f"UNSAFE_PATTERN: {pat}"))

        # Screen against central tolerance via ThymusGate if active
        gate = thymus_gate or self._thymus_gate
        if gate is not None:
            matcher = NormalizedMatcher()
            for n, pat in enumerate(deny_patterns, 1):
                if hasattr(gate, "evaluate_rule"):
                    rule = DetectorRule(
                        rule_id=f"{name}:deny:{n}",
                        target_epitope="skill",
                        match_pattern=pat,
                        matcher_id=matcher.matcher_id,
                    )
                    eval_res = gate.evaluate_rule(rule, matcher=matcher)
                    if not eval_res.is_admitted:
                        return Err(
                            Refusal(
                                code="SKILL_ADMISSION_REFUSED",
                                message=f"AUTOIMMUNE_APOPTOSIS: {eval_res.rationale}",
                            )
                        )
                elif hasattr(gate, "evaluate_candidate"):
                    cand_res = gate.evaluate_candidate(CandidateDetector(pat))
                    if not cand_res.self_tolerant:
                        return Err(
                            Refusal(
                                code="SKILL_ADMISSION_REFUSED",
                                message=f"AUTOIMMUNE_APOPTOSIS: pattern '{pat}' reacted with self fixture",
                            )
                        )

        # Ceiling UTF-8 token cost estimate: -(-bytes // 4)
        token_cost = max(0, -(-len(md.encode("utf-8")) // 4))
        prompt_digest = hashlib.sha256(" ".join(body.split()).casefold().encode("utf-8")).hexdigest()

        self._admitted_skills.add(name)

        return Ok(
            SkillDefinition(
                name=name,
                description=str(meta.get("description", "")),
                body=body,
                in_colour=in_colour,
                out_colour=out_colour,
                deny_patterns=deny_patterns,
                is_idempotent=is_idempotent,
                token_cost=token_cost,
                path="",
                prompt_digest=prompt_digest,
                metadata=tuple(
                    (str(k), json.dumps(v, sort_keys=True, default=str, ensure_ascii=True))
                    for k, v in sorted(meta.items(), key=lambda kv: str(kv[0]))
                    if k not in _INTERPRETED_KEYS
                ),
            )
        )

    def import_from_text(
        self,
        rules_text: str,
        skill_contents: Sequence[tuple[str, str, str]] = (),
        thymus_gate: Any | None = None,
    ) -> Result[ImportedStack, Refusal]:
        """Ingest plain text rules and skill tuples into an ImportedStack."""
        prose_rules = [
            m.group(1) for line in rules_text.splitlines() if (m := _BULLET_PATTERN.match(line))
        ]

        refused: list[dict[str, Any]] = []
        admitted_guards: list[Any] = []
        gate = thymus_gate or self._thymus_gate

        # Screen bullet / embedded deny rules from rules_text
        for n, pat in enumerate(_DENY_PATTERN.findall(rules_text), 1):
            rule_id = f"AGENTS:deny:{n}"
            try:
                compile_safe_pattern(pat)
            except UnsafePatternRefusal as err:
                refused.append({"rule_id": rule_id, "pattern": pat, "code": err.code})
                continue

            if gate is not None and hasattr(gate, "evaluate_candidate"):
                cand_res = gate.evaluate_candidate(CandidateDetector(pat))
                if not cand_res.self_tolerant:
                    refused.append({"rule_id": rule_id, "pattern": pat, "code": "AUTOIMMUNE_APOPTOSIS"})
                    continue

            admitted_guards.append(
                DetectorRule(
                    rule_id=rule_id,
                    target_epitope="AGENTS",
                    match_pattern=pat,
                )
            )

        imported_skills: list[ImportedSkill] = []
        candidate_ops: list[TypedOp] = []
        total_tokens = max(0, -(-len(rules_text.encode("utf-8")) // 4))

        for name, desc, body in skill_contents:
            cost = max(0, -(-len(body.encode("utf-8")) // 4))
            total_tokens += cost
            p_digest = hashlib.sha256(" ".join(body.split()).casefold().encode("utf-8")).hexdigest()
            skill = ImportedSkill(
                name=name,
                description=desc,
                body=body,
                path="",
                token_cost=cost,
                prompt_digest=p_digest,
                in_colour="Contract",
                out_colour="Contract",
            )
            imported_skills.append(skill)
            candidate_ops.append(skill.as_op())

        return Ok(
            ImportedStack(
                rules_text=rules_text,
                prose_rules=tuple(prose_rules),
                admitted_guards=tuple(admitted_guards),
                skills=tuple(imported_skills),
                candidate_ops=tuple(candidate_ops),
                total_token_cost=total_tokens,
                refused_rules=tuple(refused),
            )
        )

    def import_from_sources(
        self,
        root: str,
        source_port: SkillSourcePort,
        thymus_gate: Any | None = None,
    ) -> Result[ImportedStack, Refusal]:
        """Ingest legacy skill stack using an injected read-only SkillSourcePort."""
        rule_files = ("AGENTS.md", ".cursorrules")
        rules_text = ""
        for rule_file in rule_files:
            rule_path = f"{root.rstrip('/')}/{rule_file}"
            read_res = source_port.read_text(rule_path)
            if read_res.is_ok:
                rules_text = read_res.unwrap()
                break

        disc_res = source_port.discover(root, "SKILL.md")
        if disc_res.is_err:
            return Err(Refusal(code="DISCOVERY_FAILED", message=str(disc_res.error)))

        skill_contents: list[tuple[str, str, str]] = []
        for path in disc_res.unwrap():
            content_res = source_port.read_text(path)
            if content_res.is_err:
                continue
            text = content_res.unwrap()
            parsed_res = self.parse_skill_markdown(text, thymus_gate=thymus_gate)
            if parsed_res.is_ok:
                s = parsed_res.unwrap()
                skill_contents.append((s.name, s.description, s.body))

        return self.import_from_text(rules_text, skill_contents, thymus_gate=thymus_gate)
