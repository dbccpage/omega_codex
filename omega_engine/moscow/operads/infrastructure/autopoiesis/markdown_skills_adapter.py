"""Markdown proposed skills register adapter.

Manages recording newly mined skill proposals into:
  omega_engine_operads/skills/ooutwire/proposed_skills_register.md

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from ..fs.fs_text_store import FsTextStore

from omega_engine.moscow.operads.domain.autopoiesis.entities import MinedSkillProposal
from omega_engine.moscow.operads.domain.autopoiesis.ports import SkillsRegisterPort

_ENTRY_RE = re.compile(r"### Entry (\d+):\s*`([^`]+)`")


class MarkdownSkillsAdapter(SkillsRegisterPort):
    """File adapter for reading and appending to proposed_skills_register.md."""

    def __init__(self, register_path: Path | str) -> None:
        self.register_path = Path(register_path).resolve()
        self.store = FsTextStore(self.register_path.parent)

    def load_proposed_skills(self) -> Result[Sequence[str], AutopoiesisError]:
        """Loads all existing skill IDs from the register."""
        read = self.store.read(self.register_path.name)
        if read.is_err:
            return Err(AutopoiesisError("SKILLS_REGISTER_READ_FAILED", read.error.message))
        return Ok([match[1] for match in _ENTRY_RE.findall(read.value or "")])

    def _get_next_entry_number(self, text: str) -> int:
        matches = _ENTRY_RE.findall(text)
        if not matches:
            return 1
        nums = [int(m[0]) for m in matches]
        return max(nums) + 1

    def append_skill_proposals(
        self, proposals: Sequence[MinedSkillProposal]
    ) -> Result[int, AutopoiesisError]:
        """Appends new unique skill proposals to the register."""
        read = self.store.read(self.register_path.name)
        if read.is_err:
            return Err(AutopoiesisError("SKILLS_REGISTER_READ_FAILED", read.error.message))
        if read.value is None:
            return Err(AutopoiesisError("SKILLS_REGISTER_MISSING", "Skills register is absent"))
        text = read.value
        existing_skills = {match[1] for match in _ENTRY_RE.findall(text)}
        next_num = self._get_next_entry_number(text)

        new_entries = []
        for prop in proposals:
            if prop.skill_id in existing_skills:
                continue
            entry_str = (
                f"\n### Entry {next_num:04d}: `{prop.skill_id}`\n"
                f"- **Title:** {prop.title}\n"
                f"- **Lead Council:** `{prop.lead_council}`\n"
                f"- **Status:** `PENDING_REVIEW`\n"
                f"- **Confidence:** `{prop.confidence}`\n"
                f"- **Origin Role:** `{prop.origin_agent_role}`\n"
                f"- **Scope:** {prop.scope}\n"
                f"- **AuthorityEffect:** {prop.authority_effect}\n"
            )
            new_entries.append(entry_str)
            existing_skills.add(prop.skill_id)
            next_num += 1

        if not new_entries:
            return Ok(0)

        # Append before closing summary if present, or at the end
        updated_text = text.rstrip() + "\n" + "".join(new_entries) + "\n"
        written = self.store.write(self.register_path.name, updated_text)
        if written.is_err:
            return Err(
                AutopoiesisError(
                    "SKILLS_REGISTER_WRITE_FAILED",
                    written.error.message,
                    partial={
                        "proposed_skill_ids": sorted(existing_skills),
                        "applied": written.error.applied,
                    },
                )
            )
        return Ok(len(new_entries))
