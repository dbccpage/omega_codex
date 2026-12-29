from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import (
    KINDS,
    LEARNER_VERSION,
    OUTCOMES,
    artifact_text_digest,
    canonical,
    digest,
)
from .file_change import FileChange


@dataclass(frozen=True)
class LearningCandidate:
    kind: str
    artifact_id: str
    lesson: str
    rationale: str
    changes: tuple[FileChange, ...]
    evaluation_id: str
    motivating_case: str
    source_hashes: tuple[str, ...]
    trigger_terms: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.changes, (tuple, list)):
            raise TypeError("changes must be a sequence of FileChange")
        frozen_changes = tuple(
            c if isinstance(c, FileChange) else FileChange(c["path"], c["content"])
            for c in self.changes
        )
        object.__setattr__(self, "changes", frozen_changes)
        object.__setattr__(self, "trigger_terms", tuple(self.trigger_terms))
        object.__setattr__(self, "source_hashes", tuple(self.source_hashes))

        if self.kind not in KINDS or not all(
            (self.artifact_id, self.lesson, self.evaluation_id, self.motivating_case)
        ):
            raise ValueError("invalid learning candidate")
        if not self.changes or len({c.path for c in self.changes}) != len(self.changes):
            raise ValueError("candidate needs unique file changes")
        if self.artifact_id not in {c.path for c in self.changes}:
            raise ValueError("artifact must be one of the changed files")
        if any((type(c.path) is not str or type(c.content) is not str for c in self.changes)):
            raise ValueError("file changes must contain strings")
        prefixes = {
            "RULE": "omega_engine_operads/rules/",
            "SKILL": "omega_engine_operads/skills/",
            "AGENT": "omega_engine_operads/agents/",
            "WORKFLOW": "omega_engine/moscow/operads/domain/autopoiesis/profiles/",
        }
        if self.kind in prefixes and (not self.artifact_id.startswith(prefixes[self.kind])):
            raise ValueError("artifact kind and canonical path disagree")
        if not self.trigger_terms or any(
            (type(t) is not str or len(t.strip()) < 3 for t in self.trigger_terms)
        ):
            raise ValueError("candidate needs explicit, nonempty retrieval trigger terms")

    @property
    def lesson_id(self) -> str:
        return digest({"kind": self.kind, "lesson": " ".join(self.lesson.casefold().split())})

    @property
    def candidate_id(self) -> str:
        content = asdict(self)
        content.pop("source_hashes")
        content.pop("rationale")
        return digest(content)
