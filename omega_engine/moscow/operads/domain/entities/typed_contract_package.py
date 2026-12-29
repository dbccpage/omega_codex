"""A compiled, declaration-only package over existing OEWAS domain types."""

from __future__ import annotations

from dataclasses import dataclass

from ..anti_skills.anti_skill_v2 import AntiSkillFixtureBankV1, AntiSkillSpecV2
from ..capability_catalog_v1 import CapabilityCatalogV1
from ..prompt_hierarchy.models import PromptTreeNode
from .operation_v3 import OperationV3
from .skill_document_v3 import SkillDocumentV3


@dataclass(frozen=True, slots=True)
class CompiledTypedPackageV1:
    contracts_digest: str
    catalog: CapabilityCatalogV1
    operations: tuple[OperationV3, ...]
    documents: tuple[SkillDocumentV3, ...]
    anti_spec: AntiSkillSpecV2
    fixture_bank: AntiSkillFixtureBankV1
    packages: tuple[tuple[str, bytes], ...]
    prompt_attachments: tuple[PromptTreeNode, ...] = ()
    guidance_documents: tuple[SkillDocumentV3, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.contracts_digest, str) or not self.contracts_digest.strip():
            raise TypeError("contracts_digest must be a non-empty string")

        ops_tuple = tuple(self.operations)
        for i, op in enumerate(ops_tuple):
            if not isinstance(op, OperationV3):
                raise TypeError(f"operations[{i}] must be OperationV3, got {type(op).__name__}")
        object.__setattr__(self, "operations", ops_tuple)

        docs_tuple = tuple(self.documents)
        for i, doc in enumerate(docs_tuple):
            if not isinstance(doc, SkillDocumentV3):
                raise TypeError(f"documents[{i}] must be SkillDocumentV3, got {type(doc).__name__}")
        object.__setattr__(self, "documents", docs_tuple)

        pkgs_tuple = tuple((pkg[0], pkg[1]) for pkg in self.packages)
        for i, pkg in enumerate(pkgs_tuple):
            if not isinstance(pkg[0], str) or not isinstance(pkg[1], bytes):
                raise TypeError(f"packages[{i}] must be tuple[str, bytes], got {pkg!r}")
        object.__setattr__(self, "packages", pkgs_tuple)

        prompts_tuple = tuple(self.prompt_attachments)
        for i, prompt in enumerate(prompts_tuple):
            if not isinstance(prompt, PromptTreeNode):
                raise TypeError(f"prompt_attachments[{i}] must be PromptTreeNode, got {type(prompt).__name__}")
        object.__setattr__(self, "prompt_attachments", prompts_tuple)

        guidance_tuple = tuple(self.guidance_documents)
        for i, g_doc in enumerate(guidance_tuple):
            if not isinstance(g_doc, SkillDocumentV3):
                raise TypeError(f"guidance_documents[{i}] must be SkillDocumentV3, got {type(g_doc).__name__}")
        object.__setattr__(self, "guidance_documents", guidance_tuple)

    @property
    def all_documents(self) -> tuple[SkillDocumentV3, ...]:
        """All selectable instructions; ``documents`` preserves the original audit pair."""
        return self.documents + self.guidance_documents


__all__ = ["CompiledTypedPackageV1"]
