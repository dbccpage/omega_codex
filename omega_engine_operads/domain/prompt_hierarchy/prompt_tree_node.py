"""Immutable prompt-node snapshot in the Prompt Hierarchy bounded context.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from .anti_op_binding import AntiOpBinding
from .antibody_binding import AntibodyBinding
from .immune_fence_binding import ImmuneFenceBinding
from .operad_prompt_binding import OperadPromptBinding
from .prompt_uri import PromptUri


@dataclass(frozen=True)
class PromptTreeNode:
    """A node in the prompt hierarchy tree with attached negative-governance fences."""

    uri: PromptUri
    title: str
    description: str = ""
    anti_ops: tuple[AntiOpBinding, ...] = ()
    antibodies: tuple[AntibodyBinding, ...] = ()
    source_file: str | None = None
    authority_effect: str = "None"
    immune_fence: ImmuneFenceBinding | None = None
    operad_binding: OperadPromptBinding | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.uri, PromptUri):
            raise ValueError("Prompt node requires a validated PromptUri")
        if type(self.title) is not str or not self.title.strip():
            raise ValueError("Prompt node requires a nonempty title")
        for name, item_type in (("anti_ops", AntiOpBinding), ("antibodies", AntibodyBinding)):
            values = getattr(self, name)
            if not isinstance(values, (tuple, list)) or any(not isinstance(v, item_type) for v in values):
                raise ValueError(f"Invalid prompt node {name}")
            object.__setattr__(self, name, tuple(values))
        if self.operad_binding is not None and not isinstance(self.operad_binding, OperadPromptBinding):
            raise ValueError("Invalid prompt node operad_binding")
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")


__all__ = ["PromptTreeNode"]
