"""Exact-type identities for a bout. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class SubjectKind(str, Enum):
    CODE = "code"
    TEST = "test"
    AGENT = "agent"
    SKILL = "skill"
    RULE = "rule"
    COUNCIL_MEMBER = "council_member"


class ProbeId(str, Enum):
    VACUOUS_TEST = "vacuous_test"
    AUTHORITY_FRONTMATTER = "authority_frontmatter"
    DOSSIER_BINDING = "dossier_binding"
    DOMAIN_IMPORT_BOUNDARY = "domain_import_boundary"


class FindingCode(str, Enum):
    VACUOUS_TEST = "VACUOUS_TEST"
    UNDECLARED_AUTHORITY = "UNDECLARED_AUTHORITY"
    AUTHORITY_MINT = "AUTHORITY_MINT"
    UNBOUND_DOSSIER = "UNBOUND_DOSSIER"
    OUTER_IMPORT = "OUTER_IMPORT"


class RepairClass(str, Enum):
    ADD_ASSERTION = "add_assertion"
    DECLARE_AUTHORITY_NONE = "declare_authority_none"
    BIND_DOSSIER = "bind_dossier"
    REMOVE_OUTER_IMPORT = "remove_outer_import"


def _exact_eq(left: object, right: object, value: object) -> bool:
    if type(left) is not type(right):
        return False
    return getattr(right, "value") == value


@dataclass(frozen=True, slots=True)
class ContentDigest:
    value: str

    def __post_init__(self) -> None:
        if type(self.value) is not str or not self.value.startswith("sha256:"):
            raise ValueError("ContentDigest must start with 'sha256:'")
        hex_part = self.value[len("sha256:") :]
        if len(hex_part) != 64 or any(ch not in "0123456789abcdef" for ch in hex_part):
            raise ValueError("ContentDigest must be lowercase sha256 hex")

    def __eq__(self, other: object) -> bool:
        return _exact_eq(self, other, self.value)

    def __hash__(self) -> int:
        return hash((type(self), self.value))


@dataclass(frozen=True, slots=True)
class BoutId:
    value: str

    def __post_init__(self) -> None:
        if type(self.value) is not str or not self.value.startswith("sha256:"):
            raise ValueError("BoutId must start with 'sha256:'")

    def __eq__(self, other: object) -> bool:
        return _exact_eq(self, other, self.value)

    def __hash__(self) -> int:
        return hash((type(self), self.value))
