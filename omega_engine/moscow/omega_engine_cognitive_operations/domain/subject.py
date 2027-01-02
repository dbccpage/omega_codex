"""Subject admission and containment. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import ContentDigest, SubjectKind

DOSSIER_PREFIX = (
    "omega_engine_cognitive_operations/documentation/special_access_programs/"
    "ana_000_forms_council_members/"
)
_OUTER_LAYERS = ("use_cases", "infrastructure", "controllers", "frontend")


@dataclass(frozen=True, slots=True, eq=True)
class Subject:
    kind: SubjectKind
    path: str
    digest: ContentDigest


def normalize_path(raw: str) -> Result[str, Refusal]:
    if type(raw) is not str or raw == "":
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "path must be a repo-relative string"))
    if "://" in raw or raw.startswith("http"):
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "URLs are outside containment"))
    if raw.startswith("\\\\") or raw.startswith("//"):
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "UNC paths are outside containment"))
    if raw.startswith("/") or (len(raw) >= 2 and raw[1] == ":"):
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "absolute paths are outside containment"))
    parts = raw.replace("\\", "/").split("/")
    if any(part in ("", ".", "..") for part in parts):
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "path escapes the checkout"))
    return Ok("/".join(parts))


def _allows(kind: SubjectKind, path: str) -> bool:
    if kind is SubjectKind.CODE:
        if path.startswith("omega_engine/crates_rs/") and path.endswith(".rs"):
            return True
        head, sep, _rest = path.partition("/")
        return bool(sep) and head.startswith("omega_engine_") and path.endswith(".py")
    if kind is SubjectKind.TEST:
        return path.endswith(".py") and (path.startswith("tests/") or "/tests/" in path)
    if kind is SubjectKind.AGENT:
        return path.startswith(".agents/agents/") and path.endswith(".md")
    if kind is SubjectKind.SKILL:
        return path.startswith(".agents/skills/") and path.endswith("/SKILL.md")
    if kind is SubjectKind.RULE:
        return path.endswith(".md") and (
            path.startswith(".grok/rules/") or path.startswith(".claude/rules/")
        )
    if kind is SubjectKind.COUNCIL_MEMBER:
        rest = path[len(DOSSIER_PREFIX) :] if path.startswith(DOSSIER_PREFIX) else ""
        return bool(rest) and "/" not in rest and rest.endswith(".yaml")
    return False


def admit_path(kind: SubjectKind, raw: str) -> Result[str, Refusal]:
    if type(kind) is not SubjectKind:
        return Err(Refusal(RefusalCode.UNKNOWN_KIND, "kind is not a SubjectKind"))
    normalized = normalize_path(raw)
    if normalized.is_err():
        return normalized
    path = normalized.unwrap()
    if not _allows(kind, path):
        return Err(
            Refusal(
                RefusalCode.OUTSIDE_CONTAINMENT,
                f"{kind.value} path is outside its allowlist: {path}",
            )
        )
    return Ok(path)


def package_name(path: str) -> str:
    return path.split("/", 1)[0]


def domain_python(path: str) -> bool:
    return path.endswith(".py") and "/domain/" in path


def outer_layer_names() -> tuple[str, ...]:
    return _OUTER_LAYERS
