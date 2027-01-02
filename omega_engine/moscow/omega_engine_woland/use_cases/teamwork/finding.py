"""Typed, scoped teamwork findings (Woland review 2026-11-12, F11).

This mirrors ``omega_woland::teamwork::finding`` (Rust), which holds the
definitions and the reasons for them. The teamwork state machine is still Python
until the port (F12), so its reply boundary needs the type here. Both languages
replay ``omega_engine_woland/config/teamwork_finding_scope_cases_v1.json``.

A finding is ``{claim, scope, evidence_ref}``. The seat is bound by the host from
the action that asked, never read from a reply. Scopes are ordered
``task ≥ file ≥ hunk ≥ lines`` (same path, contained inclusive ranges) and
``task ≥ test ≥ assertion`` (same test). Two scopes meet when one scope lies
within both. A v1-v4 string finding is read, by declaration, as its claim over
the whole task. An ``evidence_ref`` is a pointer the model supplied; nothing
here checks that pointer. Adjudication uses an executed named host test bound
to both the artifact and invocation; exit status alone cannot settle a finding.
Reproduction is not acceptance or ``CHECK_PASSED``. AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Annotated, Iterable, Literal, Sequence, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictInt,
    StrictStr,
    TypeAdapter,
    ValidationError,
    field_validator,
    model_validator,
)

_LINE = Annotated[StrictInt, Field(ge=1, le=4294967295)]
_INDEX = Annotated[StrictInt, Field(ge=0, le=4294967295)]
_MAX = 4294967295


def _nonblank(value: str) -> str:
    if not value.strip():
        raise ValueError("FINDING_INVALID: blank text")
    return value


def _path(value: str) -> str:
    """Repository-relative POSIX path with no empty, ``.`` or ``..`` segment."""
    if (not value or value.strip() != value or any(ch in value for ch in "\\:\0")
            or any(seg in ("", ".", "..") for seg in value.split("/"))):
        raise ValueError("FINDING_SCOPE_INVALID: path must be repository-relative POSIX")
    return value


class _Scope(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ScopeTask(_Scope):
    kind: Literal["task"]


class ScopeFile(_Scope):
    kind: Literal["file"]
    path: StrictStr

    @field_validator("path")
    @classmethod
    def _check_path(cls, value: str) -> str:
        return _path(value)


class _Ranged(_Scope):
    path: StrictStr
    start: _LINE
    end: _LINE

    @field_validator("path")
    @classmethod
    def _check_path(cls, value: str) -> str:
        return _path(value)

    @model_validator(mode="after")
    def _ordered(self):
        if self.start > self.end:
            raise ValueError("FINDING_SCOPE_INVALID: start after end")
        return self


class ScopeHunk(_Ranged):
    kind: Literal["hunk"]


class ScopeLines(_Ranged):
    kind: Literal["lines"]


class ScopeTest(_Scope):
    kind: Literal["test"]
    test: StrictStr

    @field_validator("test")
    @classmethod
    def _check_test(cls, value: str) -> str:
        return _nonblank(value)


class ScopeAssertion(_Scope):
    kind: Literal["assertion"]
    test: StrictStr
    index: _INDEX

    @field_validator("test")
    @classmethod
    def _check_test(cls, value: str) -> str:
        return _nonblank(value)


FindingScope = Annotated[Union[ScopeTask, ScopeFile, ScopeHunk, ScopeLines, ScopeTest, ScopeAssertion],
                         Field(discriminator="kind")]
SCOPE_ADAPTER = TypeAdapter(FindingScope)


class TeamworkFinding(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    claim: StrictStr
    scope: FindingScope
    evidence_ref: StrictStr | None = None

    @field_validator("claim")
    @classmethod
    def _check_claim(cls, value: str) -> str:
        return _nonblank(value)

    @field_validator("evidence_ref")
    @classmethod
    def _check_evidence(cls, value):
        return value if value is None else _nonblank(value)


def lift_legacy(text: str) -> TeamworkFinding:
    """The declared reading of a string finding: its claim, over the whole task."""
    return TeamworkFinding(claim=text, scope=ScopeTask(kind="task"))


def parse_reply_finding(item) -> TeamworkFinding:
    """A reply item: a string (lifted) or a typed object. Anything else is refused."""
    try:
        if type(item) is str:
            return lift_legacy(item)
        if type(item) is dict:
            return TeamworkFinding.model_validate(item)
    except ValidationError as exc:
        raise ValueError("FINDING_INVALID: " + str(exc.errors(include_url=False)[0]["msg"])) from exc
    raise ValueError("FINDING_INVALID: a finding is a string or a typed object")


def _file_family(scope) -> tuple[str, int, int, int] | None:
    if isinstance(scope, ScopeFile):
        return scope.path, 2, 1, _MAX
    if isinstance(scope, ScopeHunk):
        return scope.path, 1, scope.start, scope.end
    if isinstance(scope, ScopeLines):
        return scope.path, 0, scope.start, scope.end
    return None


def _test_family(scope) -> tuple[str, int | None] | None:
    if isinstance(scope, ScopeTest):
        return scope.test, None
    if isinstance(scope, ScopeAssertion):
        return scope.test, scope.index
    return None


def within(a, b) -> bool:
    """``a ≤ b``: scope ``a`` lies within scope ``b``."""
    if isinstance(b, ScopeTask):
        return True
    fa, fb = _file_family(a), _file_family(b)
    if fa is not None and fb is not None:
        return fa[0] == fb[0] and fa[1] <= fb[1] and fb[2] <= fa[2] and fa[3] <= fb[3]
    ta, tb = _test_family(a), _test_family(b)
    if ta is not None and tb is not None:
        return ta[0] == tb[0] and (tb[1] is None or ta[1] == tb[1])
    return False


def meets(a, b) -> bool:
    """Some scope lies within both ``a`` and ``b``."""
    if isinstance(a, ScopeTask) or isinstance(b, ScopeTask):
        return True
    fa, fb = _file_family(a), _file_family(b)
    if fa is not None and fb is not None:
        return fa[0] == fb[0] and max(fa[2], fb[2]) <= min(fa[3], fb[3])
    ta, tb = _test_family(a), _test_family(b)
    if ta is not None and tb is not None:
        return ta[0] == tb[0] and (ta[1] is None or tb[1] is None or ta[1] == tb[1])
    return False


def reopened_seats(findings: Iterable[tuple[str, object]], repair: Iterable[object]) -> set[str]:
    """Seats a repair over ``repair`` scopes reopens, from ``(seat, scope)`` pairs.

    A test- or task-scoped finding is reopened by every repair (no test-to-file
    coverage is declared), and an empty repair scope reopens every finder.
    """
    touched = list(repair)
    return {seat for seat, scope in findings
            if not touched or _file_family(scope) is None
            or any(meets(scope, item) for item in touched)}


def changed_file_scopes(before: dict[str, str], after: dict[str, str]) -> list:
    """File scopes of the artifact paths whose bytes differ, added or removed.

    An empty list means the repair's scope is unknown: no artifact changed, or a
    changed path is not a valid scope path. ``reopened_seats`` then reopens every finder.
    """
    changed = sorted(path for path in {*before, *after} if before.get(path) != after.get(path))
    try:
        return [ScopeFile(kind="file", path=path) for path in changed]
    except ValidationError:
        return []


# W-01 (Woland reference 2026-11-16): the reply schema states the path rule the model
# validator enforces, so a model sees it before it answers. The pattern refuses a
# leading "/" or whitespace, any "\\", ":" or NUL, and an empty, "." or ".." segment.
# It has no lookaround, which strict provider schemas refuse, so trailing whitespace
# is left to ``_path`` above, which stays the final check.
_REST = r"[^/\\:\x00]*"
_SEGMENT = rf"(?:[^/\\:\x00.]|\.[^/\\:\x00.]|\.\.[^/\\:\x00]){_REST}"
_FIRST = rf"(?:[^/\\:\x00.\s]|\.[^/\\:\x00.]|\.\.[^/\\:\x00]){_REST}"
PATH_PATTERN = rf"^{_FIRST}(?:/{_SEGMENT})*$"
PATH_RULE = ("repository-relative POSIX path, e.g. src/app.py: no leading /, no \\ or :, "
             "no empty, . or .. segment")


def typed_finding_json_schema(claim_max_length: int | None = None, *, path_rule: bool = False) -> dict:
    """Reply JSON Schema for one typed finding; the model validator above still runs.

    ``path_rule`` states the path rule in the schema (W-01). Runs recorded before it keep
    the schema they were prompted with, so their PFP turns replay byte for byte.
    """
    text = {"type": "string", "minLength": 1, "pattern": r"\S"}
    claim = {**text, "maxLength": claim_max_length} if claim_max_length else text
    path = ({"type": "string", "minLength": 1, "pattern": PATH_PATTERN, "description": PATH_RULE}
            if path_rule else text)
    line = {"type": "integer", "minimum": 1, "maximum": _MAX}

    def kind(name: str, **fields) -> dict:
        return {"type": "object", "additionalProperties": False,
                "required": ["kind", *fields], "properties": {"kind": {"const": name}, **fields}}

    scope = {"oneOf": [
        kind("task"), kind("file", path=path), kind("hunk", path=path, start=line, end=line),
        kind("lines", path=path, start=line, end=line), kind("test", test=text),
        kind("assertion", test=text, index={"type": "integer", "minimum": 0, "maximum": _MAX})]}
    return {"type": "object", "additionalProperties": False, "required": ["claim", "scope"],
            "properties": {"claim": claim, "scope": scope, "evidence_ref": text}}


ProbeOutcome = Literal["PASSED", "FAILED", "SKIPPED", "EXPECTED_FAILURE", "UNEXPECTED_PASS",
                       "COLLECTION_ERROR", "NOT_FOUND", "INTERRUPTED", "INTERNAL_ERROR"]
OpenReason = Literal["NO_PROBE", "SCOPE_NOT_TESTABLE", "ASSERTION_UNOBSERVED",
                     "STALE_ARTIFACT", "STALE_INVOCATION", "NOT_EXECUTED", "INCONSISTENT_PROBE"]


class HostTestProbe(BaseModel):
    """Host report, not a model-supplied judgment. AuthorityEffect: None."""
    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)
    action_id: StrictStr
    test: StrictStr
    outcome: ProbeOutcome
    executed: Annotated[StrictInt, Field(ge=0, le=4294967295)]
    exit_status: Annotated[StrictInt, Field(ge=-2147483648, le=2147483647)]
    artifact_digest: StrictStr
    invocation_digest: StrictStr

    @field_validator("action_id", "test", "artifact_digest", "invocation_digest")
    @classmethod
    def _not_blank(cls, value: str) -> str:
        return _nonblank(value)


class ProbeBinding(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)
    artifact_digest: StrictStr
    invocation_digest: StrictStr

    @field_validator("artifact_digest", "invocation_digest")
    @classmethod
    def _not_blank(cls, value: str) -> str:
        return _nonblank(value)


class FindingAdjudication(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)
    status: Literal["REPRODUCED", "REFUTED", "OPEN"]
    probe_action_id: StrictStr | None = None
    reason: OpenReason | None = None

    @model_validator(mode="after")
    def _shape(self):
        if self.status == "OPEN":
            if self.reason is None or self.probe_action_id is not None:
                raise ValueError("open adjudication requires only a reason")
        elif self.reason is not None or self.probe_action_id is None or not self.probe_action_id.strip():
            raise ValueError("settled adjudication requires only a probe action")
        return self


def adjudicate(seat: str, finding_scope: FindingScope, probes: Sequence[HostTestProbe],
               binding: ProbeBinding) -> FindingAdjudication:
    """Use executed, bound host probes only; a finding result grants no authority."""
    _nonblank(seat)
    def opened(reason: OpenReason) -> FindingAdjudication:
        return FindingAdjudication(status="OPEN", reason=reason)
    if isinstance(finding_scope, ScopeAssertion):
        return opened("ASSERTION_UNOBSERVED")
    if not isinstance(finding_scope, ScopeTest):
        return opened("SCOPE_NOT_TESTABLE")
    named = [probe for probe in probes if probe.test == finding_scope.test]
    if not named:
        return opened("NO_PROBE")
    artifact = [probe for probe in named if probe.artifact_digest == binding.artifact_digest]
    if not artifact:
        return opened("STALE_ARTIFACT")
    bound = [probe for probe in artifact if probe.invocation_digest == binding.invocation_digest]
    if not bound:
        return opened("STALE_INVOCATION")
    probe = bound[-1]
    if probe.executed != 1 or probe.outcome not in ("PASSED", "FAILED"):
        return opened("NOT_EXECUTED")
    if (probe.outcome, probe.exit_status) == ("PASSED", 0):
        return FindingAdjudication(status="REFUTED", probe_action_id=probe.action_id)
    if (probe.outcome, probe.exit_status) == ("FAILED", 1):
        return FindingAdjudication(status="REPRODUCED", probe_action_id=probe.action_id)
    return opened("INCONSISTENT_PROBE")


def frontier(record: Sequence[tuple[str, object, FindingAdjudication]]) -> list[tuple[str, object]]:
    return [(seat, scope) for seat, scope, result in record if result.status != "REFUTED"]
