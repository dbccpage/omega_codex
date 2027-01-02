"""Source-bound session projection and one fixed DPO hint. AuthorityEffect: None.

The existing graph holds incidence and ordered references; retained source
documents hold complete bytes, including captures too large for graph attributes.
Decoding validates the entire canonical projection, never selected summaries.
This is representation/structural preservation, not replay, authentication,
immune admission, general DPO confluence or semantic acceptance of a session.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, replace
from pathlib import Path

from pydantic import ValidationError

from omega_engine.moscow.operads.domain.pfp_operad.specification import SourceDocument
from omega_engine_pfp.domain.normal_forms.bqnf_validator import (
    BqnfBoundary, BqnfCdcEvent, BqnfEvaluationResult, BqnfValidator,
)
from omega_engine_pfp.domain.pfp_ingress import strict_json
from omega_engine_pfp.domain.rewriting.finite_dpo import (
    DpoRule,
    FiniteACSet,
    Link,
    Part,
    RewriteRefusal,
    RewriteResult,
    apply_registered_rule,
    graph_digest,
)
from omega_engine_woland.domain.checked_reuse import BoundReuseChecker, BoundReuseFile, BoundReuseTask, FreshReuseCheck
from omega_engine_woland.use_cases.checked_ddc_reuse import Checker, _read, recheck_original_session
from omega_engine_woland.use_cases.teamwork import TeamworkRun

MAX_SESSION_BYTES = 32 * 1024 * 1024
DOCUMENT_CHARACTERS = 16384
HINT_RULE_ID = "woland_session_hint_v1"
HINT_TEXT = "Check each protected constraint before proposing a certificate."


@dataclass(frozen=True)
class SessionACSet:
    graph: FiniteACSet
    documents: tuple[SourceDocument, ...]


@dataclass(frozen=True)
class DecodedSession:
    source_wire: bytes
    run: TeamworkRun
    guidance: tuple[str, ...]


@dataclass(frozen=True)
class SessionRewrite:
    session: SessionACSet
    execution: RewriteResult


@dataclass(frozen=True)
class HintPushoutOccurrences:
    """Old+fresh occurrence coordinates, independent of how fresh names were chosen."""

    host_part_ids: tuple[str, ...]
    host_link_ids: tuple[str, ...]
    hint_part_id: str
    context_link_id: str


@dataclass(frozen=True)
class CheckedSessionHint:
    rewrite: SessionRewrite
    occurrences: HintPushoutOccurrences
    original_task_check: FreshReuseCheck
    boundary_evaluation: BqnfEvaluationResult


def _digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _value_digest(value: object) -> str:
    # Named Python sorted-key JSON profile; not RFC 8785 or a semantic normal form.
    return _digest(json.dumps(value, sort_keys=True, ensure_ascii=False,
        separators=(",", ":"), allow_nan=False).encode("utf-8"))


def _source(raw: bytes) -> tuple[str, dict, TeamworkRun]:
    if type(raw) is not bytes or not 1 <= len(raw) <= MAX_SESSION_BYTES:
        raise RewriteRefusal("SESSION_SOURCE_BOUND")
    try:
        text = raw.decode("utf-8")
        value = strict_json(text, max_bytes=MAX_SESSION_BYTES)
        run = TeamworkRun.model_validate_json(raw, strict=True)
    except ValueError as exc:
        raise RewriteRefusal("SESSION_SOURCE_SCHEMA") from exc
    return text, value, run


def _documents(text: str, source_digest: str) -> tuple[SourceDocument, ...]:
    return tuple(SourceDocument(source_id=f"session-source-{index}",
        artifact_id=f"session-{source_digest}-{index}", content_utf8=text[start:start + DOCUMENT_CHARACTERS])
        for index, start in enumerate(range(0, len(text), DOCUMENT_CHARACTERS)))


def _base_graph(raw: bytes, value: dict, run: TeamworkRun) -> FiniteACSet:
    parts = [Part("session", "session", (("source_sha256", _digest(raw)),
        ("schema", run.schema_version)))]
    links = []
    # Include every original field, even explicit nulls and legacy omitted defaults.
    for index, key in enumerate(sorted(value)):
        if key == "observations":
            continue
        part_id = f"field_{index}"
        parts.append(Part(part_id, "field", (("key", key), ("sha256", _value_digest(value[key])))))
        links.append(Link(f"field_link_{index}", "field", "session", part_id))
    for index, observation in enumerate(value.get("observations", [])):
        part_id = f"observation_{index}"
        parts.append(Part(part_id, "observation",
            (("position", str(index)), ("sha256", _value_digest(observation)))))
        links.append(Link(f"observation_link_{index}", "observation", "session", part_id))
    return FiniteACSet(tuple(parts), tuple(links))


def encode_session(source_wire: bytes) -> SessionACSet:
    """Encode a complete existing versioned session; refuse unsupported size/schema."""
    text, value, run = _source(source_wire)
    return SessionACSet(_base_graph(source_wire, value, run), _documents(text, _digest(source_wire)))


def _hint_rule(base: FiniteACSet) -> DpoRule:
    root = next(part for part in base.parts if part.id == "session")
    interface = FiniteACSet((root,))
    hint = Part("hint", "hint", (("rule_id", HINT_RULE_ID), ("text", HINT_TEXT)))
    return DpoRule(HINT_RULE_ID, interface, interface,
        FiniteACSet((root, hint), (Link("hint_context", "context", "hint", "session"),)))


def _apply_hint(base: FiniteACSet, fuel: int) -> RewriteResult:
    return apply_registered_rule(base, (_hint_rule(base),), HINT_RULE_ID,
        {"session": "session"}, {}, fuel=fuel,
        protected_parts=frozenset(part.id for part in base.parts),
        protected_links=frozenset(link.id for link in base.links))


def decode_session(session: SessionACSet) -> DecodedSession:
    """Retain exact source bytes and only the explicitly registered optional hint.

    All metadata/observations are recovered from retained source, then every
    graph node, ordering index, digest and incidence is compared. Unknown fields,
    documents, attachments or edges cannot disappear through decoding.
    """
    if type(session) is not SessionACSet or type(session.graph) is not FiniteACSet:
        raise RewriteRefusal("SESSION_GRAPH_TYPE")
    if (type(session.documents) is not tuple or not session.documents
            or len(session.documents) > MAX_SESSION_BYTES // DOCUMENT_CHARACTERS + 1):
        raise RewriteRefusal("SESSION_DOCUMENT_BOUND")
    if any(type(doc) is not SourceDocument for doc in session.documents):
        raise RewriteRefusal("SESSION_DOCUMENT_TYPE")
    try:
        documents = tuple(SourceDocument.model_validate(doc.model_dump(mode="python"))
            for doc in session.documents)
        byte_count = 0
        for doc in documents:
            if len(doc.content_utf8) > DOCUMENT_CHARACTERS:
                raise RewriteRefusal("SESSION_DOCUMENT_BOUND")
            byte_count += len(doc.content_utf8.encode("utf-8"))
            if byte_count > MAX_SESSION_BYTES:
                raise RewriteRefusal("SESSION_SOURCE_BOUND")
        raw = "".join(doc.content_utf8 for doc in documents).encode("utf-8")
        text, value, run = _source(raw)
        if documents != _documents(text, _digest(raw)):
            raise RewriteRefusal("SESSION_DOCUMENT_DRIFT")
    except (UnicodeError, ValidationError) as exc:
        raise RewriteRefusal("SESSION_DOCUMENT_TYPE") from exc
    base = _base_graph(raw, value, run)
    if session.graph == base:
        guidance = ()
    elif session.graph == _apply_hint(base, fuel=1).state:
        guidance = (HINT_TEXT,)
    else:
        raise RewriteRefusal("SESSION_GRAPH_DRIFT")
    return DecodedSession(raw, run, guidance)


def insert_session_hint(session: SessionACSet, *, fuel: int) -> SessionRewrite:
    """One checked L=K root-preserving attachment, with no provider dispatch.

    This registered rule can occur once in this session view. Source task,
    permissions, accounting, captures and all old graph elements stay protected.
    Guidance is returned explicitly; it does not activate an immune detector or
    silently modify a prepared PFP prompt.
    """
    decoded = decode_session(session)
    if decoded.guidance:
        raise RewriteRefusal("SESSION_HINT_ALREADY_PRESENT")
    execution = _apply_hint(session.graph, fuel)
    result = replace(session, graph=execution.state)
    checked = decode_session(result)
    if checked.source_wire != decoded.source_wire:
        raise RewriteRefusal("SESSION_SOURCE_CHANGED")
    return SessionRewrite(result, execution)


def hint_pushout_correspondence(before: SessionACSet, step: SessionRewrite) -> HintPushoutOccurrences:
    """Check this exact registered DPO result against old+one-fresh occurrences.

    Lean proves the selected attributed-graph pushout's universal property.
    This readback identifies the runtime graph with that construction through
    exact incidence/attributes and retained documents. It does not prove the
    Python interpreter or authenticate a recorded execution.
    """
    decoded_before = decode_session(before)
    if type(step) is not SessionRewrite or type(step.execution) is not RewriteResult:
        raise RewriteRefusal("SESSION_HINT_STEP_TYPE")
    decoded_after = decode_session(step.session)
    execution = step.execution
    if (decoded_before.guidance or decoded_after.guidance != (HINT_TEXT,)
            or before.documents != step.session.documents
            or decoded_before.source_wire != decoded_after.source_wire
            or execution.state != step.session.graph or execution.rule_id != HINT_RULE_ID
            or execution.before_digest != graph_digest(before.graph)
            or execution.after_digest != graph_digest(step.session.graph)
            or execution.part_match != (("session", "session"),) or execution.link_match != ()):
        raise RewriteRefusal("SESSION_HINT_BINDING")
    old_parts = {part.id: part for part in before.graph.parts}
    old_links = {edge.id: edge for edge in before.graph.links}
    new_parts = {part.id: part for part in step.session.graph.parts}
    new_links = {edge.id: edge for edge in step.session.graph.links}
    if (any(new_parts.get(key) != part for key, part in old_parts.items())
            or any(new_links.get(key) != edge for key, edge in old_links.items())):
        raise RewriteRefusal("SESSION_HINT_OLD_OCCURRENCE_CHANGED")
    added_parts = [part for key, part in new_parts.items() if key not in old_parts]
    added_links = [edge for key, edge in new_links.items() if key not in old_links]
    if len(added_parts) != 1 or len(added_links) != 1:
        raise RewriteRefusal("SESSION_HINT_OCCURRENCE_BOUND")
    hint, context = added_parts[0], added_links[0]
    if (hint.kind != "hint" or hint.attrs != (("rule_id", HINT_RULE_ID), ("text", HINT_TEXT))
            or (context.kind, context.attrs, context.source, context.target) !=
                ("context", (), hint.id, "session")):
        raise RewriteRefusal("SESSION_HINT_INCIDENCE_OR_ATTRIBUTES")
    return HintPushoutOccurrences(tuple(old_parts), tuple(old_links), hint.id, context.id)


def insert_checked_session_hint(*, source: BoundReuseFile, task: BoundReuseTask,
        checker: BoundReuseChecker, check: Checker, fuel: int) -> CheckedSessionHint:
    """Attach the fixed hint and recheck the unchanged, original task once.

    BQNF here means the existing CDC validator's declared protected-session
    query: exact original source bytes, objective, checker and acceptance data.
    Its Preserve route is not a graph-changing cochain repair or task success.
    """
    raw = _read(Path(source.path), max_bytes=MAX_SESSION_BYTES)
    if _digest(raw) != source.sha256:
        raise RewriteRefusal("REUSE_SOURCE_CHANGED")
    before = encode_session(raw)
    original = decode_session(before)
    if original.run.objective != task.seed:
        raise RewriteRefusal("SESSION_ORIGINAL_TASK_MISMATCH")
    rewrite = insert_session_hint(before, fuel=fuel)
    occurrences = hint_pushout_correspondence(before, rewrite)
    after = decode_session(rewrite.session)

    def protected_query(decoded):
        # The boundary only compares these values, so it is given their digests:
        # a whole session would exceed the native intake ceiling.
        return {"source_wire": _digest(decoded.source_wire),
            "objective": _value_digest(decoded.run.objective),
            "checker_id": _value_digest(decoded.run.checker_id),
            "check_command": _value_digest(decoded.run.check_command),
            "acceptance_check": _value_digest(decoded.run.acceptance_check)}

    boundary = BqnfBoundary(relations=("teamwork_session",), attributes=tuple(protected_query(original)),
        retained_structure=("complete-source-document-store", "ordered-observations"))
    evaluated = BqnfValidator.evaluate(boundary, BqnfCdcEvent("UPDATE", "teamwork_session",
        old=protected_query(original), new=protected_query(after)))
    if evaluated.decision != "Preserve" or not evaluated.evidence_sufficient or evaluated.authorized:
        raise RewriteRefusal("SESSION_PROTECTED_QUERY_CHANGED")
    checked = recheck_original_session(source=source, task=task, checker=checker, check=check)
    return CheckedSessionHint(rewrite, occurrences, checked, evaluated)
