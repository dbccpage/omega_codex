"""Execute one bout. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.bout import BoutReceipt, close_bout
from omega_engine_cognitive_operations.domain.events import (
    content_digest,
    digest_payload,
)
from omega_engine_cognitive_operations.domain.ports import (
    BindingCatalog,
    EventLedger,
    ProbeRunner,
    SubjectReader,
)
from omega_engine_cognitive_operations.domain.probe import Finding, resolve_probes
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.subject import Subject, admit_path
from omega_engine_cognitive_operations.domain.value_objects import (
    ContentDigest,
    ProbeId,
    SubjectKind,
)


@dataclass(frozen=True, slots=True)
class ExecuteBout:
    kind: SubjectKind
    path: str
    probes: tuple[ProbeId, ...] | None = None
    expected_digest: ContentDigest | None = None


@dataclass(frozen=True, slots=True)
class _Loaded:
    path: str
    raw: bytes
    digest: ContentDigest
    probes: tuple[ProbeId, ...]
    source: str


def execute(
    command: ExecuteBout,
    reader: SubjectReader,
    runner: ProbeRunner,
    ledger: EventLedger,
    bindings: BindingCatalog,
) -> Result[BoutReceipt, Refusal]:
    admitted = admit_path(command.kind, command.path)
    loaded = admitted.and_then(lambda path: _load(command, path, reader))
    examined = loaded.and_then(lambda item: _examine(command, item, runner, bindings))
    return examined.and_then(lambda receipt: ledger.append(receipt.events).map(lambda _none: receipt))


def _load(command: ExecuteBout, path: str, reader: SubjectReader) -> Result[_Loaded, Refusal]:
    selected = resolve_probes(command.kind, path, command.probes)
    if selected.is_err():
        return Err(selected.unwrap_err())
    raw_result = reader.read(path)
    if raw_result.is_err():
        return Err(raw_result.unwrap_err())
    raw = raw_result.unwrap()
    digest = content_digest(raw)
    if command.expected_digest is not None and digest != command.expected_digest:
        return Err(Refusal(RefusalCode.DIGEST_MISMATCH, "subject bytes differ from the expected digest"))
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "subject is not utf-8"))
    return Ok(_Loaded(path, raw, digest, selected.unwrap(), source))


def _examine(
    command: ExecuteBout,
    item: _Loaded,
    runner: ProbeRunner,
    bindings: BindingCatalog,
) -> Result[BoutReceipt, Refusal]:
    bound: frozenset[str] | None = None
    catalog_digest: str | None = None
    if ProbeId.DOSSIER_BINDING in item.probes:
        catalog = bindings.bound_ids()
        if catalog.is_err():
            return Err(catalog.unwrap_err())
        bound = catalog.unwrap()
        catalog_digest = digest_payload({"bound_actor_ids": sorted(bound)})
    findings: list[Finding] = []
    for probe in item.probes:
        ran = runner.run(probe, item.path, item.source, bound)
        if ran.is_err():
            return Err(ran.unwrap_err())
        findings.extend(ran.unwrap())
    subject = Subject(kind=command.kind, path=item.path, digest=item.digest)
    return Ok(close_bout(subject, item.probes, tuple(findings), catalog_digest=catalog_digest))
