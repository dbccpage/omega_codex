"""Close an examined subject into a receipt. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.antibody import Antibody, antibody_for
from omega_engine_cognitive_operations.domain.events import (
    DomainEvent,
    bout_identity,
    make_event,
)
from omega_engine_cognitive_operations.domain.probe import Finding
from omega_engine_cognitive_operations.domain.subject import Subject
from omega_engine_cognitive_operations.domain.value_objects import BoutId, ProbeId


@dataclass(frozen=True, slots=True, eq=True)
class BoutReceipt:
    bout_id: BoutId
    subject: Subject
    probes: tuple[ProbeId, ...]
    findings: tuple[Finding, ...]
    antibodies: tuple[Antibody, ...]
    events: tuple[DomainEvent, ...]
    script: str


def close_bout(
    subject: Subject,
    probes: tuple[ProbeId, ...],
    findings: tuple[Finding, ...],
    catalog_digest: str | None = None,
) -> BoutReceipt:
    cat_digest = catalog_digest if catalog_digest is not None else "none"
    bout_id = bout_identity(
        subject.kind, subject.path, probes, subject.digest, catalog_digest=cat_digest
    )
    events: list[DomainEvent] = [
        make_event(
            bout_id.value,
            0,
            "SubjectAdmitted",
            {
                "catalog_digest": cat_digest,
                "digest": subject.digest.value,
                "kind": subject.kind.value,
                "path": subject.path,
            },
        )
    ]
    index = 1
    for probe in probes:
        count = sum(1 for finding in findings if finding.probe_id is probe)
        events.append(
            make_event(
                bout_id.value,
                index,
                "ProbeCompleted",
                {"finding_count": str(count), "probe_id": probe.value},
            )
        )
        index += 1
    for finding in findings:
        events.append(
            make_event(
                bout_id.value,
                index,
                "DefectRecorded",
                {
                    "code": finding.code.value,
                    "line": str(finding.line),
                    "path": finding.path,
                    "probe_id": finding.probe_id.value,
                },
            )
        )
        index += 1
    events.append(
        make_event(
            bout_id.value,
            index,
            "BoutClosed",
            {"bout_id": bout_id.value, "finding_count": str(len(findings))},
        )
    )
    antibodies = tuple(
        antibody_for(finding.probe_id, finding.code, finding.path, finding.line)
        for finding in findings
    )
    receipt = BoutReceipt(
        bout_id=bout_id,
        subject=subject,
        probes=probes,
        findings=findings,
        antibodies=antibodies,
        events=tuple(events),
        script="",
    )
    return BoutReceipt(
        bout_id=receipt.bout_id,
        subject=receipt.subject,
        probes=receipt.probes,
        findings=receipt.findings,
        antibodies=receipt.antibodies,
        events=receipt.events,
        script=_script(receipt),
    )


def _script(receipt: BoutReceipt) -> str:
    lines = [
        f"# Bout {receipt.bout_id.value}",
        "",
        "AuthorityEffect: None",
        "",
        (
            f"Subject `{receipt.subject.path}` ({receipt.subject.kind.value}) "
            f"digest `{receipt.subject.digest.value}`."
        ),
        "",
        "## Findings",
        "",
    ]
    if not receipt.findings:
        lines.append("The examination recorded no defects.")
    else:
        for finding in receipt.findings:
            lines.append(
                f"- line {finding.line}: {finding.code.value} ({finding.probe_id.value})"
            )
    lines.extend(["", "## Antibodies", ""])
    if not receipt.antibodies:
        lines.append("No antibody was minted.")
    else:
        for antibody in receipt.antibodies:
            lines.append(
                f"- {antibody.repair_class.value} at {antibody.path}:{antibody.line}"
            )
    lines.append("")
    return "\n".join(lines)
