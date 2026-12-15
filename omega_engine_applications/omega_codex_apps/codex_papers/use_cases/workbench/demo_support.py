"""Shared report assembly for workbench demos.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict
from typing import Any, Callable, Iterable, Mapping, Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.boundary import SourceLoad
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoCase, DemoReport, SourceDescriptor
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import SourceLoaderPort
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.source_loader import load_source
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.catalog import source_by_identifier


def default_source_loader() -> SourceLoaderPort:
    """Return the infrastructure loader that satisfies SourceLoaderPort."""

    return load_source


def _descriptor(identifier: str) -> Result[SourceDescriptor, Refusal]:
    descriptor = source_by_identifier(identifier)
    if descriptor is None:
        return Err(
            Refusal(
                code="SOURCE_DESCRIPTOR_MISSING",
                message="Application source descriptor is missing: {0}".format(identifier),
                locus=identifier,
            )
        )
    return Ok(descriptor)


def _report_from_cases(
    operation: str,
    title: str,
    descriptor: SourceDescriptor,
    loaded: SourceLoad,
    scope: str,
    cases: Iterable[DemoCase],
    notes: Iterable[str] = (),
) -> DemoReport:
    return DemoReport(
        operation=operation,
        title=title,
        source_id=descriptor.identifier,
        source_path=descriptor.relative_path.as_posix(),
        source_available=loaded.available,
        source_error=loaded.error or "",
        scope=scope,
        cases=tuple(cases),
        notes=tuple(notes),
    )


def _unavailable_report(
    operation: str,
    title: str,
    descriptor: SourceDescriptor,
    loaded: SourceLoad,
    scope: str,
) -> DemoReport:
    return _report_from_cases(
        operation,
        title,
        descriptor,
        loaded,
        scope,
        (
            DemoCase(
                "adapter-unavailable",
                "The local source adapter should report its bounded availability state.",
                {
                    "status": "SOURCE_ADAPTER_UNAVAILABLE",
                    "error": loaded.error or "no module was returned",
                },
            ),
        ),
        (
            "No source claim is inferred from an unavailable adapter.",
            "Install optional dependencies only if the local checkout calls for them.",
        ),
    )


def _run_loaded(
    operation: str,
    title: str,
    source_id: str,
    scope: str,
    build_cases: Callable[[Any], Iterable[DemoCase]],
    notes: Iterable[str] = (),
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoReport, Refusal]:
    found = _descriptor(source_id)
    if found.is_err:
        return Err(found.unwrap_err())
    descriptor = found.unwrap()
    active = default_source_loader() if loader is None else loader
    loaded = active(descriptor)
    if not loaded.available or loaded.module is None:
        return Ok(_unavailable_report(operation, title, descriptor, loaded, scope))
    try:
        cases = tuple(build_cases(loaded.module))
    except Exception as exc:
        cases = (
            DemoCase(
                "demo-execution-error",
                "The fixed local demo should either produce a receipt or preserve the error.",
                {
                    "status": "DEMO_EXECUTION_ERROR",
                    "error_type": type(exc).__name__,
                    "error": str(exc),
                },
            ),
        )
        notes = tuple(notes) + (
            "The source loaded, but this application fixture did not complete.",
        )
    return Ok(_report_from_cases(operation, title, descriptor, loaded, scope, cases, notes))


def _dataclass_outcome(receipt: Any, **extra: Any) -> Mapping[str, Any]:
    outcome: dict[str, Any] = {"receipt": asdict(receipt)}
    outcome.update(extra)
    return outcome


__all__ = [
    "_dataclass_outcome",
    "_descriptor",
    "_report_from_cases",
    "_run_loaded",
    "default_source_loader",
]
