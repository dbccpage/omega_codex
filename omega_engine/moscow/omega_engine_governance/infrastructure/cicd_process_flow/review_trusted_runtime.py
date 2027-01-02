"""Trusted verifier source binding outside the audited candidate locus."""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path

from omega_engine_operations.entrypoints import (
    local_ci_receipt_verifier as receipt_verifier_entrypoint,
)
from omega_engine_operations.infrastructure.cicd import (
    local_ci_host as trusted_local_ci_host,
)

from . import review_runtime
from .review_contracts import ReviewRefusal, TrustedVerifierContext
from .review_runtime import (
    _canonical_existing_path,
    _inside_root,
    _require_commit_oid,
    _same_path,
)


def resolve_trusted_verifier_context(
    candidate_repository: str | os.PathLike[str],
    *,
    trusted_repository: str | os.PathLike[str],
    trusted_head: str,
) -> TrustedVerifierContext:
    """Bind verifier imports to the reviewer repository, never the candidate."""
    candidate = _canonical_existing_path(
        candidate_repository, label="audited candidate repository"
    )
    trusted = _canonical_existing_path(
        trusted_repository, label="trusted reviewer repository"
    )
    exact_trusted_head = _require_commit_oid(trusted_head, field="trusted_head")
    if _inside_root(candidate, trusted) or _inside_root(trusted, candidate):
        raise ReviewRefusal(
            "TRUSTED_VERIFIER_LOCUS_OVERLAP",
            "trusted reviewer repository and audited candidate must be disjoint",
        )
    module_bindings = _trusted_module_bindings(trusted)
    for binding in module_bindings:
        _validate_trusted_module_binding(candidate, binding)
    evaluator_baseline = trusted_local_ci_host.derive_trusted_evaluator_baseline(
        trusted, trusted_head=exact_trusted_head
    )
    return TrustedVerifierContext(
        repository=trusted,
        head_oid=exact_trusted_head,
        review_module=module_bindings[0].observed,
        protocol_module=module_bindings[1].observed,
        host_module=module_bindings[2].observed,
        evaluator_baseline=evaluator_baseline,
    )


@dataclass(frozen=True, slots=True)
class _TrustedModuleBinding:
    observed: Path
    expected: Path
    label: str


def _trusted_module_bindings(trusted: Path) -> tuple[_TrustedModuleBinding, ...]:
    sources = (
        (Path(review_runtime.__file__), "trusted review runtime module", "review runtime"),
        (
            Path(receipt_verifier_entrypoint.__file__),
            "trusted local_ci receipt verifier module",
            "local_ci receipt verifier",
        ),
        (Path(trusted_local_ci_host.__file__), "trusted local_ci host module", "local_ci host"),
    )
    relatives = (
        Path("omega_engine_governance/infrastructure/cicd_process_flow/review_runtime.py"),
        Path("omega_engine_operations/entrypoints/local_ci_receipt_verifier.py"),
        Path("omega_engine_operations/infrastructure/cicd/local_ci_host.py"),
    )
    return tuple(
        _TrustedModuleBinding(
            _canonical_existing_path(source, label=source_label),
            trusted / relative,
            binding_label,
        )
        for (source, source_label, binding_label), relative in zip(
            sources, relatives, strict=True
        )
    )


def _validate_trusted_module_binding(
    candidate: Path, binding: _TrustedModuleBinding
) -> None:
    if not _same_path(binding.observed, binding.expected) or not binding.observed.is_file():
        raise ReviewRefusal(
            "TRUSTED_VERIFIER_MODULE_MISMATCH",
            f"{binding.label} source {binding.observed} != trusted repository source "
            f"{binding.expected}",
        )
    if _inside_root(candidate, binding.observed):
        raise ReviewRefusal(
            "TRUSTED_VERIFIER_INSIDE_LOCUS",
            f"{binding.label} source is inside the audited candidate",
        )
