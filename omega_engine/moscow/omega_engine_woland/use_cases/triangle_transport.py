"""Execute the pinned binary-triangle witness map through the operator's checked reuse route."""

from __future__ import annotations

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import uuid4

from omega_engine_woland.domain import swarm_triangle
from omega_engine_woland.domain.checked_reuse import (
    RegisteredTriangleRecipe,
    TransportCheckReceipt,
    TriangleReuseRegistry,
    TriangleTransportResult,
)
from omega_engine_woland.use_cases.checked_ddc_reuse import (
    PrepareTrianglePublication,
    TriangleCheckRunner,
    _bound_file,
    _fail,
    _hash,
    _holds_published_bytes,
    _json,
    _read,
    load_checked_reuse_registry,
)
from omega_engine_woland.use_cases.intelligence_digestion.archive_custody import checked_path
from omega_engine_woland.use_cases.prompt_family_replay import _program_digest


def registered_witness_rewrite(recipe: RegisteredTriangleRecipe, witness: str) -> str:
    """One fixed map preserves each equality or inequality of the two endpoints."""
    if type(recipe) is not RegisteredTriangleRecipe or recipe.rule_id != "binary-whole-complement.v1":
        _fail("UNREGISTERED_RECIPE")
    if type(witness) is not str or len(witness) != 3 or any(bit not in "01" for bit in witness):
        _fail("TRIANGLE_WITNESS_INVALID")
    return "".join("1" if bit == "0" else "0" for bit in witness)


def _fresh_check(
    phase, candidate_path: Path, raw: bytes, recipe: RegisteredTriangleRecipe, checker: TriangleCheckRunner
) -> TransportCheckReceipt:
    terms, policy = _bound_file(recipe.source), _bound_file(recipe.policy)
    checker_path = Path(recipe.checker.path).absolute()
    if checker_path != Path(swarm_triangle.__file__).resolve():
        _fail("TRIANGLE_CHECKER_UNREGISTERED")
    _bound_file(recipe.checker)
    if _json(terms) != {"family": recipe.family} or _read(candidate_path) != raw:
        _fail("REUSE_CHECK_BINDING_MISMATCH")
    attempt = uuid4().hex
    completed = checker(candidate_path, Path(recipe.source.path), Path(recipe.policy.path), checker_path)
    if completed.returncode != 0:
        _fail("TRIANGLE_CHECK_EXECUTION_FAILED")
    cert = swarm_triangle.validate_triangle_certificate(completed.stdout, raw, terms, policy)
    if _read(candidate_path) != raw:
        _fail("REUSE_CANDIDATE_CHANGED_DURING_CHECK")
    for bound in (recipe.source, recipe.policy, recipe.checker):
        _bound_file(bound)
    proposal = _json(raw)
    witness = proposal.get("witness")
    if (phase == "source" and not cert["sections"] and witness is None
            and cert["finding"] in {"REFUTED_ON_TERMS", "VERIFIED_ON_TERMS"}):
        _fail("NO_TRANSPORTABLE_WITNESS")
    if (proposal.get("claim") != "exists" or cert["finding"] != "VERIFIED_ON_TERMS"
            or witness not in cert["sections"]):
        _fail("TRIANGLE_SOURCE_REFUSED" if phase == "source" else "TRIANGLE_TARGET_REFUSED")
    row = next(row for row in cert["rows"] if row["assignment"] == witness)
    facts = {"phase": phase, "attempt_id": attempt, "checker_id": swarm_triangle.CHECKER_ID,
             "checker_sha256": recipe.checker.sha256, "terms_sha256": recipe.source.sha256,
             "policy_sha256": recipe.policy.sha256, "candidate_sha256": _hash(raw),
             "stdout_sha256": _hash(completed.stdout), "finding": cert["finding"], "witness": witness,
             "edge_truth": tuple(row[edge] for edge in ("AB", "BC", "AC"))}
    return TransportCheckReceipt(check_id=_program_digest(facts), **facts)


def apply_triangle_recipe(
    recipe: RegisteredTriangleRecipe, *, registry_path: Path, expected_registry_sha256: str,
    target_seed: str, target_premises: dict, target_contract_sha256: str, output_path: Path,
    checker: TriangleCheckRunner | None,
    prepare_publication: PrepareTrianglePublication | None = None,
) -> TriangleTransportResult:
    """Check the offered witness, transform it, and publish the freshly checked bytes exclusively."""
    registry = load_checked_reuse_registry(registry_path, expected_registry_sha256)
    if not isinstance(registry, TriangleReuseRegistry) or recipe not in registry.recipes:
        _fail("UNREGISTERED_RECIPE")
    if target_seed != recipe.family:
        _fail("REUSE_FAMILY_UNKNOWN")
    if target_contract_sha256 != recipe.policy.sha256:
        _fail("REUSE_CONTRACT_CHANGED")
    if target_premises != {"family": recipe.family}:
        _fail("REUSE_STALE_PREMISES")
    if checker is None:
        _fail("TRIANGLE_HOST_CHECKER_REQUIRED")
    output = Path(output_path).absolute()
    checked_path(Path(output.anchor), output)
    if output.exists():
        _fail("REUSE_OUTPUT_EXISTS")
    raw = _bound_file(recipe.source_candidate)
    source = _fresh_check("source", Path(recipe.source_candidate.path), raw, recipe, checker)
    transformed = registered_witness_rewrite(recipe, source.witness)
    target_raw = json.dumps({**_json(raw), "witness": transformed}, sort_keys=True, separators=(",", ":"),
                            ensure_ascii=False, allow_nan=False).encode("utf-8")
    with TemporaryDirectory(dir=output.parent, prefix=".checked-witness-") as scratch:
        pending = Path(scratch) / "candidate.json"
        pending.write_bytes(target_raw)
        target = _fresh_check("target", pending, target_raw, recipe, checker)
        if target.edge_truth != source.edge_truth:
            _fail("TRIANGLE_EDGE_PRESERVATION_FAILED")
        for bound in (recipe.source, recipe.policy, recipe.checker, recipe.source_candidate):
            _bound_file(bound)
        if _hash(_read(registry_path)) != expected_registry_sha256 or _read(pending) != target_raw:
            _fail("REUSE_CHECK_BINDING_MISMATCH")
        result = TriangleTransportResult(recipe_id=recipe.recipe_id, registry_sha256=expected_registry_sha256,
                                         family=recipe.family, rule_id=recipe.rule_id,
                                         source_check=source, target_check=target, output_path=str(output))
        # Same-directory hard-link creation atomically refuses an occupied destination.
        # The temporary name is removed on exit. A failed check publishes no file.
        finish_publication = prepare_publication(result) if prepare_publication is not None else None
        try:
            os.link(pending, output)
        except FileExistsError:
            _fail("REUSE_OUTPUT_EXISTS")
        try:
            if not _holds_published_bytes(pending, output, target_raw):
                _fail("REUSE_OUTPUT_CHANGED")
            if finish_publication is not None:
                finish_publication()
        except (OSError, ValueError):
            # A separate writer can replace the name or change the installed bytes.
            if _holds_published_bytes(pending, output, target_raw):
                output.unlink(missing_ok=True)
            raise
    return result
