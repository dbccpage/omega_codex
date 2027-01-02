# -*- coding: utf-8 -*-
"""Contract, topology, and baseline finding builders for red-team publication."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from omega_engine_operations.use_cases.verification.system_red_team.publish import (
    AUTHORITY_EFFECT,
    load_jsonl,
)


def _contract_packet_surface(path: str) -> str:
    if path.startswith("omega_engine/moscow/govt/"):
        return "governance"
    if path.startswith(".agents/"):
        return ".agents"
    if path.startswith(".codex/"):
        return ".codex"
    if path.startswith(".claude/"):
        return ".claude"
    if path.startswith("omega_engine/crates_rs/"):
        return "crates_rs"
    return "other"


def _count_contract_gaps(row: dict[str, Any], missing: dict[str, int]) -> None:
    for field in ("producer", "consumer", "enforcement_point", "positive_fixture", "negative_fixture"):
        if row.get(field) in {None, "", "UNVERIFIED"}:
            missing[field] += 1
    if not row.get("execution_evidence"):
        missing["execution_evidence"] += 1


def contract_packet_summary(report_root: Path) -> dict[str, Any]:
    rows = load_jsonl(report_root / "baseline" / "contract_obligations.jsonl")
    by_status: dict[str, int] = {}
    by_surface: dict[str, int] = {}
    missing = {
        "producer": 0,
        "consumer": 0,
        "enforcement_point": 0,
        "positive_fixture": 0,
        "negative_fixture": 0,
        "execution_evidence": 0,
    }
    for row in rows:
        status = str(row.get("status") or "UNKNOWN")
        by_status[status] = by_status.get(status, 0) + 1
        path = str(row.get("path") or "")
        surface = _contract_packet_surface(path)
        by_surface[surface] = by_surface.get(surface, 0) + 1
        _count_contract_gaps(row, missing)
    return {
        "schema": "omega.system-red-team.contract-packet-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "total_rows": len(rows),
        "by_status": dict(sorted(by_status.items())),
        "by_surface": dict(sorted(by_surface.items())),
        "missing_required_evidence": missing,
        "verified_rows": sum(
            1
            for row in rows
            if row.get("producer") not in {None, "", "UNVERIFIED"}
            and row.get("consumer") not in {None, "", "UNVERIFIED"}
            and row.get("enforcement_point") not in {None, "", "UNVERIFIED"}
            and row.get("positive_fixture") not in {None, "", "UNVERIFIED"}
            and row.get("negative_fixture") not in {None, "", "UNVERIFIED"}
            and bool(row.get("execution_evidence"))
        ),
    }


def contract_packet_findings(summary: dict[str, Any]) -> list[dict[str, Any]]:
    if not summary.get("total_rows") or summary.get("verified_rows"):
        return []
    return [
        {
            "id": "SYSRT-20260905-020",
            "source_case": "contract_obligations.jsonl",
            "title": "Contract and packet census has no fully verified enforcement rows.",
            "category": "contract and packet enforcement",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/govt/**; omega_engine/crates_rs/**; .agents/.codex/.claude contract and workflow packets",
            "attack_prerequisites": "Pinned Git-object contract/packet census; no live provider or external service.",
            "violated_obligation": "Every operational contract or packet needs producer, consumer, enforcement point, positive fixture, decisive negative fixture, and execution evidence.",
            "expected_behavior": "Each contract/packet row is either fully enforced or explicitly classified as reference/historical/non-operational with parse diagnostics.",
            "actual_behavior": (
                f"{summary['total_rows']} rows were inventoried: "
                f"{summary['by_status'].get('ENFORCEMENT_REVIEW_REQUIRED', 0)} require enforcement review, "
                f"{summary['by_status'].get('PARSE_REFUSED', 0)} parse-refused, "
                f"and {summary['verified_rows']} rows have complete enforcement evidence."
            ),
            "reproduction_command": "python -B -m omega_engine_operations.use_cases.verification.system_red_team.inventory --root . --source <baseline> --output _intelligence/red_team/system_20260905/baseline --check",
            "recovery_outcome": "UNVERIFIED",
            "evidence": summary,
            "proposed_repair": "Classify every parse-refused document and wire every operational contract/packet to concrete producer/consumer/enforcement/fixture/test evidence.",
            "owning_component": "omega_engine/moscow/govt/contracts-and-packets",
            "regression_acceptance": "The summary has zero unexplained parse refusals and every operational row has complete enforcement evidence or an explicit accepted non-operational disposition.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


def inventory_file_rows(report_root: Path) -> list[dict[str, Any]]:
    return [
        row
        for row in load_jsonl(report_root / "baseline" / "inventory.jsonl")
        if row.get("record_type") == "file" and row.get("path")
    ]


def _read_tracked_text(source_root: Path, relative_path: str) -> str:
    path = source_root / relative_path
    if not path.is_file():
        return ""
    return path.read_text(encoding="utf-8", errors="replace")


def _is_production_python_path(path: str) -> bool:
    parts = path.split("/")
    return (
        path.endswith(".py")
        and "tests" not in parts
        and "test" not in parts
        and "verification" not in parts
        and "__pycache__" not in parts
    )


def _external_woland_reference_hits(
    source_root: Path,
    rows: list[dict[str, Any]],
    token: str,
) -> list[dict[str, Any]]:
    excluded = {
        "omega_engine/moscow/woland/__init__.py",
        "omega_engine/moscow/woland/facade.py",
        "omega_engine/moscow/woland/profile/__init__.py",
        "omega_engine/moscow/woland/profile/topology.py",
    }
    hits: list[dict[str, Any]] = []
    for row in rows:
        path = str(row.get("path") or "")
        if path in excluded or not _is_production_python_path(path):
            continue
        text = _read_tracked_text(source_root, path)
        if token in text:
            hits.append(
                {
                    "path": path,
                    "blob_oid": row.get("blob_oid"),
                    "sha256": row.get("sha256"),
                }
            )
    return hits


def woland_topology_summary(source_root: Path, report_root: Path) -> dict[str, Any]:
    rows = inventory_file_rows(report_root)
    paths = [str(row.get("path") or "") for row in rows]
    topology = _read_tracked_text(source_root, "omega_engine/moscow/woland/profile/topology.py")
    profile_loader = _read_tracked_text(
        source_root, "omega_engine/moscow/woland/profile/profile_loader.py"
    )
    runtime = _read_tracked_text(source_root, "omega_engine/moscow/woland/runtime.py")
    bout_service = _read_tracked_text(
        source_root, "omega_engine/moscow/woland/use_cases/bout_service.py"
    )
    facade_hits = _external_woland_reference_hits(
        source_root, rows, "validate_woland_facade_request"
    )
    graph_hits = _external_woland_reference_hits(
        source_root, rows, "woland_scene_graph_v1"
    )
    engineering_profile_hits = _external_woland_reference_hits(
        source_root, rows, "build_woland_engineering_profile_v1"
    )
    return {
        "schema": "omega.system-red-team.woland-topology-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "tracked_canonical_woland_files": sum(
            1 for path in paths if path.startswith("omega_engine/moscow/woland/")
        ),
        "tracked_legacy_agentic_woland_files": sum(
            1 for path in paths if path.startswith("omega_engine_agentic_woland_swarm/")
        ),
        "default_runtime": {
            "runtime_loads_council_profile": "load_woland_council_profile" in runtime,
            "bout_service_runs_native_bout": "_execute_native_path" in bout_service,
            "bout_service_declares_seven_scene_steps": "scene_steps=7" in bout_service
            or "scene_steps = 7" in bout_service,
            "source_paths": [
                "omega_engine/moscow/woland/runtime.py",
                "omega_engine/moscow/woland/use_cases/bout_service.py",
            ],
        },
        "council_profile_loader": {
            "unique_act_scene_ids": sorted(
                set(re.findall(r'"(act[0-9]_[^"]+)"', profile_loader))
            ),
            "entry_scene_id": "act1_perception"
            if 'entry_scene_id="act1_perception"' in profile_loader
            or 'entry_scene_id = "act1_perception"' in profile_loader
            else "UNVERIFIED",
            "source_path": "omega_engine/moscow/woland/profile/profile_loader.py",
        },
        "engineering_scene_graph": {
            "scene_spec_occurrences": topology.count("SceneSpecV1("),
            "transition_occurrences": topology.count("SceneTransitionV1("),
            "entry_scene_id": "patriarchs-ponds"
            if 'entry_scene_id="patriarchs-ponds"' in topology
            or 'entry_scene_id = "patriarchs-ponds"' in topology
            else "UNVERIFIED",
            "source_path": "omega_engine/moscow/woland/profile/topology.py",
        },
        "external_production_callers": {
            "validate_woland_facade_request": facade_hits,
            "woland_scene_graph_v1": graph_hits,
            "build_woland_engineering_profile_v1": engineering_profile_hits,
        },
        "nonclaim": (
            "This is a tracked-file topology scan. It does not execute the "
            "runtime, prove reachability, or certify either assembly."
        ),
    }


def woland_topology_findings(summary: dict[str, Any]) -> list[dict[str, Any]]:
    callers = summary.get("external_production_callers") or {}
    if (
        not summary.get("tracked_canonical_woland_files")
        or summary.get("engineering_scene_graph", {}).get("scene_spec_occurrences", 0) < 8
    ):
        return []
    if any(callers.get(key) for key in callers):
        return []
    return [
        {
            "id": "SYSRT-20260905-021",
            "source_case": "woland_topology_summary.json",
            "title": "Woland's eight-scene engineering facade is exported and tested but not wired into a production caller.",
            "category": "integration topology",
            "severity": "medium",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/woland/runtime.py; omega_engine/moscow/woland/use_cases/bout_service.py; omega_engine/moscow/woland/facade.py; omega_engine/moscow/woland/profile/topology.py",
            "attack_prerequisites": "Pinned tracked-file topology scan; no live provider or external service.",
            "violated_obligation": "Woland topology claims must distinguish default execution from disconnected validation/facade surfaces before integration or internet exposure.",
            "expected_behavior": "The default runtime/API path either uses the governed engineering scene graph or explicitly routes it as non-default diagnostic-only behavior with acceptance evidence.",
            "actual_behavior": (
                "The canonical Woland package is tracked, the legacy agentic package has "
                f"{summary.get('tracked_legacy_agentic_woland_files')} tracked files, "
                "the default runtime loads the seven-act council profile, and no external "
                "production caller references the eight-scene facade/graph entrypoints."
            ),
            "reproduction_command": "python -B -m omega_engine_operations.use_cases.verification.system_red_team.publish --source-root . --evidence-root <external-evidence-dir> --report-root _intelligence/red_team/system_20260905",
            "recovery_outcome": "UNVERIFIED",
            "evidence": summary,
            "proposed_repair": "Either wire the engineering scene graph through a real Woland/API path with tests and receipts, or label the facade as diagnostic-only and keep it out of integration claims.",
            "owning_component": "omega_engine_woland",
            "regression_acceptance": "Topology summary names the intended default assembly and shows either production callers with executed evidence or an explicit accepted diagnostic-only disposition.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


def blocker_findings(blocked: list[dict[str, Any]]) -> list[dict[str, Any]]:
    blocked_by_command = {row.get("command"): row for row in blocked}
    rows: list[dict[str, Any]] = []
    if "linear_algebra" in blocked_by_command:
        source = blocked_by_command["linear_algebra"]
        rows.append(
            {
                "id": "SYSRT-20260905-011",
                "source_case": source["id"],
                "title": "Smith normal form triangle-incidence test does not terminate within the audit lane budget.",
                "category": "availability and verification blocker",
                "severity": "high",
                "confidence": "high",
                "affected_source_anchors": "omega_engine/crates_rs/omega_linear_algebra/src/smith_normal_form.rs:174; omega_engine/crates_rs/omega_linear_algebra/src/smith_normal_form.rs:813",
                "attack_prerequisites": "Pinned Windows main; offline Cargo package test; no live provider or external service.",
                "violated_obligation": "Small exact-algebra verification cases must either terminate with a bounded result/refusal or expose an explicit resource ceiling.",
                "expected_behavior": "The triangle incidence SNF test terminates quickly or fails with a bounded typed refusal.",
                "actual_behavior": (
                    "The linear_algebra run emitted 282 passing test records, then remained at "
                    "smith_normal_form::tests::snf_triangle_incidence until the audit coordinator "
                    "stopped the owned cargo process."
                ),
                "reproduction_command": "cargo test --offline --locked --no-fail-fast -j 1 -p linear_algebra smith_normal_form::tests::snf_triangle_incidence",
                "recovery_outcome": "UNVERIFIED",
                "evidence": source,
                "proposed_repair": "Add a monotonic-progress proof or bounded iteration ceiling to SNF pivot/divisibility repair before accepting this as internet-adjacent arithmetic.",
                "owning_component": "omega_engine/crates_rs/omega_linear_algebra",
                "regression_acceptance": "The exact test completes under the audit lane budget and the full package receipt has no external interruption row.",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    if "omega_homology" in blocked_by_command:
        source = blocked_by_command["omega_homology"]
        rows.append(
            {
                "id": "SYSRT-20260905-012",
                "source_case": source["id"],
                "title": "omega_homology Cargo package produces no completed Windows evidence within the audit lane budget.",
                "category": "availability and verification blocker",
                "severity": "medium",
                "confidence": "medium",
                "affected_source_anchors": "omega_engine/crates_rs/omega_homology/Cargo.toml:7; omega_engine/crates_rs/omega_homology/src/tests/mod.rs:431",
                "attack_prerequisites": "Pinned Windows main; offline Cargo package test; no live provider or external service.",
                "violated_obligation": "A governed native package must produce completed pass/fail/refusal evidence rather than an unfinished receipt.",
                "expected_behavior": "The package-level Cargo command produces a bounded completed receipt.",
                "actual_behavior": "The package-level command remained RUNNING past 1,800 seconds and had no stdout/stderr package logs in the first receipt.",
                "reproduction_command": "cargo test --offline --locked --no-fail-fast -j 1 -p omega_homology",
                "recovery_outcome": "UNVERIFIED",
                "evidence": source,
                "proposed_repair": "Diagnose omega_homology independently, starting with its dependency on linear_algebra SNF bridge tests and adding per-test timeout evidence.",
                "owning_component": "omega_engine/crates_rs/omega_homology",
                "regression_acceptance": "The package produces a completed Windows receipt with structured pass/fail results and no RUNNING blocker row.",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    return rows


def python_baseline_findings(python_summary: dict[str, Any]) -> list[dict[str, Any]]:
    by_batch = {row.get("batch"): row for row in python_summary.get("failures", [])}
    definitions = [
        {
            "id": "SYSRT-20260905-014",
            "batches": ("python-0026", "python-0029"),
            "title": "Governance contract corpus denominators are stale across Python contract gates.",
            "category": "contract corpus integrity",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/govt/tests/test_contract_corpus_divergence.py:69; omega_engine/moscow/govt/tests/unit/test_contract_estate_conformance.py:419",
            "actual_behavior": "The Python baseline reported 733 canonical files where the gate expected 728, and 767 eight-vault YAML files where the Act I census expected 762.",
            "proposed_repair": "Regenerate or reconcile the contract corpus counts from Git-object inventory and require denominator changes to carry explicit migration receipts.",
        },
        {
            "id": "SYSRT-20260905-015",
            "batches": ("python-0038",),
            "title": "Symbol Game mutation catalogue omits an on-disk test from default mutation execution.",
            "category": "missing test injection",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/symbol_game/tests/test_mutation_catalogue.py:92",
            "actual_behavior": "The default mutation selection omits omega_engine/moscow/symbol_game/tests/test_research_replay_authority.py, so a mutant can escape that test file.",
            "proposed_repair": "Add the missing test to the default mutation selection or document an explicit non-behavioral exemption.",
        },
        {
            "id": "SYSRT-20260905-016",
            "batches": ("python-0043",),
            "title": "Symbol Game PR workflow native-host ordering gate errors instead of proving the order.",
            "category": "workflow evidence integrity",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/symbol_game/tests/test_symbol_game_pr_workflow.py:33",
            "actual_behavior": "test_symbol_game_pr_builds_native_host_before_full_python_suite raised ValueError: list.index(x): x not in list.",
            "proposed_repair": "Repair the workflow-order oracle so it fails closed with a named missing step instead of a setup-style exception.",
        },
        {
            "id": "SYSRT-20260905-017",
            "batches": ("python-0049",),
            "title": "OEWAS domain clean-architecture boundary currently imports outer modules.",
            "category": "architecture boundary",
            "severity": "medium",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/operads/tests/architecture/test_clean_architecture_ast_boundaries.py:43",
            "actual_behavior": "The boundary gate found domain-layer imports including pathlib in planar_substitution.py and related domain files.",
            "proposed_repair": "Move filesystem/path concerns behind an application/infrastructure port and keep domain files pure data/logic.",
        },
        {
            "id": "SYSRT-20260905-018",
            "batches": ("python-0053", "python-0054"),
            "title": "Four-host skill/Woland projections have stale or moved bound bytes.",
            "category": "skill execution integrity",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/operads/tests/integration/test_goo_migration_manifest_parity.py:23; omega_engine/moscow/operads/tests/integration/test_legacy_woland_projection.py:50",
            "actual_behavior": "The parity gate reported 152 manifest hash/byte-count mismatches and the retained Woland projection reported structurally intact bytes moved by a bound skill edit.",
            "proposed_repair": "Confirm intended skill edits, regenerate the projections from the current estate, and require all four host mirrors to match before skill execution claims.",
        },
        {
            "id": "SYSRT-20260905-019",
            "batches": ("python-0028",),
            "title": "Governance receipt-ledger test does not collect on the pinned Windows baseline.",
            "category": "evidence integrity",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/moscow/govt/tests/test_receipt_ledger.py",
            "actual_behavior": "The pytest batch reported an import-time collection error and a JUnit session count mismatch for the receipt-ledger suite.",
            "proposed_repair": "Repair the receipt-ledger import path or dependency setup so receipt custody is executable evidence, not an unavailable gate.",
        },
    ]
    rows: list[dict[str, Any]] = []
    for item in definitions:
        evidence = [by_batch[batch] for batch in item["batches"] if batch in by_batch]
        if not evidence:
            continue
        rows.append(
            {
                "id": item["id"],
                "source_case": ",".join(item["batches"]),
                "title": item["title"],
                "category": item["category"],
                "severity": item["severity"],
                "confidence": item["confidence"],
                "affected_source_anchors": item["affected_source_anchors"],
                "attack_prerequisites": "Pinned Windows main Python baseline receipt; no live provider or external service.",
                "violated_obligation": "Required governance, workflow, skill, mutation, and evidence gates must be executable and current.",
                "expected_behavior": "The named gate produces a completed passing or decisive failing result without stale denominator, skip, or collection ambiguity.",
                "actual_behavior": item["actual_behavior"],
                "reproduction_command": "python -B omega_engine_operations/use_cases/verification/system_red_team/baseline.py --root . --kind python --select <listed batch files> --output <external-dir>",
                "recovery_outcome": "UNVERIFIED",
                "evidence": evidence,
                "proposed_repair": item["proposed_repair"],
                "owning_component": "governance/workflows/symbol-game/oewas",
                "regression_acceptance": "The same batch completes with zero failed/error/skipped gate rows, or the obligation carries an explicit accepted retirement receipt.",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    return rows


def test_failure_rows(python_summary: dict[str, Any], cargo_summaries: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for index, failure in enumerate(python_summary.get("failures", []), start=1):
        rows.append(
            {
                "id": f"SYSRT-PY-20260905-{index:03d}",
                "kind": "python",
                "batch": failure["batch"],
                "selection": failure["selection"],
                "counts": failure["counts"],
                "failure_reasons": failure["failure_reasons"],
                "receipt_sha256": failure.get("receipt_sha256"),
                "status": "OPEN_BASELINE_FAILURE",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    next_index = 1
    for summary in cargo_summaries:
        for failure in summary.get("failures", []):
            rows.append(
                {
                    "id": f"SYSRT-CARGO-20260905-{next_index:03d}",
                    "kind": "cargo",
                    "package": failure.get("package"),
                    "exit_code": failure.get("exit_code"),
                    "failure_reasons": failure.get("failure_reasons", []),
                    "failed_tests": failure.get("failed_tests", []),
                    "suite_summaries": failure.get("suite_summaries", []),
                    "compile_failure": failure.get("compile_failure"),
                    "test_records": failure.get("test_records"),
                    "receipt_sha256": failure.get("receipt_sha256"),
                    "status": "OPEN_BASELINE_FAILURE",
                    "authority_effect": AUTHORITY_EFFECT,
                }
            )
            next_index += 1
    return rows


def _python_failure_component(selection: list[str]) -> str:
    joined = "\n".join(selection)
    if "omega_engine/moscow/govt/" in joined:
        return "governance"
    if "omega_engine/moscow/symbol_game/" in joined:
        return "symbol-game"
    if "omega_engine/moscow/operads/" in joined:
        return "oewas-workflows-skills"
    if "omega_engine/moscow/woland/" in joined:
        return "woland"
    if "omega_engine_operations/" in joined:
        return "operations"
    return "other"


def failure_summary(
    failure_rows: list[dict[str, Any]],
    blocked: list[dict[str, Any]],
) -> dict[str, Any]:
    by_kind: dict[str, int] = {}
    by_component: dict[str, int] = {}
    reason_counts: dict[str, int] = {}
    python_totals = {"failed": 0, "errors": 0, "skipped": 0, "xfailed": 0}
    cargo_totals = {
        "failed_tests": 0,
        "compile_failure_packages": 0,
        "zero_test_record_packages": 0,
    }
    for row in failure_rows:
        kind = str(row.get("kind") or "unknown")
        by_kind[kind] = by_kind.get(kind, 0) + 1
        if kind == "python":
            component = _python_failure_component(row.get("selection") or [])
            counts = row.get("counts") or {}
            for key in python_totals:
                python_totals[key] += int(counts.get(key) or 0)
        elif kind == "cargo":
            component = f"cargo:{row.get('package') or 'unknown'}"
            failed_tests = row.get("failed_tests") or []
            cargo_totals["failed_tests"] += len(failed_tests)
            if row.get("compile_failure"):
                cargo_totals["compile_failure_packages"] += 1
            if not row.get("test_records"):
                cargo_totals["zero_test_record_packages"] += 1
        else:
            component = "unknown"
        by_component[component] = by_component.get(component, 0) + 1
        for reason in row.get("failure_reasons") or []:
            reason_counts[str(reason)] = reason_counts.get(str(reason), 0) + 1
    blocked_reasons: dict[str, int] = {}
    for row in blocked:
        reason = str(row.get("reason") or "UNKNOWN")
        blocked_reasons[reason] = blocked_reasons.get(reason, 0) + 1
    return {
        "schema": "omega.system-red-team.failure-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "total_failure_rows": len(failure_rows),
        "by_kind": dict(sorted(by_kind.items())),
        "by_component": dict(sorted(by_component.items())),
        "python_totals": python_totals,
        "cargo_totals": cargo_totals,
        "failure_reasons": dict(sorted(reason_counts.items())),
        "blocked_check_rows": len(blocked),
        "blocked_reasons": dict(sorted(blocked_reasons.items())),
        "nonclaim": (
            "Rows are grouped from executed receipts only. Static candidates, "
            "uncollected tests, and interrupted commands remain separate non-passes."
        ),
    }





