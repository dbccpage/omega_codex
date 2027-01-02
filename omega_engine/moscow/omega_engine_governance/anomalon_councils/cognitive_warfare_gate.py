"""Fail-closed binding gate for cognitive-warfare manifests and canaries.

The gate validates the source catalog, declared attack vectors and defenses,
the canary corpus, and a shrink-only baseline keyed by finding identity. It is
strictly observational: a passing result grants no authority.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import sys
from pathlib import Path
from typing import Any, Iterable

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
if __package__ in (None, "") and ROOT_DIR not in sys.path:
    sys.path.insert(0, ROOT_DIR)

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (  # noqa: E402
    EXPLOITS_SUBPATH,
)
from omega_engine_governance.anomalon_councils import (  # noqa: E402
    cognitive_warfare_manifests as manifest_parser,
)

AGENTS_DIR = os.path.join(ROOT_DIR, ".agents", "agents")
EXPLOITS_PATH = os.path.join(ROOT_DIR, *EXPLOITS_SUBPATH.parts)
DEFENSE_REGISTRY_PATH = os.path.join(
    os.path.dirname(__file__), "cognitive_warfare_defense_registry.json"
)
TESTS_DIR = os.path.join(
    ROOT_DIR, "omega_engine_governance", "tests", "cognitive_warfare"
)
BASELINE_PATH = os.path.join(
    os.path.dirname(__file__), "cognitive_warfare_baseline.json"
)

BASELINE_SCHEMA = "omega.cognitive-warfare-gate-baseline.v2"
DEFENSE_REGISTRY_SCHEMA = "omega.cognitive-warfare-defense-registry.v1"
_UID_VALUE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]*$")


def _finding(code: str, message: str, **locus: Any) -> dict[str, Any]:
    return {"code": code, **locus, "message": message}


def _sorted_findings(findings: Iterable[dict[str, Any]]) -> list[dict[str, Any]]:
    return sorted(findings, key=_finding_identity)


def _finding_identity(finding: dict[str, Any]) -> str:
    """Return a stable identity without prose that may evolve independently."""
    identity = {key: finding[key] for key in sorted(finding) if key != "message"}
    return json.dumps(identity, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _json_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key!r}")
        result[key] = value
    return result


def _load_json_object(path: Path) -> dict[str, Any]:
    value = json.loads(
        path.read_text(encoding="utf-8"), object_pairs_hook=_json_object_pairs
    )
    if type(value) is not dict:
        raise ValueError("JSON root must be an object")
    return value


def _load_defense_registry() -> tuple[set[str], list[dict[str, Any]]]:
    """Load explicitly registered defenses that are not catalogued by an exploit."""
    path = Path(DEFENSE_REGISTRY_PATH)
    findings: list[dict[str, Any]] = []
    if not path.is_file():
        return set(), [
            _finding(
                "MISSING_DEFENSE_REGISTRY",
                f"Defense registry is missing: {path}",
                path=str(path),
            )
        ]

    try:
        document = _load_json_object(path)
    except (OSError, UnicodeError, ValueError, json.JSONDecodeError) as error:
        return set(), [
            _finding(
                "MALFORMED_DEFENSE_REGISTRY",
                f"Defense registry cannot be parsed: {error}",
                path=str(path),
            )
        ]

    if document.get("schema_version") != DEFENSE_REGISTRY_SCHEMA:
        findings.append(
            _finding(
                "DEFENSE_REGISTRY_SCHEMA_MISMATCH",
                "Defense registry schema_version is not the required v1 value.",
                path=str(path),
            )
        )
    records = document.get("defenses")
    if type(records) is not list:
        findings.append(
            _finding(
                "MALFORMED_DEFENSE_REGISTRY",
                "Defense registry defenses must be a list.",
                path=str(path),
            )
        )
        return set(), findings

    defenses: set[str] = set()
    root = Path(ROOT_DIR).resolve()
    for index, record in enumerate(records):
        if type(record) is not dict:
            findings.append(
                _finding(
                    "INVALID_DEFENSE_REGISTRY_ENTRY",
                    "Defense registry entry must be an object.",
                    path=str(path),
                    index=index,
                )
            )
            continue
        uid = record.get("uid")
        evidence_path = record.get("evidence_path")
        evidence_target = (
            (root / evidence_path).resolve()
            if type(evidence_path) is str and evidence_path
            else None
        )
        try:
            evidence_is_in_tree = (
                evidence_target is not None
                and evidence_target.is_relative_to(root)
                and evidence_target.is_file()
            )
        except OSError:
            evidence_is_in_tree = False
        if (
            type(uid) is not str
            or not uid.startswith("defense:")
            or not _UID_VALUE.fullmatch(uid)
            or type(evidence_path) is not str
            or not evidence_path
            or not evidence_is_in_tree
        ):
            findings.append(
                _finding(
                    "INVALID_DEFENSE_REGISTRY_ENTRY",
                    "Defense registry entry needs a defense uid and an existing evidence_path.",
                    path=str(path),
                    index=index,
                )
            )
            continue
        if uid in defenses:
            findings.append(
                _finding(
                    "DUPLICATE_DEFENSE_REGISTRY_UID",
                    f"Defense registry repeats {uid}.",
                    path=str(path),
                    target=uid,
                )
            )
            continue
        defenses.add(uid)
    return defenses, findings


def _display_path(path: Path) -> str:
    """Repo-relative path when possible, so finding identities survive relocation."""
    try:
        return path.resolve().relative_to(Path(ROOT_DIR).resolve()).as_posix()
    except ValueError:
        return str(path)


def _note_detection_indicators(
    record: dict[str, Any],
    *,
    uid: str,
    path: Path,
    line_number: int,
    findings: list[dict[str, Any]],
    top_level_uids: set[str],
    malformed_uids: set[str],
) -> None:
    """Record indicator-shape findings. Null and empty lists are non-coverage."""
    if "detection_indicators" in record and uid not in top_level_uids:
        top_level_uids.add(uid)
        findings.append(
            _finding(
                "TOP_LEVEL_DETECTION_INDICATORS",
                f"Exploit uid {uid} carries detection_indicators outside properties.",
                path=_display_path(path),
                line=line_number,
                target=uid,
            )
        )
    properties = record.get("properties")
    if type(properties) is not dict or "detection_indicators" not in properties:
        return
    if uid in malformed_uids:
        return
    value = properties["detection_indicators"]
    if value is None or value == []:
        return
    if type(value) is not list or any(type(item) is not str or item == "" for item in value):
        malformed_uids.add(uid)
        findings.append(
            _finding(
                "MALFORMED_DETECTION_INDICATORS",
                (
                    f"Exploit uid {uid} has detection_indicators that are not "
                    "a list of non-empty strings."
                ),
                path=_display_path(path),
                line=line_number,
                target=uid,
            )
        )


def load_exploit_and_defense_catalogs_with_findings(
) -> tuple[set[str], set[str], list[dict[str, Any]]]:
    """Load catalog identifiers and surface every unavailable or malformed input."""
    path = Path(EXPLOITS_PATH)
    exploit_uids: set[str] = set()
    exploit_bodies: dict[str, str] = {}
    duplicate_exploit_uids: set[str] = set()
    conflicting_exploit_uids: set[str] = set()
    top_level_indicator_uids: set[str] = set()
    malformed_indicator_uids: set[str] = set()
    defense_uids: set[str] = set()
    findings: list[dict[str, Any]] = []

    if not path.is_file():
        findings.append(
            _finding(
                "MISSING_EXPLOIT_CATALOG",
                f"Exploit catalog is missing: {path}",
                path=str(path),
            )
        )
    else:
        try:
            lines = path.read_text(encoding="utf-8").splitlines()
        except (OSError, UnicodeError) as error:
            lines = []
            findings.append(
                _finding(
                    "UNREADABLE_EXPLOIT_CATALOG",
                    f"Exploit catalog cannot be read: {error}",
                    path=str(path),
                )
            )
        for line_number, raw_line in enumerate(lines, start=1):
            line = raw_line.strip()
            if not line:
                continue
            try:
                record = json.loads(line, object_pairs_hook=_json_object_pairs)
            except (ValueError, json.JSONDecodeError) as error:
                findings.append(
                    _finding(
                        "MALFORMED_EXPLOIT_CATALOG_ENTRY",
                        f"Exploit catalog line {line_number} is not valid JSON: {error}",
                        path=str(path),
                        line=line_number,
                    )
                )
                continue
            if type(record) is not dict:
                findings.append(
                    _finding(
                        "INVALID_EXPLOIT_CATALOG_ENTRY",
                        "Exploit catalog entry must be an object.",
                        path=str(path),
                        line=line_number,
                    )
                )
                continue
            uid = record.get("uid")
            if type(uid) is not str or not uid or not _UID_VALUE.fullmatch(uid):
                findings.append(
                    _finding(
                        "INVALID_EXPLOIT_CATALOG_ENTRY",
                        "Exploit catalog entry needs a non-empty canonical uid.",
                        path=str(path),
                        line=line_number,
                    )
                )
                continue
            canonical_body = json.dumps(
                record, sort_keys=True, separators=(",", ":"), ensure_ascii=True
            )
            prior_body = exploit_bodies.get(uid)
            if prior_body is None:
                exploit_bodies[uid] = canonical_body
                exploit_uids.add(uid)
            elif prior_body == canonical_body:
                if uid not in duplicate_exploit_uids:
                    duplicate_exploit_uids.add(uid)
                    findings.append(
                        _finding(
                            "DUPLICATE_EXPLOIT_UID",
                            (
                                f"Exploit uid {uid} repeats with the same body "
                                f"at line {line_number}."
                            ),
                            path=_display_path(path),
                            line=line_number,
                            target=uid,
                        )
                    )
            elif uid not in conflicting_exploit_uids:
                conflicting_exploit_uids.add(uid)
                findings.append(
                    _finding(
                        "CONFLICTING_EXPLOIT_BODY",
                        (
                            f"Exploit uid {uid} has a different body "
                            f"at line {line_number}."
                        ),
                        path=_display_path(path),
                        line=line_number,
                        target=uid,
                    )
                )
            _note_detection_indicators(
                record,
                uid=uid,
                path=path,
                line_number=line_number,
                findings=findings,
                top_level_uids=top_level_indicator_uids,
                malformed_uids=malformed_indicator_uids,
            )
            if prior_body is not None:
                continue
            properties = record.get("properties", {})
            if type(properties) is not dict:
                findings.append(
                    _finding(
                        "INVALID_EXPLOIT_CATALOG_ENTRY",
                        "Exploit catalog properties must be an object when present.",
                        path=str(path),
                        line=line_number,
                        target=uid,
                    )
                )
                continue
            countermeasures = properties.get("countermeasure_uids", [])
            if type(countermeasures) is not list or any(
                type(value) is not str
                or not value.startswith("defense:")
                or not _UID_VALUE.fullmatch(value)
                for value in countermeasures
            ):
                findings.append(
                    _finding(
                        "INVALID_COUNTERMEASURE_CATALOG_ENTRY",
                        "countermeasure_uids must be a list of canonical defense uids.",
                        path=str(path),
                        line=line_number,
                        target=uid,
                    )
                )
                continue
            defense_uids.update(countermeasures)

    registered_defenses, registry_findings = _load_defense_registry()
    defense_uids.update(registered_defenses)
    findings.extend(registry_findings)
    return exploit_uids, defense_uids, _sorted_findings(findings)


def load_exploit_and_defense_catalogs() -> tuple[set[str], set[str]]:
    """Compatibility projection for callers that only need the discovered ids."""
    exploit_uids, defense_uids, _ = load_exploit_and_defense_catalogs_with_findings()
    return exploit_uids, defense_uids


def load_manifest_declarations_with_findings(
) -> tuple[dict[str, dict[str, list[str]]], list[dict[str, Any]]]:
    """Parse every agent manifest and never turn a parse failure into absence."""
    return manifest_parser.load_manifest_declarations_with_findings(
        root_dir=ROOT_DIR,
        agents_dir=AGENTS_DIR,
    )


def load_manifest_declarations() -> dict[str, dict[str, list[str]]]:
    """Compatibility projection for callers that only need declarations."""
    manifests, _ = load_manifest_declarations_with_findings()
    return manifests


def _normalize_canary_uid(value: str) -> str | None:
    candidate = value.strip()
    if candidate.startswith("cognitive_exploits:"):
        return candidate
    if candidate.startswith("COERCION_"):
        return f"cognitive_exploits:coercion:{candidate}"
    return None


def _uid_literals(node: ast.AST) -> set[str]:
    found: set[str] = set()
    for child in ast.walk(node):
        if isinstance(child, ast.Constant) and type(child.value) is str:
            uid = _normalize_canary_uid(child.value)
            if uid is not None:
                found.add(uid)
    return found


def _used_test_parameter_names(function: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    names: set[str] = set()
    for statement in function.body:
        for node in ast.walk(statement):
            if isinstance(node, (ast.Assert, ast.Call)):
                names.update(
                    child.id for child in ast.walk(node) if isinstance(child, ast.Name)
                )
    return names


def _parametrize_names(node: ast.AST) -> list[str]:
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return [value.strip() for value in node.value.split(",") if value.strip()]
    if isinstance(node, (ast.List, ast.Tuple)):
        return [
            value.value
            for value in node.elts
            if isinstance(value, ast.Constant) and type(value.value) is str
        ]
    return []


def _is_parametrize(decorator: ast.AST) -> bool:
    return (
        isinstance(decorator, ast.Call)
        and isinstance(decorator.func, ast.Attribute)
        and decorator.func.attr == "parametrize"
    )


def _parametrize_uid_literals(
    function: ast.FunctionDef | ast.AsyncFunctionDef,
) -> set[str]:
    used_names = _used_test_parameter_names(function)
    found: set[str] = set()
    for decorator in function.decorator_list:
        if not _is_parametrize(decorator) or len(decorator.args) < 2:
            continue
        names = _parametrize_names(decorator.args[0])
        active_indices = [index for index, name in enumerate(names) if name in used_names]
        if not active_indices:
            continue
        values_node = decorator.args[1]
        if not isinstance(values_node, (ast.List, ast.Tuple)):
            continue
        for row in values_node.elts:
            if isinstance(row, ast.Call):  # pytest.param(...)
                cells = row.args
            elif len(names) == 1:
                cells = [row]
            elif isinstance(row, (ast.List, ast.Tuple)):
                cells = row.elts
            else:
                continue
            for index in active_indices:
                if index < len(cells):
                    found.update(_uid_literals(cells[index]))
    return found


def load_tested_canary_vectors_ast_with_findings() -> tuple[set[str], list[dict[str, Any]]]:
    """Credit a vector only when a parsed test actually exercises it."""
    directory = Path(TESTS_DIR)
    tested_uids: set[str] = set()
    findings: list[dict[str, Any]] = []
    if not directory.is_dir():
        return tested_uids, [
            _finding(
                "MISSING_CANARY_DIRECTORY",
                f"Canary directory is missing: {directory}",
                path=str(directory),
            )
        ]

    for path in sorted(directory.glob("test_*.py")):
        try:
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))
        except (OSError, UnicodeError, SyntaxError) as error:
            findings.append(
                _finding(
                    "UNPARSEABLE_CANARY",
                    f"Canary {path.name} cannot be parsed: {error}",
                    path=str(path),
                )
            )
            continue
        for node in tree.body:
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) or not node.name.startswith("test_"):
                continue
            tested_uids.update(_parametrize_uid_literals(node))
            for statement in node.body:
                for nested in ast.walk(statement):
                    if isinstance(nested, (ast.Assert, ast.Call)):
                        tested_uids.update(_uid_literals(nested))
    return tested_uids, _sorted_findings(findings)


def load_tested_canary_vectors_ast() -> set[str]:
    """Compatibility projection for callers that only need covered vectors."""
    covered, _ = load_tested_canary_vectors_ast_with_findings()
    return covered


def run_gate_audit() -> list[dict[str, Any]]:
    """Run all non-mutating binding checks and return deterministic findings."""
    exploit_catalog, defense_catalog, catalog_findings = load_exploit_and_defense_catalogs_with_findings()
    manifests, manifest_findings = load_manifest_declarations_with_findings()
    canary_vectors, canary_findings = load_tested_canary_vectors_ast_with_findings()
    findings = [*catalog_findings, *manifest_findings, *canary_findings]
    all_declared_vectors: set[str] = set()

    for manifest_name in sorted(manifests):
        declarations = manifests[manifest_name]
        vectors = declarations["attack_vectors"]
        countermeasures = declarations["immune_countermeasures"]
        for vector in vectors:
            all_declared_vectors.add(vector)
            if vector not in exploit_catalog:
                findings.append(
                    _finding(
                        "UNRESOLVED_EXPLOIT_UID",
                        f"Manifest {manifest_name} declares exploit UID {vector} not found in catalog.",
                        manifest=manifest_name,
                        target=vector,
                    )
                )
            if vector not in canary_vectors:
                findings.append(
                    _finding(
                        "UNTESTED_ATTACK_VECTOR",
                        f"Declared attack vector {vector} in {manifest_name} has no exercised canary.",
                        manifest=manifest_name,
                        target=vector,
                    )
                )
        if vectors and not countermeasures:
            findings.append(
                _finding(
                    "UNPROTECTED_ATTACK_VECTOR",
                    f"Manifest {manifest_name} declares attack vectors without a countermeasure.",
                    manifest=manifest_name,
                )
            )
        for countermeasure in countermeasures:
            if countermeasure not in defense_catalog:
                findings.append(
                    _finding(
                        "UNRESOLVED_COUNTERMEASURE_UID",
                        f"Manifest {manifest_name} declares countermeasure {countermeasure} not found in a defense catalog.",
                        manifest=manifest_name,
                        target=countermeasure,
                    )
                )

    for tested_vector in sorted(canary_vectors):
        if (
            tested_vector not in all_declared_vectors
            and not tested_vector.startswith("cognitive_exploits:coercion:")
        ):
            findings.append(
                _finding(
                    "ORPHAN_CANARY_TEST",
                    f"Canary test exercises {tested_vector}, but no manifest declares this vector.",
                    target=tested_vector,
                )
            )
    return _sorted_findings(findings)


def verify_findings_against_baseline(
    findings: list[dict[str, Any]], baseline_path: str | os.PathLike[str] = BASELINE_PATH
) -> list[dict[str, Any]]:
    """Ensure new finding identities cannot replace old ones at the same count."""
    path = Path(baseline_path)
    if not path.is_file():
        return [
            _finding(
                "MISSING_BASELINE",
                f"Shrink-only baseline is missing: {path}",
                path=str(path),
            )
        ]
    try:
        baseline = _load_json_object(path)
    except (OSError, UnicodeError, ValueError, json.JSONDecodeError) as error:
        return [
            _finding(
                "MALFORMED_BASELINE",
                f"Shrink-only baseline cannot be parsed: {error}",
                path=str(path),
            )
        ]
    identities = baseline.get("finding_identities")
    count = baseline.get("finding_count")
    if (
        baseline.get("schema_version") != BASELINE_SCHEMA
        or type(count) is not int
        or type(identities) is not list
        or any(type(value) is not str for value in identities)
        or identities != sorted(set(identities))
        or count != len(identities)
    ):
        return [
            _finding(
                "MALFORMED_BASELINE",
                "Baseline must use v2 and contain sorted, unique identities matching finding_count.",
                path=str(path),
            )
        ]
    baseline_identities = set(identities)
    unexpected = sorted(
        {_finding_identity(finding) for finding in findings} - baseline_identities
    )
    return [
        _finding(
            "NEW_FINDING_NOT_IN_BASELINE",
            "Current audit has a finding identity absent from the shrink-only baseline.",
            path=str(path),
            target=identity,
        )
        for identity in unexpected
    ]


def _write_baseline(path: Path, findings: list[dict[str, Any]]) -> None:
    identities = sorted({_finding_identity(finding) for finding in findings})
    payload = {
        "schema_version": BASELINE_SCHEMA,
        "finding_count": len(identities),
        "finding_identities": identities,
    }
    # newline is forced: on Windows write_text translates "\n" to CRLF, and this
    # repository is LF-only ("* text eol=lf"). An authorised baseline write must
    # not dirty the very file it is recording.
    path.write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Cognitive Warfare Mechanical Binding Gate")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--write-baseline",
        action="store_true",
        help="Write the current identity baseline (requires OMEGA_AUTHORIZE_BASELINE_WRITE=1).",
    )
    mode.add_argument(
        "--verify", action="store_true", help="Verify against the shrink-only identity baseline."
    )
    args = parser.parse_args(argv)

    findings = run_gate_audit()
    if args.write_baseline:
        if os.environ.get("OMEGA_AUTHORIZE_BASELINE_WRITE") != "1":
            print("REFUSAL: --write-baseline requires OMEGA_AUTHORIZE_BASELINE_WRITE=1")
            return 1
        _write_baseline(Path(BASELINE_PATH), findings)
        print(f"Wrote authorized baseline with {len(findings)} finding identities to {BASELINE_PATH}")
        return 0

    baseline_findings = verify_findings_against_baseline(findings)
    print("=== Cognitive Warfare Binding Gate ===")
    print(f"Current findings: {len(findings)}")
    for finding in findings:
        print(f"  [{finding['code']}] {finding['message']}")
    for finding in baseline_findings:
        print(f"  [{finding['code']}] {finding['message']}")
    if baseline_findings:
        print("GATE FAILED: baseline verification refused new or invalid finding identities.")
        return 1
    print("GATE PASSED: current findings are within the shrink-only identity baseline.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
