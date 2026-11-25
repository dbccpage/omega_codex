"""Validators for F5 covering Step -2 `dag/` outside `derivations/` audit and extract."""

from __future__ import annotations

import csv
import json
import re
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from audit_lib.repo_discovery import discover_dag_non_derivations

EXPECTED_DAG_NON_DERIVATION_FILES: tuple[str, ...] = (
    "dag/README.md",
    "dag/build_dag_inputs.json",
    "dag/codex_spine.json",
    "dag/derivation_dag.json",
    "dag/derivation_layout.tsv",
    "dag/derivations_ir.yaml",
    "dag/evidence_relocation.md",
    "dag/evidence_relocation_inventory.tsv",
    "dag/next_owed.md",
    "dag/taxonomy/.gitattributes",
    "dag/taxonomy/README.md",
    "dag/taxonomy/artifact_references.tsv",
    "dag/taxonomy/atlas_relocations.tsv",
    "dag/taxonomy/catalogue.py",
    "dag/taxonomy/compare_inventory.py",
    "dag/taxonomy/dag_subjects.tsv",
    "dag/taxonomy/derivation_folders.tsv",
    "dag/taxonomy/estate_folders.tsv",
    "dag/taxonomy/file_estate.tsv",
    "dag/taxonomy/inherited_discharges.json",
    "dag/taxonomy/inventory_comparison.json",
    "dag/taxonomy/inventory_path_differences.tsv",
    "dag/taxonomy/lean_migration_binding_audit.tsv",
    "dag/taxonomy/lean_source_bindings.tsv",
    "dag/taxonomy/normal_form_sources.tsv",
    "dag/taxonomy/reviews.json",
    "dag/taxonomy/source_ids.tsv",
    "dag/taxonomy/source_stage_topics.json",
    "dag/taxonomy/subject_claims.tsv",
    "dag/taxonomy/summary.json",
    "dag/taxonomy/test_catalogue.py",
    "dag/taxonomy/test_compare_inventory.py",
    "dag/taxonomy/vocabulary.json",
    "dag/terms_ledger.md",
    "dag/test_gap_catalog.json",
    "dag/test_gap_catalog.md",
    "dag/test_gap_catalog_static.json",
    "dag/tripartite_correspondence_audit.json",
    "dag/tripartite_correspondence_audit.md",
    "dag/wdp_adversarial_critiques.json",
)

PROTECTED_DAG_LIVE_FILES: frozenset[str] = frozenset(
    {
        "dag/README.md",
        "dag/codex_spine.json",
        "dag/derivation_dag.json",
        "dag/derivation_layout.tsv",
        "dag/derivations_ir.yaml",
        *(p for p in EXPECTED_DAG_NON_DERIVATION_FILES if p.startswith("dag/taxonomy/")),
    }
)

VALID_DISPOSITIONS: frozenset[str] = frozenset(
    {"live", "stale", "duplicate", "zero_consumer"}
)

_DISPOSITION_ALIASES: dict[str, str] = {
    "live": "live",
    "protected_live": "live",
    "stale": "stale",
    "stale_referenced": "stale",
    "duplicate": "duplicate",
    "duplicate_derived": "duplicate",
    "zero_consumer": "zero_consumer",
    "zero_consumer_candidate": "zero_consumer",
}

EXPECTED_DAG_COUNTS: dict[str, int] = {
    "nodes": 4796,
    "edges": 11216,
    "lean_modules": 967,
    "lean_theorems": 23520,
    "terms_catalog": 116,
    "codex_spine_rungs": 7,
    "codex_spine_bands": 7,
    "derivation_layout_rows": 2045,
    "wdp_critiques_nodes": 517,
}


def _normalize_dag_path(raw: str) -> str:
    p = raw.replace("\\", "/").strip()
    if p and not p.startswith("dag/"):
        return f"dag/{p}"
    return p


def _normalize_disposition(raw: Any) -> str | None:
    if not isinstance(raw, str):
        return None
    return _DISPOSITION_ALIASES.get(raw.strip().lower())


def _extract_manifest_entries(doc: dict[str, Any]) -> dict[str, dict[str, Any]] | None:
    candidate_keys = ("files", "dag_files", "entries", "classifications")
    present_keys = [k for k in candidate_keys if k in doc]
    if len(present_keys) != 1:
        return None
    raw: Any = doc[present_keys[0]]
    if isinstance(raw, dict):
        out: dict[str, dict[str, Any]] = {}
        for k, v in raw.items():
            if not isinstance(k, str) or not k.strip():
                return None
            if not isinstance(v, dict):
                return None
            norm = _normalize_dag_path(k)
            if norm in out:
                return None
            out[norm] = v
        return out
    if isinstance(raw, list):
        out = {}
        for item in raw:
            if not isinstance(item, dict):
                return None
            p = item.get("rel_path") or item.get("path") or item.get("filename")
            if not isinstance(p, str) or not p.strip():
                return None
            norm = _normalize_dag_path(p)
            if norm in out:
                return None
            out[norm] = item
        return out
    return None


def _has_non_empty_consumers(consumers: Any) -> bool:
    if isinstance(consumers, str):
        return bool(consumers.strip())
    if isinstance(consumers, int) and not isinstance(consumers, bool):
        return consumers > 0
    if isinstance(consumers, list):
        return any(_has_non_empty_consumers(item) for item in consumers)
    if isinstance(consumers, dict):
        return any(_has_non_empty_consumers(val) for val in consumers.values())
    return False


def validate_dag_audit_manifest(
    doc: Any,
    actual_dag_files: Sequence[str] = EXPECTED_DAG_NON_DERIVATION_FILES,
) -> list[str]:
    """Validate `dag_audit_manifest.yaml` covers all non-derivations files with dispositions & consumers."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return [f"dag_audit_manifest.yaml: expected mapping, got {type(doc).__name__}"]

    entries = _extract_manifest_entries(doc)
    if entries is None:
        return ["dag_audit_manifest.yaml: missing/invalid 'files' (or 'entries'/'classifications') with unique paths"]

    expected_set = {_normalize_dag_path(p) for p in actual_dag_files}
    expected_len = len(expected_set)
    found_set = set(entries.keys())
    if len(found_set) != expected_len:
        errors.append(
            f"dag_audit_manifest.yaml: expected {expected_len} classified files, got {len(found_set)}"
        )
    missing = sorted(expected_set - found_set)
    extra = sorted(found_set - expected_set)
    if missing:
        errors.append(f"dag_audit_manifest.yaml: missing classifications for {missing}")
    if extra:
        errors.append(f"dag_audit_manifest.yaml: unexpected files outside scope {extra}")

    for path, meta in sorted(entries.items()):
        raw_disp = meta.get("disposition") or meta.get("classification") or meta.get("status")
        disp = _normalize_disposition(raw_disp)
        if disp not in VALID_DISPOSITIONS:
            errors.append(
                f"{path}: invalid disposition {raw_disp!r}; expected one of {sorted(VALID_DISPOSITIONS)}"
            )
        consumers = meta.get("consumers") if "consumers" in meta else meta.get("consumer_refs")
        if not isinstance(consumers, (list, dict)):
            errors.append(f"{path}: missing list/dict 'consumers' / 'consumer_refs'")
        rationale = meta.get("rationale") or meta.get("reason") or meta.get("notes") or meta.get("role")
        if not isinstance(rationale, str) or not rationale.strip():
            errors.append(f"{path}: missing non-empty rationale/role/notes")
        if "delete" in meta and type(meta["delete"]) is not bool:
            errors.append(f"{path}: 'delete' must be bool, got {meta['delete']!r}")
        if path in PROTECTED_DAG_LIVE_FILES:
            if disp != "live":
                errors.append(f"{path}: protected DAG input must have disposition 'live', got {raw_disp!r}")
            if isinstance(consumers, (list, dict)) and not _has_non_empty_consumers(consumers):
                errors.append(f"{path}: protected DAG input must have non-empty consumers")
            del_val = meta.get("delete")
            action_val = meta.get("action")
            is_str_true = isinstance(del_val, str) and del_val.strip().lower() == "true"
            is_act_del = isinstance(action_val, str) and action_val.strip().lower() == "delete"
            if del_val is True or is_str_true or is_act_del:
                errors.append(f"{path}: protected DAG input must never be marked for deletion")

    return errors


def _section_int(section: Any, candidate_keys: Sequence[str]) -> int | None:
    if not isinstance(section, dict):
        return None
    for k in candidate_keys:
        v = section.get(k)
        if isinstance(v, int) and not isinstance(v, bool):
            return v
    return None


def _extract_metric_count(doc: dict[str, Any], label: str, keys: Sequence[str]) -> tuple[int | None, str | None]:
    """Resolve `label` from canonical sections first; return `(value, conflict_error)`."""
    canonical_vals: list[tuple[str, int]] = []
    has_canonical_section = False

    if label in ("nodes", "edges"):
        for sec_name in ("derivation_dag_summary", "derivation_dag"):
            if sec_name in doc:
                has_canonical_section = True
                val = _section_int(doc[sec_name], keys)
                if val is not None:
                    canonical_vals.append((sec_name, val))
    elif label == "lean_modules":
        for sec_name in ("derivation_dag_summary", "derivation_dag"):
            if sec_name in doc:
                has_canonical_section = True
                val = _section_int(doc[sec_name], keys)
                if val is not None:
                    canonical_vals.append((sec_name, val))
        if isinstance(doc.get("lean_inventory"), list):
            has_canonical_section = True
            canonical_vals.append(("lean_inventory", len(doc["lean_inventory"])))
    elif label == "lean_theorems":
        for sec_name in ("derivation_dag_summary", "derivation_dag"):
            if sec_name in doc:
                has_canonical_section = True
                val = _section_int(doc[sec_name], keys)
                if val is not None:
                    canonical_vals.append((sec_name, val))
        if isinstance(doc.get("lean_inventory"), list):
            has_canonical_section = True
            thm_sum = 0
            for m in doc["lean_inventory"]:
                if isinstance(m, dict):
                    tc = m.get("theorems_checked", m.get("theorem_count", 0))
                    if isinstance(tc, int) and not isinstance(tc, bool):
                        thm_sum += tc
            canonical_vals.append(("lean_inventory", thm_sum))
    elif label == "terms_catalog":
        for sec_name in ("derivation_dag_summary", "derivation_dag"):
            if sec_name in doc:
                has_canonical_section = True
                val = _section_int(doc[sec_name], keys)
                if val is not None:
                    canonical_vals.append((sec_name, val))
        if isinstance(doc.get("terms_catalog"), (list, dict)):
            has_canonical_section = True
            canonical_vals.append(("terms_catalog", len(doc["terms_catalog"])))
    elif label == "codex_spine_rungs":
        if "codex_spine" in doc:
            has_canonical_section = True
            spine = doc["codex_spine"]
            if isinstance(spine, dict):
                rungs = spine.get("rungs")
                if isinstance(rungs, list):
                    canonical_vals.append(("codex_spine.rungs", len(rungs)))
                else:
                    val = _section_int(spine, keys)
                    if val is not None:
                        canonical_vals.append(("codex_spine", val))
    elif label == "codex_spine_bands":
        if "codex_spine" in doc:
            has_canonical_section = True
            spine = doc["codex_spine"]
            if isinstance(spine, dict):
                bands = spine.get("bands")
                if isinstance(bands, list):
                    canonical_vals.append(("codex_spine.bands", len(bands)))
                else:
                    val = _section_int(spine, keys)
                    if val is not None:
                        canonical_vals.append(("codex_spine", val))
    elif label == "derivation_layout_rows":
        if "derivation_layout_summary" in doc:
            has_canonical_section = True
            val = _section_int(doc["derivation_layout_summary"], ("total_rows", *keys))
            if val is not None:
                canonical_vals.append(("derivation_layout_summary", val))
        top_val = _section_int(doc, keys)
        if top_val is not None:
            has_canonical_section = True
            canonical_vals.append(("top_level", top_val))
    elif label == "wdp_critiques_nodes":
        for sec_name in ("wdp_adversarial_critiques_summary", "wdp_adversarial_critiques"):
            if sec_name in doc:
                has_canonical_section = True
                val = _section_int(doc[sec_name], ("node_count", *keys))
                if val is not None:
                    canonical_vals.append((sec_name, val))

    if canonical_vals:
        distinct = {v for _, v in canonical_vals}
        if len(distinct) > 1:
            return None, f"dag_master_extract.yaml: conflicting canonical values for '{label}': {canonical_vals}"
        return canonical_vals[0][1], None

    if has_canonical_section:
        return None, None

    top_fallback = _section_int(doc, keys)
    if top_fallback is not None:
        return top_fallback, None
    return None, None


def validate_dag_master_extract(
    doc: Any,
    dag_json: dict[str, Any],
    spine_json: dict[str, Any],
    wdp_json: dict[str, Any],
    layout_row_count: int,
) -> list[str]:
    """Validate `dag_master_extract.yaml` matches live `dag/` source metrics and preserves key structures."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return [f"dag_master_extract.yaml: expected mapping, got {type(doc).__name__}"]

    actual_nodes = len(dag_json.get("nodes", []))
    actual_edges = len(dag_json.get("edges", []))
    lean_inv = dag_json.get("lean_inventory", [])
    actual_modules = len(lean_inv)
    actual_theorems = sum(
        int(m["theorems_checked"])
        if isinstance(m.get("theorems_checked"), int) and not isinstance(m.get("theorems_checked"), bool)
        else (
            int(m["theorem_count"])
            if isinstance(m.get("theorem_count"), int) and not isinstance(m.get("theorem_count"), bool)
            else len(m.get("theorems", []))
        )
        for m in lean_inv
        if isinstance(m, dict)
    )
    actual_terms = len(dag_json.get("terms_catalog", []))
    actual_rungs = len(spine_json.get("rungs", []))
    actual_bands = len(spine_json.get("bands", []))
    actual_wdp = len(wdp_json.get("ADV2_WDP_NODES", wdp_json.get("ADV1_WDP_CRITIQUES", [])))

    checks = [
        ("nodes", ("nodes", "node_count", "total_nodes"), actual_nodes),
        ("edges", ("edges", "edge_count", "total_edges"), actual_edges),
        ("lean_modules", ("lean_modules", "module_count", "total_modules", "lean_inventory_count"), actual_modules),
        ("lean_theorems", ("lean_theorems", "theorem_count", "total_theorems"), actual_theorems),
        ("terms_catalog", ("terms_catalog", "terms_count", "terms_catalog_count"), actual_terms),
        ("codex_spine_rungs", ("rungs", "rung_count"), actual_rungs),
        ("codex_spine_bands", ("bands", "band_count"), actual_bands),
        ("derivation_layout_rows", ("layout_rows", "derivation_layout_rows", "row_count"), layout_row_count),
        ("wdp_critiques_nodes", ("wdp_nodes", "wdp_critique_nodes", "adv2_nodes"), actual_wdp),
    ]
    for label, keys, expected_val in checks:
        found, conflict_err = _extract_metric_count(doc, label, keys)
        if conflict_err is not None:
            errors.append(conflict_err)
        elif found is None:
            errors.append(f"dag_master_extract.yaml: missing metric for '{label}' (keys {keys})")
        elif found != expected_val:
            errors.append(f"dag_master_extract.yaml: '{label}' expected {expected_val}, got {found}")

    return errors


def validate_dag_protected_files_intact(repo_root: Path) -> list[str]:
    """Verify all 15 non-derivations files exist in `dag/`, no YAML was injected, and key payloads parse."""
    errors: list[str] = []
    actual = discover_dag_non_derivations(repo_root)
    expected = list(EXPECTED_DAG_NON_DERIVATION_FILES)
    if actual != expected:
        missing = sorted(set(expected) - set(actual))
        extra = sorted(set(actual) - set(expected))
        errors.append(
            f"dag/ outside derivations/ drifted from {len(expected)} tracked files: missing={missing} extra={extra}"
        )

    layout_path = repo_root / "dag/derivation_layout.tsv"
    if not layout_path.is_file():
        errors.append("missing protected dag/derivation_layout.tsv")
    else:
        with layout_path.open("r", encoding="utf-8", newline="") as fh:
            rows = list(csv.reader(fh, delimiter="\t"))
        if not rows:
            errors.append("dag/derivation_layout.tsv is empty")
        else:
            header = rows[0]
            expected_header = ["previous_path", "current_path", "previous_git_blob", "kind"]
            if header != expected_header:
                errors.append(f"dag/derivation_layout.tsv header expected {expected_header}, got {header}")
            bad_widths = [idx for idx, r in enumerate(rows) if len(r) != len(header)]
            if bad_widths:
                errors.append(
                    f"dag/derivation_layout.tsv inconsistent column width at row(s) {bad_widths[:5]}"
                )
            data_rows = len(rows) - 1
            if data_rows != EXPECTED_DAG_COUNTS["derivation_layout_rows"]:
                errors.append(
                    f"dag/derivation_layout.tsv data rows expected {EXPECTED_DAG_COUNTS['derivation_layout_rows']}, got {data_rows}"
                )

    dag_path = repo_root / "dag/derivation_dag.json"
    if not dag_path.is_file():
        errors.append("missing protected dag/derivation_dag.json")
    else:
        try:
            dag_data = json.loads(dag_path.read_bytes())
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append(f"dag/derivation_dag.json invalid JSON: {exc}")
        else:
            if not isinstance(dag_data, dict):
                errors.append("dag/derivation_dag.json must be JSON object")
            else:
                if len(dag_data.get("nodes", [])) != EXPECTED_DAG_COUNTS["nodes"]:
                    errors.append(
                        f"dag/derivation_dag.json node count expected {EXPECTED_DAG_COUNTS['nodes']}, got {len(dag_data.get('nodes', []))}"
                    )
                if len(dag_data.get("edges", [])) != EXPECTED_DAG_COUNTS["edges"]:
                    errors.append(
                        f"dag/derivation_dag.json edge count expected {EXPECTED_DAG_COUNTS['edges']}, got {len(dag_data.get('edges', []))}"
                    )
                if len(dag_data.get("lean_inventory", [])) != EXPECTED_DAG_COUNTS["lean_modules"]:
                    errors.append(
                        f"dag/derivation_dag.json lean_inventory expected {EXPECTED_DAG_COUNTS['lean_modules']}, got {len(dag_data.get('lean_inventory', []))}"
                    )
                if not isinstance(dag_data.get("claim_hygiene_scope"), dict):
                    errors.append("dag/derivation_dag.json missing claim_hygiene_scope dict")

    spine_path = repo_root / "dag/codex_spine.json"
    if not spine_path.is_file():
        errors.append("missing protected dag/codex_spine.json")
    else:
        try:
            spine_data = json.loads(spine_path.read_bytes())
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append(f"dag/codex_spine.json invalid JSON: {exc}")
        else:
            if not isinstance(spine_data, dict):
                errors.append("dag/codex_spine.json must be JSON object")
            else:
                if len(spine_data.get("rungs", [])) != EXPECTED_DAG_COUNTS["codex_spine_rungs"]:
                    errors.append(
                        f"dag/codex_spine.json rungs expected {EXPECTED_DAG_COUNTS['codex_spine_rungs']}, got {len(spine_data.get('rungs', []))}"
                    )
                if len(spine_data.get("bands", [])) != EXPECTED_DAG_COUNTS["codex_spine_bands"]:
                    errors.append(
                        f"dag/codex_spine.json bands expected {EXPECTED_DAG_COUNTS['codex_spine_bands']}, got {len(spine_data.get('bands', []))}"
                    )

    wdp_path = repo_root / "dag/wdp_adversarial_critiques.json"
    if not wdp_path.is_file():
        errors.append("missing protected dag/wdp_adversarial_critiques.json")
    else:
        try:
            wdp_data = json.loads(wdp_path.read_bytes())
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append(f"dag/wdp_adversarial_critiques.json invalid JSON: {exc}")
        else:
            if not isinstance(wdp_data, dict):
                errors.append("dag/wdp_adversarial_critiques.json must be JSON object")
            else:
                adv2 = wdp_data.get("ADV2_WDP_NODES")
                if not isinstance(adv2, (list, dict)) or len(adv2) != EXPECTED_DAG_COUNTS["wdp_critiques_nodes"]:
                    got = len(adv2) if isinstance(adv2, (list, dict)) else type(adv2).__name__
                    errors.append(
                        f"dag/wdp_adversarial_critiques.json ADV2_WDP_NODES expected {EXPECTED_DAG_COUNTS['wdp_critiques_nodes']}, got {got}"
                    )

    readme_path = repo_root / "dag/README.md"
    if not readme_path.is_file():
        errors.append("missing protected dag/README.md")
    else:
        try:
            readme_text = readme_path.read_text(encoding="utf-8")
        except UnicodeDecodeError as exc:
            errors.append(f"dag/README.md invalid UTF-8: {exc}")
        else:
            expected_nodes = EXPECTED_DAG_COUNTS["nodes"]
            nodes_str = str(expected_nodes)
            nodes_comma = f"{expected_nodes:,}"
            nodes_pattern = rf"(?<!\d)(?:{re.escape(nodes_str)}|{re.escape(nodes_comma)})(?!\d)"
            if not readme_text.strip():
                errors.append("dag/README.md is empty")
            elif re.search(nodes_pattern, readme_text) is None:
                errors.append(f"dag/README.md missing {nodes_comma} node reference")

    return errors
