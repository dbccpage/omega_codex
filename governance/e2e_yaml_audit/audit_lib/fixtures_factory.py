"""Synthetic mini-repo and poisoned-artifact factory for hermetic `selftests/`."""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

import yaml

from audit_lib.dag_validators import (
    EXPECTED_DAG_COUNTS,
    EXPECTED_DAG_NON_DERIVATION_FILES,
)
from audit_lib.governance_validators import (
    PINNED_BOILERPLATE_SHA256,
    canonical_lean_record_path,
    canonical_rust_record_path,
)
from audit_lib.yaml_fastload import sha256_bytes


def make_companion_doc(
    source_rel: str,
    source_bytes: bytes,
    language: str,
    *,
    level: str = "L4",
    gates: dict[str, str | None] | None = None,
    is_complete: bool = True,
    composite_grade: str | None = None,
    score_token: str | None = None,
    profile: str | None = None,
    grade_ceiling: str | None = None,
    evaluation_timestamp: str = "2026-11-24T00:00:00Z",
) -> dict[str, Any]:
    """Build a valid `tfqm.contract-score.v1` + `2.0.0` companion document dict."""
    src_sha = sha256_bytes(source_bytes)
    gates_val = dict(gates or {"G1": "C", "G2": "C", "G3": "C", "G4": "C", "G5": "C"})
    order = ("E", "D", "C", "B", "A", "A+")
    assessed_vals = [v for v in gates_val.values() if v is not None]
    if composite_grade is None and is_complete and len(assessed_vals) == 5:
        composite_grade = min(assessed_vals, key=order.index)
    if score_token is None and is_complete and composite_grade is not None:
        score_token = f"{level}{composite_grade}"
    computed_ceiling = grade_ceiling if grade_ceiling is not None else (
        min(assessed_vals, key=order.index) if assessed_vals else "D"
    )

    contract_obj: dict[str, Any] = {
        "schema_id": "tfqm.source-contract.v1",
        "authority_effect": "None",
        "artifact": {
            "path": source_rel,
            "sha256": src_sha,
            "language": language,
        },
        "owned_invariants": ["Deterministic bounded check."],
    }
    contract_raw = json.dumps(contract_obj, indent=2, sort_keys=True) + "\n"
    contract_bytes = contract_raw.encode("utf-8")
    contract_sha = sha256_bytes(contract_bytes)

    score_obj: dict[str, Any] = {
        "schema_version": "2.0.0",
        "artifact": {
            "path": source_rel,
            "sha256": src_sha,
            "language": language,
        },
        "profile": profile or ("Exact" if language != "Lean 4" else "Symbolic/Formal"),
        "level": level,
        "gates": gates_val,
        "composite_grade": composite_grade,
        "score_token": score_token,
        "is_complete": is_complete,
        "grade_ceiling": computed_ceiling,
        "evaluation_timestamp": evaluation_timestamp,
        "rubric": {"path": "SCORING.md", "sha256": "0" * 64},
        "evidence": [{"path": source_rel, "sha256": src_sha}],
    }
    score_raw = json.dumps(score_obj, indent=2, sort_keys=True) + "\n"
    score_bytes = score_raw.encode("utf-8")
    score_sha = sha256_bytes(score_bytes)

    return {
        "AuthorityEffect": "None",
        "artifact": source_rel,
        "schema_version": "tfqm.contract-score.v1",
        "contract": copy.deepcopy(contract_obj),
        "current_contract": contract_sha,
        "current_scoring": score_sha,
        "contract_history": [
            {
                "bytes": len(contract_bytes),
                "original_paths": [source_rel],
                "raw_utf8": contract_raw,
                "record": contract_obj,
                "sha256": contract_sha,
            }
        ],
        "scoring_history": [
            {
                "bytes": len(score_bytes),
                "original_paths": [source_rel],
                "raw_utf8": score_raw,
                "record": score_obj,
                "sha256": score_sha,
            }
        ],
    }


def make_policy(support_exceptions: dict[str, dict[str, str]] | None = None) -> dict[str, Any]:
    return {
        "schema_version": "tfqm.governance-policy.v1",
        "floor": {"min_level": "L4", "min_grade": "D"},
        "pinned_boilerplate": [
            {"glob": "code/rust/**/build.rs", "sha256": PINNED_BOILERPLATE_SHA256}
        ],
        "support_exceptions": support_exceptions or {},
    }


def make_baseline(entries: dict[str, dict[str, str]] | None = None) -> dict[str, Any]:
    return {
        "schema_version": "tfqm.governance-baseline.v1",
        "entries": entries or {},
    }


def build_valid_inventory(
    code_files: list[str],
    dir_count: int,
) -> dict[str, Any]:
    """Build a valid `code_inventory.yaml` payload matching `code_files`."""
    entries: list[dict[str, Any]] = []
    ext_counts: dict[str, int] = {}
    for rel in sorted(code_files):
        parts = rel.split("/")
        folder = "/".join(parts[:-1])
        filename = parts[-1]
        dot_idx = filename.rfind(".")
        ext = "" if dot_idx <= 0 else filename[dot_idx:]
        ext_key = ext if ext else "<no_ext>"
        ext_counts[ext_key] = ext_counts.get(ext_key, 0) + 1

        if ext in (".rs", ".py"):
            comp: dict[str, Any] | None = {
                "tool": "lizard",
                "file_nloc": 10,
                "total_ccn": 2,
                "avg_ccn": 2.0,
                "max_ccn": 2,
                "methods": [
                    {
                        "name": "sample_fn",
                        "start_line": 1,
                        "end_line": 10,
                        "nloc": 10,
                        "ccn": 2,
                        "params": 1,
                        "is_test": False,
                    }
                ],
            }
        else:
            comp = None

        entries.append(
            {
                "folder": folder,
                "filename": filename,
                "extension": ext,
                "rel_path": rel,
                "role_summary": f"Bounded role summary for {filename}.",
                "tests": {"unit": 1 if ext in (".rs", ".py") else 0, "integration": 0, "e2e": 0, "mutation": 0},
                "complexity": comp,
            }
        )

    return {
        "schema_version": "omega.code_inventory.v1",
        "generated_at_utc": "2026-11-24T13:00:00Z",
        "root": "code",
        "total_non_build_files": len(entries),
        "total_directories": dir_count,
        "extension_counts": ext_counts,
        "complexity_tools_used": ["lizard", "mccabe"],
        "test_counting_methodology": "AST + #[test] attribution across 4 tiers.",
        "dag_master_summary_ref": "dag_master_extract.yaml",
        "files": entries,
    }


def build_valid_dag_manifest() -> dict[str, Any]:
    """Build a valid `dag_audit_manifest.yaml` classifying all 15 non-derivations files."""
    files_list: list[dict[str, Any]] = []
    for rel in EXPECTED_DAG_NON_DERIVATION_FILES:
        if rel in (
            "dag/README.md",
            "dag/codex_spine.json",
            "dag/derivation_dag.json",
            "dag/derivation_layout.tsv",
            "dag/derivations_ir.yaml",
        ) or rel.startswith("dag/taxonomy/"):
            disp = "live"
            consumers = ["code/rust/src/checks/checks_g09"]
            rationale = "Protected live DAG input consumed by checks_g09."
        elif rel.startswith("dag/evidence_relocation"):
            disp = "zero_consumer"
            consumers = []
            rationale = "Historical relocation record with zero code consumers; preserved."
        elif rel == "dag/test_gap_catalog_static.json":
            disp = "stale"
            consumers = ["apps/codex_search"]
            rationale = "Historical static snapshot retained for audit traceability."
        else:
            disp = "stale"
            consumers = ["code/rust/src/checks/checks_g09"]
            rationale = "Derived snapshot retained per preservation policy."
        files_list.append(
            {
                "rel_path": rel,
                "disposition": disp,
                "consumers": consumers,
                "rationale": rationale,
                "delete": False,
            }
        )
    return {
        "schema_version": "omega.dag_audit_manifest.v1",
        "files": files_list,
    }


def build_valid_dag_extract() -> dict[str, Any]:
    """Build a valid `dag_master_extract.yaml` matching EXPECTED_DAG_COUNTS."""
    return {
        "schema_version": "omega.dag_master_extract.v1",
        "derivation_dag": {
            "nodes": EXPECTED_DAG_COUNTS["nodes"],
            "edges": EXPECTED_DAG_COUNTS["edges"],
            "lean_modules": EXPECTED_DAG_COUNTS["lean_modules"],
            "lean_theorems": EXPECTED_DAG_COUNTS["lean_theorems"],
            "terms_catalog": EXPECTED_DAG_COUNTS["terms_catalog"],
        },
        "codex_spine": {
            "rungs": EXPECTED_DAG_COUNTS["codex_spine_rungs"],
            "bands": EXPECTED_DAG_COUNTS["codex_spine_bands"],
        },
        "derivation_layout_rows": EXPECTED_DAG_COUNTS["derivation_layout_rows"],
        "wdp_adversarial_critiques": {
            "wdp_nodes": EXPECTED_DAG_COUNTS["wdp_critiques_nodes"],
        },
    }


def create_synthetic_mini_repo(root: Path) -> Path:
    """Create a complete valid synthetic mini-repo under `root` for hermetic selftests."""
    code_samples: dict[str, bytes] = {
        "rust/src/lib.rs": b"pub fn add(a: i32, b: i32) -> i32 { a + b }\n",
        "rust/src/mod.rs.legacy": b"// legacy\n",
        "rust/src/prompt.rs.parked": b"// parked\n",
        "rust/src/tool.py": b"def helper(x):\n    return x + 1\n",
        "rust/src/.gitkeep": b"",
        "rust/src/contracts/nf.yaml": b'schema_version: "omega.contract.v1"\nrule: "|x| <= 1"\n',
        "rust/Makefile": b"all:\n\techo ok\n",
    }
    for rel, content in code_samples.items():
        p = root / "code" / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(content)

    # Excluded build dir (must never be counted)
    ignored = root / "code" / "rust" / "target" / "debug.rs"
    ignored.parent.mkdir(parents=True, exist_ok=True)
    ignored.write_bytes(b"fn ignored() {}\n")

    # Lean files (including Fqcd/FQCD case-parity sample)
    lean_samples: dict[str, bytes] = {
        "lean4/Fqcd/StrongCouplingAreaLaw.lean": b"theorem area_law : True := trivial\n",
        "lean4/Core.lean": b"theorem core_ok : True := trivial\n",
    }
    for rel, content in lean_samples.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(content)

    # Governance Rust & Lean companions
    for rel, content in code_samples.items():
        if not rel.endswith((".rs", ".py")):
            continue
        full_rel = f"code/{rel}"
        lang = "Rust" if rel.endswith(".rs") else "Python"
        comp_rel = canonical_rust_record_path(full_rel)
        if comp_rel is None:
            raise ValueError(f"Failed canonical Rust path mapping for {full_rel}")
        comp_path = root / comp_rel
        comp_path.parent.mkdir(parents=True, exist_ok=True)
        doc = make_companion_doc(full_rel, content, lang)
        comp_path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")

    for git_rel, content in (
        ("lean4/FQCD/StrongCouplingAreaLaw.lean", lean_samples["lean4/Fqcd/StrongCouplingAreaLaw.lean"]),
        ("lean4/Core.lean", lean_samples["lean4/Core.lean"]),
    ):
        comp_rel = canonical_lean_record_path(git_rel, lambda _: False)
        if comp_rel is None:
            raise ValueError(f"Failed canonical Lean path mapping for {git_rel}")
        comp_path = root / comp_rel
        comp_path.parent.mkdir(parents=True, exist_ok=True)
        doc = make_companion_doc(git_rel, content, "Lean 4")
        comp_path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")

    (root / "governance" / "policy.json").write_text(
        json.dumps(make_policy(), indent=2) + "\n", encoding="utf-8"
    )
    (root / "governance" / "baseline.json").write_text(
        json.dumps(make_baseline(), indent=2) + "\n", encoding="utf-8"
    )

    # Write root inventory & DAG YAMLs
    inv = build_valid_inventory(sorted(code_samples.keys()), dir_count=4)
    (root / "code_inventory.yaml").write_text(
        yaml.safe_dump(inv, sort_keys=False), encoding="utf-8"
    )
    (root / "dag_audit_manifest.yaml").write_text(
        yaml.safe_dump(build_valid_dag_manifest(), sort_keys=False), encoding="utf-8"
    )
    (root / "dag_master_extract.yaml").write_text(
        yaml.safe_dump(build_valid_dag_extract(), sort_keys=False), encoding="utf-8"
    )
    return root
