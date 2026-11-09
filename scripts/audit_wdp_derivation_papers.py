#!/usr/bin/env python3
"""Audit WDP Derivation Papers for structural, Claim Hygiene, DAG, Lean, and Python oracle integrity.

Enforces:
1. Exact §1 through §4 section headers.
2. Complete absence of Claim Hygiene forbidden terms.
3. YAML frontmatter completeness and validity.
4. Exact correspondence of `id`, `code`, `lean_module`, and `lean_theorems` against `dag/derivation_dag.json`
   (including `lean_module: "NONE"` and `lean_theorems: []` iff the DAG node has `lean_module: null`).
5. Existence of declared Lean module on disk under `lean4/` and every declared theorem in that module.
6. Domain-bound `python_oracle` (rejecting generic `wdp/core.py` or `po/core.py` fallbacks on non-core modules).
7. Existence of all 4-tier test files and verification that `test_tiers.unit` imports/references `python_oracle`.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DAG_PATH = ROOT / "dag" / "derivation_dag.json"
TARGET_DIRS = [
    ROOT / "dag" / "derivations" / "01_pregenesis",
    ROOT / "dag" / "derivations" / "03_finite_obstruction",
    ROOT / "dag" / "derivations" / "06_wdp",
]
LEAN_DIR = ROOT / "lean4"

FORBIDDEN_PHRASES = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "guarantee",
    "guaranteed",
    "guaranteeing",
    "mathematically verifies",
    "mathematically verify",
    "mathematically verified",
    "mathematical verification",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "flawlessly",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "metaphysical",
    "ontology",
    "philosophy",
    "philosophical",
)

FORBIDDEN_REGEX = re.compile(
    r"\b(?:" + "|".join(re.escape(p) for p in FORBIDDEN_PHRASES) + r")\b",
    re.IGNORECASE,
)

REQUIRED_SECTIONS = [
    "## §1. Mathematical Statement",
    "## §2. Formal Proof Correspondence",
    "## §3. Computational Complexity / Mechanics",
    "## §4. Falsification Criteria / Negative Controls",
]

DECL_REGEX = re.compile(
    r"^(?:protected\s+)?(?:theorem|lemma|def|inductive|structure|class)\s+([a-zA-Z0-9_']+)",
    re.MULTILINE,
)

ALLOWED_WDP_CORE_MODULES = {
    "WitnessedDifference.Core",
    "WitnessedDifference.Difference",
    "PrimitiveDifference",
    "MirrorNonIdentification",
    "ZeroEquivalence",
    "TorsorAndOperations",
}

DISALLOWED_PO_CORE_NODES = {
    "TFQ-0679",
    "TFQ-0680",
    "TFQ-0681",
    "TFQ-0682",
    "TFQ-0683",
    "TFQ-0684",
    "TFQ-0685",
}


def unit_test_references_oracle(unit_rel: str, oracle_rel: str, root: Path = ROOT) -> bool:
    """Verify that `unit_rel` imports or references the module/package of `oracle_rel`."""
    unit_path = root / unit_rel
    if not unit_path.is_file():
        return False
    unit_text = unit_path.read_text(encoding="utf-8")
    mod_stem = Path(oracle_rel).stem
    if oracle_rel.startswith("code/python/src/"):
        rel_src = Path(oracle_rel).relative_to("code/python/src").with_suffix("")
        parts = rel_src.parts
        dotted = ".".join(parts)
        if re.search(r"\b" + re.escape(dotted) + r"\b", unit_text):
            return True
        if len(parts) >= 3 or parts[0] == "gauge_selection":
            parent_pkg = ".".join(parts[:-1])
            if re.search(r"\b" + re.escape(parent_pkg) + r"\b", unit_text):
                return True
        return False
    return bool(re.search(r"\b" + re.escape(mod_stem) + r"\b", unit_text))


def _normalize_thm_name(thm: str, mod_name: str) -> str:
    prefix = mod_name + "."
    if thm.startswith(prefix):
        return thm[len(prefix) :]
    return thm


def audit_single_paper_text(
    paper_name: str,
    content: str,
    dag_nodes_by_id: dict[str, dict],
    root: Path = ROOT,
    modules_verified: set[str] | None = None,
) -> tuple[list[str], int]:
    """Audit a single derivation paper's markdown text and return `(errors, theorems_verified)`."""
    errors: list[str] = []
    theorems_verified = 0
    lean_dir = root / "lean4"
    if modules_verified is None:
        modules_verified = set()

    # 1. Section Header Checks
    for sec in REQUIRED_SECTIONS:
        if sec not in content:
            errors.append(f"{paper_name}: Missing required section header '{sec}'")

    # 2. Claim Hygiene Forbidden Term Checks
    for match in FORBIDDEN_REGEX.finditer(content):
        errors.append(
            f"{paper_name}: Forbidden Claim Hygiene term '{match.group(0)}' found"
        )

    # 3. YAML Frontmatter Parsing
    fm_match = re.search(r"^---\n(.*?)\n---", content, re.DOTALL)
    if not fm_match:
        errors.append(f"{paper_name}: Missing YAML frontmatter")
        return errors, theorems_verified
    fm = fm_match.group(1)

    m_id = re.search(r'id:\s*"([^"]+)"', fm)
    m_code = re.search(r'code:\s*"([^"]+)"', fm)
    m_mod = re.search(r'lean_module:\s*"([^"]+)"', fm)
    if not m_id or not m_code or not m_mod:
        errors.append(f"{paper_name}: Missing 'id', 'code', or 'lean_module' in YAML frontmatter")
        return errors, theorems_verified
    nid = m_id.group(1)
    code_val = m_code.group(1)
    mod_name = m_mod.group(1)

    # 4. Cross-check against dag/derivation_dag.json
    if nid not in dag_nodes_by_id:
        errors.append(f"{paper_name}: Node id '{nid}' not found in dag/derivation_dag.json")
        return errors, theorems_verified
    dag_node = dag_nodes_by_id[nid]
    if dag_node["code"] != code_val:
        errors.append(
            f"{paper_name}: code '{code_val}' does not match DAG node {nid} code '{dag_node['code']}'"
        )

    dag_lean_mod = dag_node.get("artifacts", {}).get("lean_module")
    dag_lean_thms = list(dag_node.get("artifacts", {}).get("lean_theorems") or [])

    # Parse lean_theorems in YAML frontmatter
    empty_thms = bool(re.search(r"lean_theorems:\s*\[\s*\]", fm))
    thms_match = re.findall(r'lean_theorems:\s*\n((?:\s*-\s*"[^"]+"\s*\n?)+)', fm)
    if empty_thms:
        thm_list: list[str] = []
    elif thms_match:
        thm_list = [
            re.search(r'"([^"]+)"', line).group(1)
            for line in thms_match[0].strip().split("\n")
            if line.strip()
        ]
    else:
        errors.append(f"{paper_name}: Missing or malformed 'lean_theorems' in YAML frontmatter")
        return errors, theorems_verified

    if dag_lean_mod is None:
        if mod_name != "NONE" or len(thm_list) != 0:
            errors.append(
                f"{paper_name}: DAG node {nid} has lean_module=null, so manuscript must declare "
                f'lean_module: "NONE" and lean_theorems: [] (got lean_module={mod_name!r}, '
                f"lean_theorems={thm_list!r})"
            )
    else:
        if mod_name != dag_lean_mod:
            errors.append(
                f"{paper_name}: lean_module '{mod_name}' does not match DAG node {nid} "
                f"lean_module '{dag_lean_mod}'"
            )
        if not thm_list:
            errors.append(f"{paper_name}: Missing or empty 'lean_theorems' for Lean-backed node {nid}")
            return errors, theorems_verified

        # 5. Lean Module File & Theorem Existence Check
        rel_lean_path = Path(*mod_name.split(".")).with_suffix(".lean")
        lean_file = lean_dir / rel_lean_path
        if not lean_file.is_file():
            errors.append(
                f"{paper_name}: Declared lean_module '{mod_name}' file not found: lean4/{rel_lean_path}"
            )
            return errors, theorems_verified
        modules_verified.add(mod_name)

        lean_text = lean_file.read_text(encoding="utf-8")
        decls = set(DECL_REGEX.findall(lean_text))
        thm_only_decls = set(
            re.findall(r"^(?:protected\s+)?(?:theorem|lemma)\s+([a-zA-Z0-9_']+)", lean_text, re.MULTILINE)
        )
        dag_norm_thms = {_normalize_thm_name(t, mod_name) for t in dag_lean_thms} | {
            t.split(".")[-1] for t in dag_lean_thms
        }

        for thm in thm_list:
            theorems_verified += 1
            short_thm = thm.split(".")[-1]
            norm_thm = _normalize_thm_name(thm, mod_name)
            if short_thm not in decls and not re.search(
                r"\b" + re.escape(short_thm) + r"\b", lean_text
            ):
                errors.append(
                    f"{paper_name}: Declared theorem '{thm}' not found in {mod_name} (lean4/{rel_lean_path})"
                )
            if (
                short_thm in thm_only_decls
                and dag_norm_thms
                and norm_thm not in dag_norm_thms
                and short_thm not in dag_norm_thms
            ):
                errors.append(
                    f"{paper_name}: Declared theorem '{thm}' is not registered on DAG node {nid} "
                    f"in dag/derivation_dag.json"
                )

    # 6. Python Oracle Existence & Domain-Specificity Check
    m_py = re.search(r'python_oracle:\s*"([^"]+)"', fm)
    py_oracle_rel = ""
    if not m_py:
        errors.append(f"{paper_name}: Missing 'python_oracle' in YAML frontmatter")
    else:
        py_oracle_rel = m_py.group(1)
        if not (root / py_oracle_rel).is_file():
            errors.append(
                f"{paper_name}: Declared python_oracle '{py_oracle_rel}' file not found on disk"
            )
        if (
            py_oracle_rel == "code/python/src/wdp/core.py"
            and mod_name not in ALLOWED_WDP_CORE_MODULES
        ):
            errors.append(
                f"{paper_name}: Generic fallback python_oracle 'code/python/src/wdp/core.py' "
                f"is not permitted for lean_module '{mod_name}'"
            )
        if py_oracle_rel == "code/python/src/po/core.py" and nid in DISALLOWED_PO_CORE_NODES:
            errors.append(
                f"{paper_name}: Generic fallback python_oracle 'code/python/src/po/core.py' "
                f"is not permitted for node '{nid}' ({mod_name})"
            )

    # 7. 4-Tier Test Existence, Location & Unit-to-Oracle Binding Check
    for tier in ("unit", "integration", "e2e", "mutation"):
        m_tier = re.search(rf'{tier}:\s*"([^"]+)"', fm)
        if not m_tier:
            errors.append(f"{paper_name}: Missing test_tiers.{tier} in YAML frontmatter")
        else:
            tier_rel = m_tier.group(1)
            expected_prefix = f"code/python/tests/{tier}/"
            if not tier_rel.startswith(expected_prefix):
                errors.append(
                    f"{paper_name}: test_tiers.{tier} '{tier_rel}' must reside under '{expected_prefix}'"
                )
            if not (root / tier_rel).is_file():
                errors.append(
                    f"{paper_name}: Declared test_tiers.{tier} '{tier_rel}' file not found on disk"
                )
            elif tier == "unit" and py_oracle_rel and (root / py_oracle_rel).is_file():
                if not unit_test_references_oracle(tier_rel, py_oracle_rel, root=root):
                    errors.append(
                        f"{paper_name}: test_tiers.unit '{tier_rel}' does not import or reference "
                        f"declared python_oracle '{py_oracle_rel}'"
                    )

    return errors, theorems_verified


def audit_papers(root: Path = ROOT) -> int:
    dag_data = json.loads((root / "dag" / "derivation_dag.json").read_text(encoding="utf-8"))
    dag_nodes_by_id = {n["id"]: n for n in dag_data["nodes"]}

    target_dirs = [
        root / "dag" / "derivations" / "01_pregenesis",
        root / "dag" / "derivations" / "03_finite_obstruction",
        root / "dag" / "derivations" / "06_wdp",
    ]

    files = []
    for d in target_dirs:
        if d.is_dir():
            files.extend(sorted(d.glob("*.md")))
    print(f"Auditing {len(files)} derivation papers across {[d.name for d in target_dirs]}...")

    errors: list[str] = []
    total_theorems_verified = 0
    modules_verified: set[str] = set()

    for paper_path in files:
        paper_errs, thm_cnt = audit_single_paper_text(
            paper_path.name,
            paper_path.read_text(encoding="utf-8"),
            dag_nodes_by_id,
            root=root,
            modules_verified=modules_verified,
        )
        errors.extend(paper_errs)
        total_theorems_verified += thm_cnt

    if errors:
        print(f"\nAUDIT FAILED with {len(errors)} error(s):")
        for err in errors:
            print(f"  [ERROR] {err}")
        return 1

    print("\nAUDIT PASSED:")
    print(f"  - Verified papers: {len(files)}")
    print(f"  - Verified Lean modules: {len(modules_verified)}")
    print(f"  - Verified Lean theorems: {total_theorems_verified}")
    print(
        "  - All structural sections, DAG bindings, domain-bound Python oracles, "
        "Pillar 3 test_tiers, and Claim Hygiene tokens strictly satisfied."
    )
    return 0


if __name__ == "__main__":
    sys.exit(audit_papers())
