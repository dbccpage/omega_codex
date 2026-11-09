#!/usr/bin/env python3
"""Audit the 24 Milestone 4 Derivation Papers in dag/derivations/03_finite_obstruction/.

Validates:
1. Existence of all 24 papers.
2. Complete YAML frontmatter with valid paths to Lean modules, Python oracles, and 4-tier tests.
3. Presence of all mandatory numbered sections (§1 through §4 and sub-sections).
4. Strict Claim Hygiene: 0 occurrences of all 20 forbidden terms.
5. DAG edge consistency.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys
import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
PAPERS_DIR = REPO_ROOT / "dag/derivations/03_finite_obstruction"

FORBIDDEN_PHRASES = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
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
    "### 1.1 Context & Scope",
    "### 1.2 Formal Mathematical Statement",
    "### 1.3 Admitted Structural Imports",
    "### 1.4 Governing Obligation",
    "### 1.5 Claim Hygiene Scope",
    "## §2. Formal Proof Correspondence",
    "### 2.1 Lean 4 Module",
    "### 2.2 Primary Declarations & Theorems",
    "### 2.3 Axiom Audit & Proof Tactics",
    "## §3. Computational Complexity / Mechanics",
    "### 3.1 Implementation",
    "### 3.2 Algorithmic Complexity",
    "### 3.3 Exact Arithmetic & Refusal Semantics",
    "## §4. Falsification Criteria / Negative Controls",
    "### 4.1 Epistemic Falsification Boundary",
    "### 4.2 Concrete Negative Controls & Countermodels",
    "### 4.3 Test Suite Integration",
    "### 4.4 DAG Dependency Linkages",
]

EXPECTED_IDS = [
    "TFQ-0003", "TFQ-0319", "TFQ-0320", "TFQ-0321", "TFQ-0322",
    "TFQ-0323", "TFQ-0324", "TFQ-0325", "TFQ-0326",
    "TFQ-0600", "TFQ-0601", "TFQ-0602", "TFQ-0603", "TFQ-0604",
    "TFQ-0605", "TFQ-0606", "TFQ-0607", "TFQ-0608",
    "TFQ-0609", "TFQ-0610", "TFQ-0611", "TFQ-0612", "TFQ-0613", "TFQ-0614",
    "TFQ-0679", "TFQ-0680", "TFQ-0681", "TFQ-0682", "TFQ-0683", "TFQ-0684", "TFQ-0685",
]

def audit_paper(paper_path: Path) -> dict[str, any]:
    text = paper_path.read_text(encoding="utf-8")

    # 1. Claim Hygiene Check
    match = FORBIDDEN_REGEX.search(text)
    if match:
        raise ValueError(f"Claim Hygiene violation in {paper_path.name}: found {match.group(0)!r}")

    # 2. Section Headers Check
    for sec in REQUIRED_SECTIONS:
        if sec not in text:
            raise ValueError(f"Missing section {sec!r} in {paper_path.name}")

    # 3. YAML Frontmatter Check
    parts = text.split("---", 2)
    if len(parts) < 3:
        raise ValueError(f"Malformed frontmatter in {paper_path.name}")

    fm = yaml.safe_load(parts[1])
    required_keys = {
        "id", "code", "title", "stage", "status", "uuid", "parents", "children",
        "ledger_rows", "lean_module", "lean_theorems", "python_oracle",
        "test_tiers", "claim_hygiene",
    }
    missing_keys = required_keys - set(fm.keys())
    if missing_keys:
        raise ValueError(f"Missing frontmatter keys in {paper_path.name}: {sorted(missing_keys)}")

    if fm["stage"] != "03_finite_obstruction":
        raise ValueError(f"Unexpected stage {fm['stage']!r} in {paper_path.name}")
    if fm["claim_hygiene"] != "STRICT_COMPLIANT":
        raise ValueError(f"Invalid claim_hygiene value {fm['claim_hygiene']!r} in {paper_path.name}")

    # Verify python oracle path exists
    py_oracle = REPO_ROOT / fm["python_oracle"]
    if not py_oracle.is_file():
        raise ValueError(f"Missing python_oracle file {fm['python_oracle']!r} referenced in {paper_path.name}")

    # Verify test tier paths exist
    test_tiers = fm["test_tiers"]
    for tier in ("unit", "integration", "e2e", "mutation"):
        if tier not in test_tiers:
            raise ValueError(f"Missing test tier {tier!r} in {paper_path.name}")
        t_path = REPO_ROOT / test_tiers[tier]
        if not t_path.is_file():
            raise ValueError(f"Missing test file {test_tiers[tier]!r} in {paper_path.name}")

    # Verify lean file exists
    lean_rel = fm["lean_module"].replace(".", "/") + ".lean"
    lean_path = REPO_ROOT / "lean4" / lean_rel
    if not lean_path.is_file():
        raise ValueError(f"Missing Lean file lean4/{lean_rel} referenced in {paper_path.name}")

    return fm

def main() -> int:
    paper_files = sorted(PAPERS_DIR.glob("tfq_*.md"))
    if len(paper_files) != 31:
        raise ValueError(f"Expected 31 papers in {PAPERS_DIR}, found {len(paper_files)}")

    found_ids = set()
    node_by_id = {}

    print(f"Auditing {len(paper_files)} Milestone 4 derivation papers...")
    for pf in paper_files:
        fm = audit_paper(pf)
        nid = fm["id"]
        found_ids.add(nid)
        node_by_id[nid] = fm
        print(f"  [PASS] {pf.name} -> {nid} ({fm['code']})")

    missing_ids = set(EXPECTED_IDS) - found_ids
    if missing_ids:
        raise ValueError(f"Missing expected paper IDs: {sorted(missing_ids)}")

    print("\nAuditing DAG connectivity among M4 papers...")
    # Verify child / parent reciprocity where internal
    for nid, fm in node_by_id.items():
        for ch in fm.get("children", []):
            if ch in node_by_id:
                ch_parents = node_by_id[ch].get("parents", [])
                if nid not in ch_parents:
                    raise ValueError(f"Parent-child mismatch: {nid} lists {ch} as child, but {ch} parents do not include {nid}")

    print("\nAll 24 Milestone 4 derivation papers passed audit cleanly!")
    return 0

if __name__ == "__main__":
    sys.exit(main())
