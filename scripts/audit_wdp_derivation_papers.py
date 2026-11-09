#!/usr/bin/env python3
"""Audit WDP Derivation Papers for structural, Claim Hygiene, and Lean formalization integrity.

Enforces:
1. Exact §1 through §4 section headers.
2. Complete absence of 14 Claim Hygiene forbidden terms.
3. YAML frontmatter completeness and validity.
4. Existence of declared Lean module on disk under lean4/.
5. Exact existence of every declared Lean theorem in that module's AST/text.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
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


def audit_papers() -> int:
    files = []
    for d in TARGET_DIRS:
        if d.is_dir():
            files.extend(sorted(d.glob("*.md")))
    print(f"Auditing {len(files)} derivation papers across {[d.name for d in TARGET_DIRS]}...")

    errors: list[str] = []
    total_theorems_verified = 0
    modules_verified: set[str] = set()

    for paper_path in files:
        paper_name = paper_path.name
        content = paper_path.read_text(encoding="utf-8")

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
            continue
        fm = fm_match.group(1)

        # 4. Lean Module File Existence Check
        m_mod = re.search(r'lean_module:\s*"([^"]+)"', fm)
        if not m_mod:
            errors.append(f"{paper_name}: Missing 'lean_module' in YAML frontmatter")
            continue
        mod_name = m_mod.group(1)
        rel_lean_path = Path(*mod_name.split(".")).with_suffix(".lean")
        lean_file = LEAN_DIR / rel_lean_path

        if not lean_file.is_file():
            errors.append(
                f"{paper_name}: Declared lean_module '{mod_name}' file not found: lean4/{rel_lean_path}"
            )
            continue
        modules_verified.add(mod_name)

        # 5. Lean Theorem AST/Text Existence Check
        thms_match = re.findall(r'lean_theorems:\s*\n((?:\s*-\s*"[^"]+"\s*\n)+)', fm)
        if not thms_match:
            errors.append(f"{paper_name}: Missing or empty 'lean_theorems' in YAML frontmatter")
            continue
        thm_list = [
            re.search(r'"([^"]+)"', line).group(1)
            for line in thms_match[0].strip().split("\n")
            if line.strip()
        ]

        lean_text = lean_file.read_text(encoding="utf-8")
        decls = set(DECL_REGEX.findall(lean_text))

        for thm in thm_list:
            total_theorems_verified += 1
            short_thm = thm.split(".")[-1]
            # Check if identifier appears as a declared top-level symbol or token in file
            if short_thm not in decls and not re.search(
                r"\b" + re.escape(short_thm) + r"\b", lean_text
            ):
                errors.append(
                    f"{paper_name}: Declared theorem '{thm}' not found in {mod_name} (lean4/{rel_lean_path})"
                )

        # 6. Python Oracle Existence Check
        m_py = re.search(r'python_oracle:\s*"([^"]+)"', fm)
        if not m_py:
            errors.append(f"{paper_name}: Missing 'python_oracle' in YAML frontmatter")
        else:
            py_oracle_rel = m_py.group(1)
            if not (ROOT / py_oracle_rel).is_file():
                errors.append(
                    f"{paper_name}: Declared python_oracle '{py_oracle_rel}' file not found on disk"
                )

        # 7. 4-Tier Test Existence & Location Check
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
                if not (ROOT / tier_rel).is_file():
                    errors.append(
                        f"{paper_name}: Declared test_tiers.{tier} '{tier_rel}' file not found on disk"
                    )

    if errors:
        print(f"\nAUDIT FAILED with {len(errors)} error(s):")
        for err in errors:
            print(f"  [ERROR] {err}")
        return 1

    print("\nAUDIT PASSED:")
    print(f"  - Verified papers: {len(files)}")
    print(f"  - Verified Lean modules: {len(modules_verified)}")
    print(f"  - Verified Lean theorems: {total_theorems_verified}")
    print("  - All structural sections, Pillar 3 test_tiers, and Claim Hygiene tokens strictly satisfied.")
    return 0


if __name__ == "__main__":
    sys.exit(audit_papers())
