"""E2E Test Suite: Planar Tree Category Omega and Dendroidal Set Inner Horn Filler Pilot.

AuthorityEffect: None.
Testing Philosophy:
- Opaque-box requirement-driven verification across 4 progressive tiers.
- Soviet Lev Landau Falsification Protocol: Invariant, Break Condition, Observable Witness, Mutation Resistance.
- Zero floating-point arithmetic (exact rational and discrete algebraic invariants).
- Strict local execution discipline (Windows Python 3.12 pinning).
- Claim Hygiene: Bounded defensible claims, zero hype verbs.

Covers:
- TIER 1: Lean 4 Dendroidal Set Formalization & Axiom Honesty
- TIER 2: YAML Contract Parity & Schema Conformance (dendroidal_set.contract.yaml)
- TIER 3: Sovereign Rust Implementation & Mathematical Invariants (omega_higher_category_theory::dendroidal_set)
- TIER 4: Woland Reality Gatekeeper & Quad Bundle Integrity (hct_dendroidal_set)
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import pytest
import yaml

from omega_engine.moscow.woland.infrastructure.native import DefaultNativeOperationPort

REPO_ROOT = Path(__file__).resolve().parents[3]
CONTRACTS_DIR = (
    REPO_ROOT
    / "omega_engine_governance"
    / "contracts"
    / "contracts_omega_engine_crates"
    / "mathematics"
    / "higher_category_theory"
)
CRATE_DIR = REPO_ROOT / "omega_engine" / "crates_rs" / "omega_higher_category_theory"
LEAN_DIR = REPO_ROOT / "lean4" / "research_programs" / "higher_category_theory"

NOMOS_URN_PATTERN = re.compile(
    r"^urn:omega:math:[a-z0-9_-]+:v\d+\.\d+\.\d+$"
)

FORBIDDEN_WORDS = [
    "proves",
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
]


class UniqueKeyLoader(yaml.SafeLoader):
    """YAML loader enforcing strict unique mapping keys."""

    def construct_mapping(self, node: yaml.MappingNode, deep: bool = False) -> dict[Any, Any]:
        mapping: dict[Any, Any] = {}
        for key_node, value_node in node.value:
            key = self.construct_object(key_node, deep=deep)
            if key in mapping:
                raise ValueError(f"Duplicate YAML mapping key: '{key}'")
            mapping[key] = self.construct_object(value_node, deep=deep)
        return mapping


def load_strict_contract(file_path: Path) -> dict[str, Any]:
    """Load contract verifying UTF-8 without BOM and unique keys."""
    raw_bytes = file_path.read_bytes()
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise AssertionError(f"UTF-8 BOM detected in {file_path.name}")
    text = raw_bytes.decode("utf-8")
    data = yaml.load(text, Loader=UniqueKeyLoader)
    return data


# ============================================================================
# TIER 1: Lean 4 Dendroidal Set Foundation & Axiom Honesty
# ============================================================================

class TestTier1Lean4DendroidalSetFoundation:
    """Verifies that DendroidalSet.lean exists, declares zero sorry, and uses standard axioms."""

    def test_lean4_module_exists_and_utf8(self):
        lean_path = LEAN_DIR / "DendroidalSet.lean"
        assert lean_path.is_file(), "Lean 4 module missing: DendroidalSet.lean"
        raw = lean_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM in DendroidalSet.lean"

    def test_lean4_zero_sorry_zero_admit(self):
        lean_path = LEAN_DIR / "DendroidalSet.lean"
        content = lean_path.read_text(encoding="utf-8")
        stripped = re.sub(r"/-(?:.|\n)*?-/", "", content)
        stripped = re.sub(r"--.*$", "", stripped, flags=re.MULTILINE)
        assert not re.search(r"\bsorry\b", stripped), "Lean 4 'sorry' found in DendroidalSet.lean"
        assert not re.search(r"\badmit\b", stripped), "Lean 4 'admit' found in DendroidalSet.lean"

    def test_lean4_master_and_census_include_dendroidal_set(self):
        master_path = LEAN_DIR / "Master.lean"
        census_path = LEAN_DIR / "Census.lean"
        assert master_path.is_file()
        assert census_path.is_file()

        master_content = master_path.read_text(encoding="utf-8")
        census_content = census_path.read_text(encoding="utf-8")

        assert "import DendroidalSet" in master_content, "Master.lean missing DendroidalSet"
        assert "#print axioms dendroidal_linear_inner_horn_fills" in census_content, (
            "Census.lean missing #print axioms dendroidal_linear_inner_horn_fills"
        )
        assert "#print axioms dendroidal_simplicial_nerve_agreement" in census_content, (
            "Census.lean missing #print axioms dendroidal_simplicial_nerve_agreement"
        )


# ============================================================================
# TIER 2: YAML Contract Parity & Schema Conformance
# ============================================================================

class TestTier2DendroidalSetYamlContractParity:
    """Verifies dendroidal_set.contract.yaml conforms to omega.contract.v1 schema and Nomos standards."""

    @pytest.fixture(scope="class")
    def contract_data(self) -> dict[str, Any]:
        path = CONTRACTS_DIR / "dendroidal_set.contract.yaml"
        assert path.is_file(), "dendroidal_set.contract.yaml missing"
        return load_strict_contract(path)

    def test_contract_schema_and_urn(self, contract_data: dict[str, Any]):
        assert contract_data.get("schema_version") == "omega.contract.v1"
        assert contract_data.get("status") == "exact_rational_classifier_implemented"
        assert contract_data.get("descriptor", {}).get("authority_effect") == "none"
        assert contract_data.get("descriptor", {}).get("evidence_ceiling") == "LocalReplay"

        contract_id = contract_data.get("contract_id", "")
        assert NOMOS_URN_PATTERN.match(contract_id), f"Invalid Nomos URN: {contract_id}"

    def test_contract_rust_binding_declared(self, contract_data: dict[str, Any]):
        rb = contract_data.get("rust_binding")
        assert rb is not None, "Contract missing rust_binding"
        assert rb.get("crate") == "omega_higher_category_theory"
        assert rb.get("module") == "dendroidal_set"
        symbols = rb.get("symbols", [])
        assert "PlanarTree" in symbols
        assert "DendroidalSet" in symbols
        assert "TreeInnerHorn" in symbols
        assert "fill_dendroidal_inner_horn" in symbols
        assert len(rb.get("required_tests", [])) >= 6

    def test_contract_lean4_binding_declared(self, contract_data: dict[str, Any]):
        lb = contract_data.get("lean4_binding")
        assert lb is not None, "Contract missing lean4_binding"
        assert "DendroidalSet" in lb.get("module", "")
        symbols = lb.get("symbols", [])
        assert "dendroidal_linear_inner_horn_fills" in symbols
        assert "dendroidal_simplicial_nerve_agreement" in symbols


# ============================================================================
# TIER 3: Sovereign Rust Implementation & Mathematical Invariants
# ============================================================================

class TestTier3DendroidalSetRustInvariants:
    """Verifies that Rust crate source code complies with zero-float and Soviet bounds."""

    def test_rust_module_exists_and_utf8(self):
        path = CRATE_DIR / "src" / "dendroidal_set.rs"
        assert path.is_file(), "Rust module missing: dendroidal_set.rs"
        raw = path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM in dendroidal_set.rs"

    def test_rust_zero_floating_point(self):
        path = CRATE_DIR / "src" / "dendroidal_set.rs"
        content = path.read_text(encoding="utf-8")
        assert "f32" not in content, "f32 detected in dendroidal_set.rs"
        assert "f64" not in content, "f64 detected in dendroidal_set.rs"

    def test_rust_soviet_allocation_discipline(self):
        path = CRATE_DIR / "src" / "dendroidal_set.rs"
        content = path.read_text(encoding="utf-8")
        assert "reserve_exact" in content, "Soviet reserve_exact not used in dendroidal_set.rs"
        assert "OperationLimits" in content, "OperationLimits not referenced in dendroidal_set.rs"

    def test_rust_lib_exports_dendroidal_set(self):
        lib_path = CRATE_DIR / "src" / "lib.rs"
        content = lib_path.read_text(encoding="utf-8")
        assert "pub mod dendroidal_set;" in content, "lib.rs missing pub mod dendroidal_set;"

    def test_rust_error_dendroidal_variants(self):
        error_path = CRATE_DIR / "src" / "error.rs"
        content = error_path.read_text(encoding="utf-8")
        for err in [
            "DendroidalBoundaryMismatch",
            "DendroidalMissingFaceMismatch",
            "TreeCycleViolation",
        ]:
            assert err in content, f"error.rs missing variant {err}"

    def test_rust_test_files_exist(self):
        pos_test = CRATE_DIR / "tests" / "dendroidal_set_tests.rs"
        mut_test = CRATE_DIR / "tests" / "dendroidal_set_mutation_kill_tests.rs"
        assert pos_test.is_file(), "dendroidal_set_tests.rs missing"
        assert mut_test.is_file(), "dendroidal_set_mutation_kill_tests.rs missing"


# ============================================================================
# TIER 4: Woland Reality Gatekeeper & Quad Bundle Integrity
# ============================================================================

class TestTier4WolandDendroidalSetQuadBundle:
    """Verifies that Woland emits a cryptographically sound quad output bundle for dendroidal set."""

    @pytest.fixture(scope="class")
    def run_dir(self, tmp_path_factory: pytest.TempPathFactory) -> Path:
        from omega_engine.moscow.woland.use_cases.hct_dendroidal_set_run import (
            execute_hct_dendroidal_set_gatekeeper_run,
        )
        tmp_dir = tmp_path_factory.mktemp("woland_hct_dendroidal_set")
        return execute_hct_dendroidal_set_gatekeeper_run(tmp_dir, native_support=DefaultNativeOperationPort())

    def test_woland_run_folder_exists(self, run_dir: Path):
        assert run_dir.is_dir(), f"Woland run folder missing: {run_dir}"

    def test_quad_bundle_files_exist(self, run_dir: Path):
        for fname in ["receipt.json", "novella.md", "dda_actions.jsonl", "summary.json"]:
            path = run_dir / fname
            assert path.is_file(), f"Quad bundle file missing: {fname}"

    def test_auxiliary_records_exist(self, run_dir: Path):
        for fname in ["cemetery.jsonl", "obstructions.jsonl", "packets.jsonl", "report.md"]:
            path = run_dir / fname
            assert path.is_file(), f"Auxiliary record missing: {fname}"

    def test_cryptographic_hash_bindings(self, run_dir: Path):
        receipt_data = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
        novella_bytes = (run_dir / "novella.md").read_bytes()
        dda_bytes = (run_dir / "dda_actions.jsonl").read_bytes()
        summary_bytes = (run_dir / "summary.json").read_bytes()

        assert receipt_data["novella_sha256"] == hashlib.sha256(novella_bytes).hexdigest()
        assert receipt_data["dda_actions_sha256"] == hashlib.sha256(dda_bytes).hexdigest()
        assert receipt_data["summary_sha256"] == hashlib.sha256(summary_bytes).hexdigest()

    def test_content_addressed_receipt_id_recomputation(self, run_dir: Path):
        from omega_engine.moscow.woland.use_cases.persistence import recompute_receipt_id

        receipt_data = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
        receipt_id = receipt_data["receipt_id"]
        recomputed = recompute_receipt_id(run_dir, native_support=DefaultNativeOperationPort())
        assert recomputed == receipt_id, f"Receipt mismatch: {recomputed} != {receipt_id}"

    def test_negative_controls_kill_rate(self, run_dir: Path):
        summary = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))
        assert summary.get("negative_mutation_kill_rate") == "6/6 (100%)"
        assert summary.get("terminal_verdict") == "PASS_TO_MASTER"

    def test_cemetery_records_killed_all_mutants(self, run_dir: Path):
        lines = (run_dir / "cemetery.jsonl").read_text(encoding="utf-8").strip().splitlines()
        records = [json.loads(line) for line in lines]
        assert len(records) == 6
        mutant_ids = {r["mutant_id"] for r in records}
        assert mutant_ids == {
            "MUT-DS-01",
            "MUT-DS-02",
            "MUT-DS-03",
            "MUT-DS-04",
            "MUT-DS-05",
            "MUT-DS-06",
        }
        for r in records:
            assert r["status"] == "TERMINATED"

    def test_claim_hygiene_cleanliness(self, run_dir: Path):
        for fname in ["novella.md", "report.md", "summary.json", "receipt.json"]:
            text = (run_dir / fname).read_text(encoding="utf-8").lower()
            for word in FORBIDDEN_WORDS:
                assert word not in text, f"Forbidden hype word '{word}' found in {fname}"
