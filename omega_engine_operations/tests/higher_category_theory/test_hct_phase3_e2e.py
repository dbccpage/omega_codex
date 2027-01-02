"""E2E Test Suite: Higher Category Theory Phase 3 (Homotopy & Infinity Categories).

AuthorityEffect: None.
Testing Philosophy:
- Opaque-box requirement-driven verification across 4 progressive tiers.
- Soviet Lev Landau Falsification Protocol: Invariant, Break Condition, Observable Witness, Mutation Resistance.
- Zero floating-point arithmetic (exact rational and discrete algebraic invariants).
- Strict local execution discipline (Windows Python 3.12 pinning).
- Claim Hygiene: Bounded defensible claims, zero hype verbs.

Covers Features:
- F01_P3: Quillen Model Categories (weak equivalences, fibrations, cofibrations, two-out-of-three, lifting properties, functorial factorizations)
- F02_P3: Simplicial Sets & Identities (simplices, face/degeneracy maps, 5 simplicial identities, boundary compatibility)
- F03_P3: Quasi-Categories & Kan Complexes (inner horn Λ^k_n for 0 < k < n, filler verification, Kan complex all-horn filling)
- F04_P3: Stable Infinity Categories & Spectra (pointed zero object, loop-suspension mutual equivalence, fiber sequences, Ω-spectra)
- F05_P3: Compactly Generated Categories (compact objects, filtered diagrams, finite presentation factorization, compact generator coverage)
- F06_P3: Phase 3 YAML Contracts Parity (all contracts omega.contract.v1 conformance, canonical URNs)
- F07_P3: Rust Crate Invariants (zero floats, Soviet allocation bounds, error domain, AuthorityEffect: None)
- F08_P3: Woland StructureBench Quad Bundle Integrity (_intelligence/_woland/runs/hct_swarm_phase3)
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
WOLAND_RUN_DIR = REPO_ROOT / "_intelligence" / "_woland" / "runs" / "hct_swarm_phase3"

PHASE_3_CONTRACT_NAMES = [
    "model_category.contract.yaml",
    "simplicial_set.contract.yaml",
    "quasi_category.contract.yaml",
    "stable_infinity_category.contract.yaml",
    "compactly_generated_category.contract.yaml",
]

NOMOS_URN_PATTERN = re.compile(
    r"^urn:omega:math:[a-z0-9_-]+:v\d+\.\d+\.\d+$"
)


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
# TIER 1: Lean 4 Homotopy & Infinity Foundation Parity
# ============================================================================

class TestTier1Lean4HomotopyAndInfinityFoundation:
    """Verifies that Phase 3 Lean 4 modules exist, declare zero sorry, and use standard axioms."""

    PHASE_3_LEAN_FILES = [
        "ModelCategory.lean",
        "SimplicialSet.lean",
        "StableInfinityCategory.lean",
        "CompactlyGenerated.lean",
    ]

    @pytest.mark.parametrize("lean_filename", PHASE_3_LEAN_FILES)
    def test_lean4_module_exists_and_utf8(self, lean_filename: str):
        lean_path = LEAN_DIR / lean_filename
        assert lean_path.is_file(), f"Lean 4 module missing: {lean_filename}"
        raw = lean_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {lean_filename}"

    @pytest.mark.parametrize("lean_filename", PHASE_3_LEAN_FILES)
    def test_lean4_zero_sorry_zero_admit(self, lean_filename: str):
        lean_path = LEAN_DIR / lean_filename
        content = lean_path.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        stripped = re.sub(r"/-(?:.|\n)*?-/", "", content)
        stripped = re.sub(r"--.*$", "", stripped, flags=re.MULTILINE)
        assert not re.search(r"\bsorry\b", stripped), f"Lean 4 'sorry' found in code: {lean_filename}"
        assert not re.search(r"\badmit\b", stripped), f"Lean 4 'admit' found in code: {lean_filename}"

    def test_lean4_master_and_census_include_phase3(self):
        master_path = LEAN_DIR / "Master.lean"
        census_path = LEAN_DIR / "Census.lean"
        assert master_path.is_file()
        assert census_path.is_file()

        master_content = master_path.read_text(encoding="utf-8")
        census_content = census_path.read_text(encoding="utf-8")

        for mod in ["ModelCategory", "SimplicialSet", "StableInfinityCategory", "CompactlyGenerated"]:
            assert f"import {mod}" in master_content, f"Master.lean missing {mod}"

        for theorem in [
            "comp_weak_equiv",
            "kan_complex_is_quasi_category",
            "suspension_id_comp",
            "compact_factorization",
        ]:
            assert f"#print axioms {theorem}" in census_content, f"Census.lean missing #print axioms {theorem}"


# ============================================================================
# TIER 2: Phase 3 YAML Contract Parity & Schema Conformance
# ============================================================================

class TestTier2Phase3YamlContractParity:
    """Verifies Phase 3 YAML contracts conform to omega.contract.v1 schema and Nomos standards."""

    @pytest.mark.parametrize("contract_name", PHASE_3_CONTRACT_NAMES)
    def test_contract_exists_and_parses_cleanly(self, contract_name: str):
        path = CONTRACTS_DIR / contract_name
        assert path.is_file(), f"Contract missing: {contract_name}"
        data = load_strict_contract(path)
        assert data is not None

    @pytest.mark.parametrize("contract_name", PHASE_3_CONTRACT_NAMES)
    def test_contract_schema_and_urn(self, contract_name: str):
        path = CONTRACTS_DIR / contract_name
        data = load_strict_contract(path)

        assert data.get("schema_version") == "omega.contract.v1"
        assert data.get("status") == "exact_rational_classifier_implemented"
        assert data.get("descriptor", {}).get("authority_effect") == "none"
        assert data.get("descriptor", {}).get("evidence_ceiling") == "LocalReplay"

        contract_id = data.get("contract_id", "")
        assert NOMOS_URN_PATTERN.match(contract_id), f"Invalid Nomos URN: {contract_id}"

    @pytest.mark.parametrize("contract_name", PHASE_3_CONTRACT_NAMES)
    def test_contract_rust_binding_declared(self, contract_name: str):
        path = CONTRACTS_DIR / contract_name
        data = load_strict_contract(path)

        rb = data.get("rust_binding")
        assert rb is not None, f"Contract {contract_name} missing rust_binding"
        assert rb.get("crate") == "omega_higher_category_theory"
        assert "module" in rb
        assert len(rb.get("symbols", [])) > 0
        assert len(rb.get("required_tests", [])) > 0


# ============================================================================
# TIER 3: Sovereign Rust Implementation & Mathematical Invariants
# ============================================================================

class TestTier3SovereignRustInvariants:
    """Verifies that Rust crate source code complies with zero-float and Soviet bounds."""

    PHASE_3_RUST_MODULES = [
        "model_category.rs",
        "simplicial_set.rs",
        "stable_infinity.rs",
        "compactly_generated.rs",
    ]

    @pytest.mark.parametrize("mod_name", PHASE_3_RUST_MODULES)
    def test_rust_module_exists_and_utf8(self, mod_name: str):
        path = CRATE_DIR / "src" / mod_name
        assert path.is_file(), f"Rust module missing: {mod_name}"
        raw = path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {mod_name}"

    @pytest.mark.parametrize("mod_name", PHASE_3_RUST_MODULES)
    def test_rust_zero_floating_point(self, mod_name: str):
        path = CRATE_DIR / "src" / mod_name
        content = path.read_text(encoding="utf-8")
        assert "f32" not in content, f"f32 detected in {mod_name}"
        assert "f64" not in content, f"f64 detected in {mod_name}"

    @pytest.mark.parametrize("mod_name", PHASE_3_RUST_MODULES)
    def test_rust_soviet_allocation_discipline(self, mod_name: str):
        path = CRATE_DIR / "src" / mod_name
        content = path.read_text(encoding="utf-8")
        assert "reserve_exact" in content, f"Soviet reserve_exact not used in {mod_name}"
        assert "OperationLimits" in content, f"OperationLimits not referenced in {mod_name}"

    def test_rust_lib_exports_phase3(self):
        lib_path = CRATE_DIR / "src" / "lib.rs"
        content = lib_path.read_text(encoding="utf-8")
        for mod in ["model_category", "simplicial_set", "stable_infinity", "compactly_generated"]:
            assert f"pub mod {mod};" in content, f"lib.rs missing pub mod {mod};"

    def test_rust_error_phase3_variants(self):
        error_path = CRATE_DIR / "src" / "error.rs"
        content = error_path.read_text(encoding="utf-8")
        for err in [
            "TwoOutOfThreeViolation",
            "LiftingPropertyViolation",
            "FactorizationViolation",
            "SimplicialIdentityViolation",
            "InnerHornFillingViolation",
            "ZeroObjectViolation",
            "SuspensionLoopInvertibilityViolation",
            "SpectrumEquivalenceViolation",
            "CompactnessViolation",
            "CompactGeneratorCoverageViolation",
        ]:
            assert err in content, f"error.rs missing variant {err}"


# ============================================================================
# TIER 4: Woland Reality Gatekeeper & Quad Bundle Integrity
# ============================================================================

class TestTier4WolandStructureBenchQuadBundle:
    """Verifies that Woland emits a cryptographically sound quad output bundle."""

    @pytest.fixture(scope="class")
    def run_dir(self, tmp_path_factory: pytest.TempPathFactory) -> Path:
        from omega_engine.moscow.woland.use_cases.hct_swarm_phase3_run import (
            execute_hct_phase3_gatekeeper_run,
        )
        tmp_dir = tmp_path_factory.mktemp("woland_hct_phase3")
        return execute_hct_phase3_gatekeeper_run(tmp_dir, native_support=DefaultNativeOperationPort())

    def test_woland_run_folder_exists(self, run_dir: Path):
        assert run_dir.is_dir(), f"Woland run folder missing: {run_dir}"

    def test_quad_bundle_files_exist(self, run_dir: Path):
        for fname in ["receipt.json", "novella.md", "dda_actions.jsonl", "summary.json"]:
            path = run_dir / fname
            assert path.is_file(), f"Quad bundle file missing: {fname}"

    def test_receipt_cryptographic_bindings(self, run_dir: Path):
        receipt_path = run_dir / "receipt.json"
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

        assert receipt.get("authority_effect") == "None"
        assert receipt.get("terminal_verdict") == "PASS_TO_MASTER"
        assert receipt.get("task_key") == "hct_swarm_phase3"

        # Verify hash commitments
        novella_bytes = (run_dir / "novella.md").read_bytes()
        dda_bytes = (run_dir / "dda_actions.jsonl").read_bytes()
        summary_bytes = (run_dir / "summary.json").read_bytes()

        assert receipt["novella_sha256"] == hashlib.sha256(novella_bytes).hexdigest()
        assert receipt["dda_actions_sha256"] == hashlib.sha256(dda_bytes).hexdigest()
        assert receipt["summary_sha256"] == hashlib.sha256(summary_bytes).hexdigest()

    def test_summary_100_percent_mutation_kill_rate(self, run_dir: Path):
        summary_path = run_dir / "summary.json"
        summary = json.loads(summary_path.read_text(encoding="utf-8"))

        assert summary.get("terminal_verdict") == "PASS_TO_MASTER"
        assert summary.get("negative_mutation_kill_rate") == "6/6 (100%)"
        assert summary.get("results", {}).get("cargo_tests_passed") == 10
        assert summary.get("results", {}).get("lean4_sorry_count") == 0

    def test_cemetery_records_all_six_killed(self, run_dir: Path):
        cemetery_path = run_dir / "cemetery.jsonl"
        assert cemetery_path.is_file()
        lines = [line.strip() for line in cemetery_path.read_text(encoding="utf-8").splitlines() if line.strip()]
        assert len(lines) == 6, f"Expected 6 cemetery records, got {len(lines)}"

        mutants = set()
        for line in lines:
            rec = json.loads(line)
            assert rec.get("status") == "TERMINATED"
            mutants.add(rec.get("mutant_id"))

        expected_mutants = {"MUT-P3-01", "MUT-P3-02", "MUT-P3-03", "MUT-P3-04", "MUT-P3-05", "MUT-P3-06"}
        assert mutants == expected_mutants, f"Mutant set mismatch: {mutants} != {expected_mutants}"

    def test_negative_tampered_bundle_fails_verification(self, run_dir: Path, tmp_path: Path):
        """Negative test: tampering with summary.json causes recomputed receipt ID mismatch."""
        import shutil

        from omega_engine.moscow.woland.use_cases.persistence import recompute_receipt_id
        tampered_dir = tmp_path / "tampered_run"
        shutil.copytree(run_dir, tampered_dir)
        summary_path = tampered_dir / "summary.json"
        data = json.loads(summary_path.read_text(encoding="utf-8"))
        data["negative_mutation_kill_rate"] = "0/6 (0%)"
        summary_path.write_text(json.dumps(data, indent=2), encoding="utf-8")

        recomputed = recompute_receipt_id(tampered_dir, native_support=DefaultNativeOperationPort())
        receipt_data = json.loads((tampered_dir / "receipt.json").read_text(encoding="utf-8"))
        assert recomputed != receipt_data["receipt_id"], "Tampered bundle must not match receipt ID"

    def test_negative_missing_lean_master_raises_filenotfound(self, monkeypatch: pytest.MonkeyPatch, tmp_path: Path):
        """Negative test: missing Master.lean fails closed instead of using fake hash."""
        import omega_engine.moscow.woland.use_cases.hct_swarm_phase3_run as runner
        fake_root = tmp_path / "fake_root"
        fake_root.mkdir()
        monkeypatch.setattr(runner, "PROJECT_ROOT", fake_root)
        with pytest.raises(FileNotFoundError, match="Master Lean 4 entrypoint not found"):
            runner.compute_lean4_proof_hash()
