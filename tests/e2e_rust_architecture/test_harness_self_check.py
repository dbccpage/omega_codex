"""Falsifying self-check suite (27 tests) verifying harness scanners, fixtures, and CLI invariants."""

from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

if __package__:
    from . import fixtures, harness, run_e2e
else:
    import fixtures
    import harness
    import run_e2e

_SUITE_DIR = Path(__file__).resolve().parent


class TestHarnessSelfCheck(unittest.TestCase):
    """Self-verification tests pairing positive controls with injected fault controls."""

    def test_self_01_clean_target_repo_builds_and_passes_offline_cargo(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self01_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=True)
            rust_root = repo_root / "code/rust"

            meta = harness.run_cargo_metadata(rust_root, locked=True)
            pkg_names = {pkg["name"] for pkg in meta["packages"]}
            self.assertIn("governance", pkg_names)
            self.assertIn("mub_n6_cover", pkg_names)
            self.assertIn("omega_mub_bridge", pkg_names)

            chk = harness.run_cargo_cmd(rust_root, ["check", "--workspace"], locked=True)
            self.assertEqual(chk.returncode, 0, msg=chk.stderr)

            tst = harness.run_cargo_cmd(
                rust_root,
                ["test", "-p", "mub_n6_cover", "-p", "engine_contracts", "-p", "governance"],
                locked=True,
            )
            self.assertEqual(tst.returncode, 0, msg=tst.stdout + tst.stderr)

            clippy = harness.run_cargo_cmd(
                rust_root,
                ["clippy", "--workspace", "--all-targets", "--", "-D", "warnings"],
                locked=True,
            )
            self.assertEqual(clippy.returncode, 0, msg=clippy.stdout + clippy.stderr)

            gate = harness.run_cargo_cmd(
                rust_root,
                [
                    "run",
                    "-p",
                    "governance",
                    "--bin",
                    "arch-gate",
                    "--",
                    "--root",
                    str(repo_root),
                    "--mode",
                    "strict",
                    "--format",
                    "json",
                ],
                locked=True,
            )
            self.assertEqual(gate.returncode, 0, msg=gate.stdout + gate.stderr)
            gate_doc = json.loads(gate.stdout)
            self.assertEqual(gate_doc["violation_count"], 0)

            val_arch = harness.run_cargo_cmd(
                rust_root,
                ["run", "-p", "engine_contracts", "--bin", "validate_architecture"],
                locked=True,
            )
            self.assertEqual(val_arch.returncode, 0, msg=val_arch.stderr)

            gov_chk = harness.run_cargo_cmd(
                rust_root,
                ["run", "-p", "governance", "--bin", "governance-check", "--", "--root", str(repo_root), "check"],
                locked=True,
            )
            self.assertEqual(gov_chk.returncode, 0, msg=gov_chk.stdout + gov_chk.stderr)

            # Mutate clean repo and confirm arch-gate fails closed (exit 1)
            fixtures.inject_f07_mub_leakage(repo_root)
            gate_bad = harness.run_cargo_cmd(
                rust_root,
                [
                    "run",
                    "-p",
                    "governance",
                    "--bin",
                    "arch-gate",
                    "--",
                    "--root",
                    str(repo_root),
                    "--mode",
                    "strict",
                    "--format",
                    "json",
                ],
                locked=True,
            )
            self.assertEqual(gate_bad.returncode, 1, msg=gate_bad.stdout + gate_bad.stderr)
            bad_doc = json.loads(gate_bad.stdout)
            self.assertGreaterEqual(bad_doc["violation_count"], 1)

    def test_self_02_target_repo_context_fixture_mode_is_hermetic_and_cleans_up(self) -> None:
        real_root = harness.discover_repo_root(_SUITE_DIR)
        yielded_path: Path | None = None
        with harness.target_repo_context("fixture", generate_lockfile=False) as ctx_root:
            yielded_path = ctx_root
            self.assertNotEqual(ctx_root.resolve(), real_root.resolve())
            self.assertTrue((ctx_root / "code/rust/Cargo.toml").is_file())
            self.assertEqual(harness.validate_tier_dag(ctx_root / "code/rust"), [])

        self.assertIsNotNone(yielded_path)
        if yielded_path is not None:
            self.assertFalse(yielded_path.exists())
        with self.assertRaises(ValueError):
            harness.get_execution_mode("invalid_mode")

    def test_self_03_tier_classifier_and_dag_detect_tier_inversion_and_intra_math_inversion(self) -> None:
        expected_tiers = {
            "core/kernel": ("0", 0, False),
            "math/number_theory": ("1a", 1, False),
            "math/lie_theory": ("1b", 2, False),
            "math/mub/n6_cover": ("1b", 2, False),
            "math/mub/math": ("1b", 2, False),
            "math/mub/systems": ("1b", 2, False),
            "compute/solvers": ("2", 3, False),
            "sciences/physics/quantum_physics": ("3", 4, False),
            "domains/wdp": ("4", 5, False),
            "platform/runtime": ("5", 6, False),
            "math/mub/runtime_bridge": ("5", 6, True),
            "governance": ("6", 7, False),
            "tools/energy_slope_harness": ("6", 7, False),
            "checks/checks_g07": ("7", 8, False),
            "tests": ("7", 8, False),
            "legacy_flat_crate": ("unknown", -1, False),
        }
        for rel_dir, (tier, rank, bridge) in expected_tiers.items():
            cls = harness.classify_tier(rel_dir)
            self.assertEqual((cls.tier, cls.tier_rank, cls.is_bridge), (tier, rank, bridge), msg=rel_dir)

        with tempfile.TemporaryDirectory(prefix="omega_self03_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            self.assertEqual(harness.validate_tier_dag(rust_root), [])

            fixtures.inject_f04_core_upward_dep(repo_root)
            v_core = harness.validate_tier_dag(rust_root)
            self.assertTrue(any(v.rule_id == "core_upward_inversion" for v in v_core))

        for dev_dep in (False, True):
            with tempfile.TemporaryDirectory(prefix="omega_self03_math_") as tmp:
                repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
                fixtures.inject_f06_intra_math_inversion(repo_root, dev_dep=dev_dep)
                v_math = harness.validate_tier_dag(repo_root / "code/rust", include_dev_deps=True)
                self.assertTrue(any(v.rule_id == "intra_math_inversion" for v in v_math))

        with tempfile.TemporaryDirectory(prefix="omega_self03_sci_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            fixtures.inject_f09_science_sideways_inversion(repo_root)
            v_sci = harness.validate_tier_dag(repo_root / "code/rust")
            self.assertTrue(any(v.rule_id == "science_cross_domain_inversion" for v in v_sci))

    def test_self_04_build_dep_policy_and_cycle_detection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self04_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            # Governance build-dependency allowed under default policy, flagged under strict_no_upward
            kernel_mf = rust_root / "core/kernel/Cargo.toml"
            raw = kernel_mf.read_text(encoding="utf-8")
            raw = raw.replace("[lints]", '[build-dependencies]\ngovernance = { path = "../../governance" }\n\n[lints]')
            kernel_mf.write_text(raw, encoding="utf-8")

            self.assertEqual(
                harness.validate_tier_dag(rust_root, build_dep_policy="allow_governance_only"),
                [],
            )
            strict_v = harness.validate_tier_dag(rust_root, build_dep_policy="strict_no_upward")
            self.assertTrue(any(v.rule_id == "core_upward_inversion" for v in strict_v))

            # Non-governance upward build-dep fails under allow_governance_only
            fixtures.inject_f03_build_dep_upward(repo_root)
            non_gov_v = harness.validate_tier_dag(rust_root, build_dep_policy="allow_governance_only")
            self.assertTrue(any(v.target_crate == "engine_wdp" for v in non_gov_v))

        with tempfile.TemporaryDirectory(prefix="omega_self04_cyc_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            fixtures.inject_f03_dependency_cycle(repo_root)
            cyc_v = harness.validate_tier_dag(repo_root / "code/rust")
            self.assertTrue(any(v.rule_id == "dependency_cycle" for v in cyc_v))

    def test_self_05_loose_root_rs_and_path_include_and_out_of_tree_targets(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self05_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            self.assertEqual(harness.find_loose_root_rs(rust_root), [])
            self.assertEqual(harness.find_path_and_include_escapes(rust_root), [])
            self.assertEqual(harness.find_out_of_tree_targets(rust_root), [])

            fixtures.inject_f03_loose_root_rs(repo_root, "stray_root.rs")
            self.assertEqual(harness.find_loose_root_rs(rust_root), ["stray_root.rs"])

            fixtures.inject_f03_path_escape(repo_root)
            fixtures.inject_f03_include_escape(repo_root)
            escapes = harness.find_path_and_include_escapes(rust_root)
            cats = {hit.category for hit in escapes}
            self.assertIn("path_escape", cats)
            self.assertIn("include_escape", cats)

            fixtures.inject_f03_out_of_tree_target(repo_root)
            oot = harness.find_out_of_tree_targets(rust_root)
            self.assertTrue(any(hit.category == "out_of_crate_target" for hit in oot))

    def test_self_06_workspace_lints_inheritance_and_orphan_manifests_lockfiles(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self06_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            self.assertEqual(harness.check_crate_lints_inheritance(rust_root), [])
            self.assertEqual(harness.find_orphan_manifests_and_lockfiles(rust_root), [])

            fixtures.inject_f03_missing_workspace_lints(repo_root, "math/combinatorics")
            self.assertEqual(
                harness.check_crate_lints_inheritance(rust_root),
                ["math/combinatorics/Cargo.toml"],
            )

            fixtures.inject_f11_orphan_manifest_or_lockfile(repo_root, kind="lockfile")
            fixtures.inject_f11_orphan_manifest_or_lockfile(repo_root, kind="named_manifest")
            orphans = harness.find_orphan_manifests_and_lockfiles(rust_root)
            cats = {hit.category for hit in orphans}
            self.assertIn("redundant_lockfile", cats)
            self.assertIn("orphan_manifest", cats)

    def test_self_07_rust_lexer_and_primitive_duplicate_scanner_respects_comments_strings_and_cfg_test(self) -> None:
        sample = (
            "// struct Rational { x: i64 }\n"
            "/* outer /* struct ExactRat; */ pub fn rref() {} */\n"
            'pub const TRAP: &str = "struct Rational; pub fn gcd_u64() {}";\n'
            'pub const C_RAW: &str = br#""Source.lean" struct Rational"#;\n'
            "pub const CH: char = '\\'';\n"
            "pub const LAB: &'static str = \"c\";\n"
            "'outer: loop { break 'outer; }\n"
            "pub trait Rational {}\n"
            "pub use super::Rational;\n"
            "pub fn snf_banned_word() -> bool { false }\n"
            "pub fn compute_smith_gauge_classes() {}\n"
            "pub struct Cyclotomic120Status { pub ok: bool }\n"
            "pub struct CycleMetric { pub count: usize }\n"
            "pub mod gcd_helpers {}\n"
            "#[cfg(test)]\nmod tests;\n"
            "#[cfg(not(test))]\npub struct Rational { pub n: i64 }\n"
            "#[cfg(test)]\nmod cfg_only {\n    pub struct ExactRat { pub n: i64 }\n}\n"
        )
        masked_prod = harness.mask_rust_source(sample, strip_cfg_test=True, strip_attributes=True)
        self.assertEqual(sample.count("\n"), masked_prod.count("\n"))
        self.assertIn("pub trait Rational", masked_prod)
        self.assertIn("pub struct Rational", masked_prod)
        self.assertNotIn("struct ExactRat", masked_prod)
        self.assertIn("'outer: loop", masked_prod)
        self.assertIn("&'static str", masked_prod)

        with tempfile.TemporaryDirectory(prefix="omega_self07_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            self.assertEqual(harness.scan_canonical_primitive_duplicates(rust_root), [])

            # Benign controls produce zero hits under default include_cfg_test=False
            fixtures.inject_f09_private_primitive(repo_root, "Rational", in_comment=True)
            fixtures.inject_f09_private_primitive(repo_root, "ExactRat", in_string=True)
            fixtures.inject_f09_private_primitive(repo_root, "Interval", in_cfg_test=True)
            self.assertEqual(harness.scan_canonical_primitive_duplicates(rust_root), [])

            # True when include_cfg_test=True catches cfg(test) duplicate
            cfg_hits = harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=True)
            self.assertTrue(any(h.category == "duplicate_interval" for h in cfg_hits))

            # False-positive traps in physics must NOT trigger
            trap_rs = rust_root / "sciences/physics/quantum_physics/traps.rs"
            trap_rs.write_text(
                "pub trait Rational {}\n"
                "pub use engine_number_theory::Rational;\n"
                "pub fn snf_banned_word() -> bool { false }\n"
                "pub fn compute_smith_gauge_classes() {}\n"
                "pub struct Cyclotomic120Status { pub ok: bool }\n"
                "pub struct CycleMetric { pub x: usize }\n"
                "pub mod gcd_helpers {}\n",
                encoding="utf-8",
            )
            self.assertEqual(harness.scan_canonical_primitive_duplicates(rust_root), [])

            # Real duplicates across primitive families + pyjson MUST trigger
            for prim in ("Rational", "Cyc12", "GaussianRat", "gcd_u64", "RationalMatrix", "rref", "SmithNormalForm"):
                fixtures.inject_f09_private_primitive(repo_root, prim)
            fixtures.inject_f11_duplicate_pyjson(repo_root)
            hits = harness.scan_canonical_primitive_duplicates(rust_root)
            cats = {h.category for h in hits}
            for expected in (
                "duplicate_rational",
                "duplicate_cyclotomic",
                "duplicate_gaussian_rat",
                "duplicate_gcd",
                "duplicate_exact_matrix",
                "duplicate_rref",
                "duplicate_smith_normal_form",
                "duplicate_pyjson",
            ):
                self.assertIn(expected, cats)

    def test_self_08_mub_containment_case_collision_and_prerequisite_allowlist(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self08_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            self.assertEqual(harness.scan_mub_containment(repo_root, strict_subcrate_layout=True), [])

            fixtures.inject_f07_mub_leakage(repo_root)
            fixtures.inject_f07_mub_case_collision(repo_root)
            hits = harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
            cats = {h.category for h in hits}
            self.assertIn("mub_outside_canonical_dir", cats)
            self.assertIn("mub_case_collision", cats)

            fixtures.inject_f07_mub_upward_dep(repo_root)
            v = harness.validate_tier_dag(repo_root / "code/rust")
            self.assertTrue(any(x.rule_id == "mub_upward_dep" for x in v))

    def test_self_09_n6_cover_guards_detect_float_and_unix_tokens(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self09_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            self.assertEqual(harness.scan_n6_cover_guards(rust_root), [])

            fixtures.inject_f07_n6_cover_float_token(repo_root, "f64")
            errs_f64 = harness.scan_n6_cover_guards(rust_root)
            self.assertTrue(any("f64" in e for e in errs_f64))

            fixtures.inject_f07_n6_cover_float_token(repo_root, "std::os::unix")
            errs_unix = harness.scan_n6_cover_guards(rust_root)
            self.assertTrue(any("std::os::unix" in e for e in errs_unix))

    def test_self_10_twin_crates_and_misplaced_domains_scanner(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self10_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            self.assertEqual(harness.scan_twin_crates_and_misplaced_domains(rust_root), [])

            # Clean partial extractions / pure-math retentions MUST emit 0 hits
            (rust_root / "core/types/q_continuum.rs").write_text(
                "pub enum TerminalStatus { Speculative, Supported }\n",
                encoding="utf-8",
            )
            (rust_root / "core/policy").mkdir(parents=True, exist_ok=True)
            (rust_root / "core/policy/trichotomy.rs").write_text(
                "pub enum ObstructionDiagnosticClass { ExactRepair, ClosedResidual }\n",
                encoding="utf-8",
            )
            (rust_root / "compute/functional/trichotomy.rs").write_text(
                "pub fn classify_exact() -> bool { true }\n",
                encoding="utf-8",
            )
            (rust_root / "math/information_theory/information").mkdir(parents=True, exist_ok=True)
            (rust_root / "math/information_theory/information/pure_entropy.rs").write_text(
                "pub fn pure_entropy() -> u64 { 0 }\n",
                encoding="utf-8",
            )
            (rust_root / "math/information_theory/succession").mkdir(parents=True, exist_ok=True)
            (rust_root / "math/information_theory/succession/pure_ladder.rs").write_text(
                "pub fn pure_ladder() -> u64 { 0 }\n",
                encoding="utf-8",
            )
            self.assertEqual(harness.scan_twin_crates_and_misplaced_domains(rust_root), [])

            # Inject twins + misplaced files/dirs including partial-extraction violations
            fixtures.inject_f04_twin_ooutwire(repo_root)
            fixtures.inject_f04_misplaced_core_physics(repo_root)
            fixtures.inject_f06_twin_algebraic_fields(repo_root)
            fixtures.inject_f06_misplaced_math_physics(repo_root)
            fixtures.inject_f08_misplaced_compute_physics(repo_root)
            fixtures.inject_f10_dual_immune_twin(repo_root)
            (rust_root / "core/policy/trichotomy.rs").write_text(
                "pub enum ObstructionDiagnosticClass { ExactRepair }\n"
                "pub fn classify_exact() -> ObstructionDiagnosticClass {\n"
                "    ObstructionDiagnosticClass::ExactRepair\n"
                "}\n",
                encoding="utf-8",
            )
            (rust_root / "math/information_theory/information/lggr_bool_key.rs").write_text(
                "pub fn bool_key() {}\n", encoding="utf-8"
            )
            (rust_root / "math/information_theory/succession/bloch_decay.rs").write_text(
                "pub fn bloch() {}\n", encoding="utf-8"
            )
            (rust_root / "math/information_theory/own_language_stage10.rs").write_text(
                "pub fn stage10() {}\n", encoding="utf-8"
            )
            (rust_root / "math/sheaf_theory/empirical_presheaf").mkdir(parents=True, exist_ok=True)
            (rust_root / "math/sheaf_theory/empirical_presheaf/mod.rs").write_text(
                "pub fn emp() {}\n", encoding="utf-8"
            )
            (rust_root / "math/sheaf_theory/epistemic_observer.rs").write_text(
                "pub fn obs() {}\n", encoding="utf-8"
            )
            (rust_root / "runtime/symbol_host_runtime/stabilizer").mkdir(parents=True, exist_ok=True)
            (rust_root / "runtime/symbol_host_runtime/stabilizer/mod.rs").write_text(
                "pub fn stab() {}\n", encoding="utf-8"
            )

            hits = harness.scan_twin_crates_and_misplaced_domains(rust_root)
            hit_pairs = {(h.category, h.file_rel) for h in hits}
            self.assertIn(("twin_crate", "core/ooutwire_primitives"), hit_pairs)
            self.assertIn(("misplaced_core_domain", "core/types/q_continuum.rs"), hit_pairs)
            self.assertIn(("misplaced_core_domain", "core/certifiers"), hit_pairs)
            self.assertIn(("misplaced_core_domain", "core/policy/trichotomy.rs"), hit_pairs)
            self.assertIn(("twin_crate", "math/algebraic_fields"), hit_pairs)
            self.assertIn(("twin_crate", "math/homology/tfqm"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/linear_algebra/regge_exact"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/information_theory/information/lggr_bool_key.rs"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/information_theory/succession/bloch_decay.rs"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/information_theory/own_language_stage10.rs"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/sheaf_theory/empirical_presheaf"), hit_pairs)
            self.assertIn(("misplaced_math_domain", "math/sheaf_theory/epistemic_observer.rs"), hit_pairs)
            self.assertIn(("twin_crate", "platform/protocol/pfp_immune"), hit_pairs)
            self.assertIn(("misplaced_platform_domain", "runtime/symbol_host_runtime/stabilizer"), hit_pairs)
            self.assertIn(("misplaced_compute_domain", "compute/functional/born_probabilities.rs"), hit_pairs)
            self.assertFalse(any(h.file_rel == "compute/functional/trichotomy.rs" for h in hits))

    def test_self_11_encoding_and_naming_scanner(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self11_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            self.assertEqual(harness.scan_encoding_and_naming(repo_root), [])

            fixtures.inject_f11_encoding_or_naming_violation(repo_root, kind="bom")
            fixtures.inject_f11_encoding_or_naming_violation(repo_root, kind="crlf")
            fixtures.inject_f11_encoding_or_naming_violation(repo_root, kind="uppercase")
            hits = harness.scan_encoding_and_naming(repo_root)
            cats = {h.category for h in hits}
            self.assertEqual(cats, {"utf8_bom", "crlf_line_ending", "uppercase_filename"})

    def test_self_12_directory_moves_tsv_overlap_and_multihop_and_missing_target(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self12_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            ok = harness.parse_and_validate_directory_moves(repo_root)
            self.assertTrue(ok.valid, msg=ok.errors)
            self.assertEqual(len(ok.rows), 2)

            for kind in ("overlap", "multihop", "self_loop", "missing_target", "bad_header"):
                fixtures.inject_f12_directory_moves_violation(repo_root, kind=kind)
                rep = harness.parse_and_validate_directory_moves(repo_root)
                self.assertFalse(rep.valid, msg=f"Expected failure for directory_moves fault {kind}")

    def test_self_13_governance_records_and_consumers_validation(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self13_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            gov_ok = harness.verify_governance_records(repo_root)
            self.assertTrue(gov_ok.valid, msg=gov_ok)
            self.assertGreater(gov_ok.records_checked, 10)

            cons_ok = harness.verify_consumer_paths(repo_root)
            self.assertTrue(all(c.valid for c in cons_ok), msg=[c for c in cons_ok if not c.valid])

            fixtures.inject_f12_governance_conflict(repo_root)
            gov_bad = harness.verify_governance_records(repo_root)
            self.assertFalse(gov_bad.valid)
            self.assertTrue(gov_bad.conflicts)

            fixtures.inject_f12_stale_consumer_path(repo_root, consumer="gates.toml")
            fixtures.inject_f12_stale_consumer_path(repo_root, consumer="reviewed_language_pairs.json")
            fixtures.inject_f12_stale_consumer_path(repo_root, consumer="zed")
            fixtures.inject_f07_stale_mub_ownership(repo_root)
            cons_bad = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(cons_bad["anomalon/omega_engine/operations/operations/cicd/gates.toml"].valid)
            self.assertFalse(cons_bad["anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"].valid)
            self.assertFalse(cons_bad["zed_witnessed_pairs"].valid)
            self.assertFalse(cons_bad["code/rust/core/contracts/mub_domain_ownership.rs"].valid)

    def test_self_14_preservation_manifest_and_corruption_detection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self14_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            pres_ok = harness.verify_preservation_baseline(repo_root, fast_only=False)
            self.assertTrue(pres_ok.valid, msg=pres_ok.mismatches)

            fixtures.inject_f12_corrupt_preservation_file(repo_root)
            pres_bad = harness.verify_preservation_baseline(repo_root, fast_only=True)
            self.assertFalse(pres_bad.valid)
            self.assertTrue(any("mub/artifacts" in m for m in pres_bad.mismatches))

    def test_self_15_run_e2e_cli_modes_and_json_report(self) -> None:
        # 1. Verify pyproject.toml pins -p no:cacheprovider and real suite F99 CLI creates zero new caches
        pyproject_doc = tomllib.loads((_SUITE_DIR / "pyproject.toml").read_text(encoding="utf-8"))
        addopts = pyproject_doc.get("tool", {}).get("pytest", {}).get("ini_options", {}).get("addopts", "")
        self.assertIn("-p no:cacheprovider", str(addopts))

        real_root = harness.discover_repo_root(_SUITE_DIR)
        watched_caches = (
            real_root / ".pytest_cache",
            real_root / ".ruff_cache",
            real_root / "scratch",
            _SUITE_DIR / "__pycache__",
            _SUITE_DIR / ".pytest_cache",
            _SUITE_DIR / ".ruff_cache",
        )
        pre_existing = {p for p in watched_caches if p.exists()}
        suite_pycache = _SUITE_DIR / "__pycache__"
        pre_pyc = frozenset(p.name for p in suite_pycache.iterdir()) if suite_pycache.is_dir() else frozenset()

        bad_real = subprocess.run(
            [sys.executable, "-B", str(_SUITE_DIR / "run_e2e.py"), "--mode", "fixture", "--feature", "F99"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(bad_real.returncode, 2)
        post_existing = {p for p in watched_caches if p.exists()}
        post_pyc = frozenset(p.name for p in suite_pycache.iterdir()) if suite_pycache.is_dir() else frozenset()
        self.assertEqual(post_existing, pre_existing)
        self.assertEqual(post_pyc, pre_pyc)

        # 2. All CLI mode & bytecode/cache checks execute hermetically inside an isolated /tmp repository
        with tempfile.TemporaryDirectory(prefix="omega_self15_") as tmp:
            tmp_path = Path(tmp)
            iso_repo = tmp_path / "iso_repo"
            iso_rust = iso_repo / "code/rust"
            iso_pkg = iso_repo / "tests/e2e_rust_architecture"
            iso_rust.mkdir(parents=True, exist_ok=True)
            iso_pkg.mkdir(parents=True, exist_ok=True)
            (iso_repo / "PROJECT.md").write_text("# Synthetic ISO Repo\n", encoding="utf-8")
            (iso_rust / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = []\n', encoding="utf-8")
            for fname in ("__init__.py", "pyproject.toml", "harness.py", "fixtures.py", "run_e2e.py"):
                (iso_pkg / fname).write_text((_SUITE_DIR / fname).read_text(encoding="utf-8"), encoding="utf-8")

            iso_cli = iso_pkg / "run_e2e.py"
            env_no_b = {
                k: v
                for k, v in os.environ.items()
                if k not in {"PYTHONDONTWRITEBYTECODE", "OMEGA_E2E_MODE", "OMEGA_E2E_TARGET_ROOT"}
            }
            env_with_b = dict(env_no_b, PYTHONDONTWRITEBYTECODE="1")

            # (a) Invalid feature rejected fail-closed with exit code 2
            bad_proc = subprocess.run(
                [sys.executable, "-B", str(iso_cli), "--mode", "fixture", "--feature", "F99"],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(bad_proc.returncode, 2)

            # (b) Missing prerequisite target root fails closed cleanly with exit code 2
            missing_env = dict(env_with_b, OMEGA_E2E_TARGET_ROOT=str(tmp_path / "absent_repo"))
            missing_proc = subprocess.run(
                [sys.executable, "-B", str(iso_cli), "--mode", "live", "--tier", "1"],
                cwd=iso_repo,
                env=missing_env,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(missing_proc.returncode, 2)
            self.assertIn("Target repo missing", missing_proc.stderr)

            # (c) Empty fixture mode returns exit 0 with exact status "EMPTY"
            empty_report = tmp_path / "empty_report.json"
            empty_proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(iso_cli),
                    "--mode",
                    "fixture",
                    "--tier",
                    "all",
                    "--json-report",
                    str(empty_report),
                ],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(empty_proc.returncode, 0, msg=empty_proc.stdout + empty_proc.stderr)
            empty_doc = json.loads(empty_report.read_text(encoding="utf-8"))
            self.assertEqual(empty_doc["mode"], "fixture")
            self.assertEqual(empty_doc["overall_status"], "EMPTY")
            self.assertEqual(empty_doc["total_tests_run"], 0)

            # (d) Live mode unconditionally fails closed (exit 2) when 0 tests exist
            live_report = tmp_path / "live_empty_report.json"
            live_empty = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(iso_cli),
                    "--mode",
                    "live",
                    "--tier",
                    "1",
                    "--json-report",
                    str(live_report),
                ],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(live_empty.returncode, 2, msg=live_empty.stdout + live_empty.stderr)
            live_doc = json.loads(live_report.read_text(encoding="utf-8"))
            self.assertEqual(live_doc["overall_status"], "NO_TESTS_DISCOVERED")

            # (e) Populated fixture mode with synthetic test importing BOTH fixtures and harness -> PASS
            (iso_pkg / "test_tier1_smoke.py").write_text(
                "import sys\n"
                "import unittest\n"
                "sys.dont_write_bytecode = True\n"
                "if __package__:\n"
                "    from . import fixtures, harness\n"
                "else:\n"
                "    import fixtures\n"
                "    import harness\n\n"
                "class TestSmoke(unittest.TestCase):\n"
                "    def test_t1_f03_smoke(self) -> None:\n"
                "        with harness.target_repo_context(generate_lockfile=False) as r:\n"
                "            fixtures.inject_f03_loose_root_rs(r)\n"
                '            self.assertEqual(harness.find_loose_root_rs(r / "code/rust"), ["loose_shim.rs"])\n',
                encoding="utf-8",
            )
            pass_report = tmp_path / "pass_report.json"
            pass_proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(iso_cli),
                    "--mode",
                    "fixture",
                    "--tier",
                    "all",
                    "--json-report",
                    str(pass_report),
                ],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(pass_proc.returncode, 0, msg=pass_proc.stdout + pass_proc.stderr)
            pass_doc = json.loads(pass_report.read_text(encoding="utf-8"))
            self.assertEqual(pass_doc["overall_status"], "PASS")
            self.assertEqual(pass_doc["total_tests_run"], 1)
            self.assertEqual(pass_doc["total_failures"], 0)
            self.assertEqual(pass_doc["total_errors"], 0)

            # (f) Failing Tier 1 test returns exit 1 and overall_status == "FAIL"
            fail_test = iso_pkg / "test_tier1_fail.py"
            fail_test.write_text(
                "import unittest\n\n"
                "class TestFail(unittest.TestCase):\n"
                "    def test_t1_f01_fail(self) -> None:\n"
                '        self.fail("expected failure")\n',
                encoding="utf-8",
            )
            fail_report = tmp_path / "fail_report.json"
            fail_proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(iso_cli),
                    "--mode",
                    "fixture",
                    "--tier",
                    "1",
                    "--json-report",
                    str(fail_report),
                ],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(fail_proc.returncode, 1, msg=fail_proc.stdout + fail_proc.stderr)
            fail_doc = json.loads(fail_report.read_text(encoding="utf-8"))
            self.assertEqual(fail_doc["overall_status"], "FAIL")
            self.assertEqual(fail_doc["total_failures"], 1)
            fail_test.unlink()

            # (g) No-`-B` script run on populated iso_pkg creates zero cache/scratch dirs anywhere in iso_repo
            no_b_script = subprocess.run(
                [sys.executable, str(iso_cli), "--mode", "fixture", "--tier", "all"],
                cwd=iso_repo,
                env=env_no_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(no_b_script.returncode, 0, msg=no_b_script.stdout + no_b_script.stderr)
            self.assertIn("status=PASS", no_b_script.stdout)
            found_caches_script = [
                Path(dp) / dn
                for dp, dirnames, _ in os.walk(iso_repo)
                for dn in dirnames
                if dn in {"__pycache__", ".pytest_cache", ".ruff_cache", "scratch"}
            ]
            self.assertEqual(found_caches_script, [])

            # (h) PYTHONDONTWRITEBYTECODE=1 + `-m` on populated iso_pkg creates zero __pycache__ (incl. __init__)
            mod_proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "tests.e2e_rust_architecture.run_e2e",
                    "--mode",
                    "fixture",
                    "--tier",
                    "all",
                ],
                cwd=iso_repo,
                env=env_with_b,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(mod_proc.returncode, 0, msg=mod_proc.stdout + mod_proc.stderr)
            self.assertIn("status=PASS", mod_proc.stdout)
            found_caches_mod = [
                Path(dp) / dn
                for dp, dirnames, _ in os.walk(iso_repo)
                for dn in dirnames
                if dn in {"__pycache__", ".pytest_cache", ".ruff_cache", "scratch"}
            ]
            self.assertEqual(found_caches_mod, [])

    def test_self_16_cfg_test_array_signatures_whitespace_and_nested_submodules(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self16_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            # 1. [T; N], where [u8; 1], const blocks, long const-fn comment, and whitespace #[cfg (test)]
            (phys_dir / "cfg_edge_cases.rs").write_text(
                "#[cfg(test)]\n"
                "fn helper_arr(a: [i64; 4]) -> [u8; 4] where [u8; 1]: Sized {\n"
                "    pub struct Rational { pub n: i64 }\n"
                "    [0; 4]\n"
                "}\n"
                "#[cfg(test)]\n"
                "const C_TEST: usize = { pub struct ExactRat { pub n: i64 } 4 };\n"
                "#[cfg(test)]\n"
                "fn helper_const_gen<const N: usize = { 2 + 2 }>() {\n"
                "    pub struct Interval { pub lo: i64 }\n"
                "}\n"
                "#[cfg (test)]\n"
                "pub struct BasicMatrix { pub rows: usize }\n"
                "#  [cfg(test)]\n"
                "pub fn bareiss_det() -> i64 { 0 }\n"
                "#\n[cfg(test)]\n"
                "pub fn rref() -> usize { 0 }\n",
                encoding="utf-8",
            )
            # 2. #[path] BEFORE #[cfg(test)], inline nested mod, transitive 1-hop/2-hop, sub/mod.rs, #[path] scope
            (phys_dir / "custom_t.rs").write_text(
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "t").mkdir(parents=True, exist_ok=True)
            (phys_dir / "t/inner_t.rs").write_text(
                "pub struct ExactRat { pub n: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "test_support.rs").write_text(
                "mod support_sub;\n",
                encoding="utf-8",
            )
            (phys_dir / "test_support").mkdir(parents=True, exist_ok=True)
            (phys_dir / "test_support/support_sub.rs").write_text(
                "pub struct GaussianRat { pub re: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "sub_dir").mkdir(parents=True, exist_ok=True)
            (phys_dir / "sub_dir/custom_p.rs").write_text(
                "pub mod inner;\n",
                encoding="utf-8",
            )
            (phys_dir / "sub_dir/inner.rs").write_text(
                "pub struct Cyc12 { pub coeffs: [i64; 4] }\n",
                encoding="utf-8",
            )
            (phys_dir / "cfg_attr_helper.rs").write_text(
                "pub struct ExactMatrix { pub rows: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "nospace_mod.rs").write_text(
                "pub struct BasicMatrix { pub rows: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "inner_attr_test.rs").write_text(
                "#![cfg(test)]\npub struct SimplicialComplex { pub dim: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "sub").mkdir(parents=True, exist_ok=True)
            (phys_dir / "sub/mod.rs").write_text(
                "#[cfg(test)]\nmod nested_support;\n",
                encoding="utf-8",
            )
            (phys_dir / "sub/nested_support.rs").write_text(
                "#[path = \"nested_support/leaf.rs\"]\nmod leaf;\n",
                encoding="utf-8",
            )
            (phys_dir / "sub/nested_support").mkdir(parents=True, exist_ok=True)
            (phys_dir / "sub/nested_support/leaf.rs").write_text(
                "pub struct Interval { pub lo: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "sup.rs").write_text("mod sub_a;\n", encoding="utf-8")
            (phys_dir / "sup/sub_a.rs").parent.mkdir(parents=True, exist_ok=True)
            (phys_dir / "sup/sub_a.rs").write_text("mod sub_b;\n", encoding="utf-8")
            (phys_dir / "sup/sub_a").mkdir(parents=True, exist_ok=True)
            (phys_dir / "sup/sub_a/sub_b.rs").write_text(
                "pub struct EisensteinRat { pub a: i64 }\n",
                encoding="utf-8",
            )
            lib_rs = phys_dir / "lib.rs"
            lib_rs.write_text(
                lib_rs.read_text(encoding="utf-8")
                + "\nmod cfg_edge_cases;\n"
                + '#[path = "custom_t.rs"]\n#[cfg(test)]\nmod t_custom;\n'
                + '#[cfg(test)]\n#[path = "sub_dir/custom_p.rs"]\nmod my_custom_p;\n'
                + '#[cfg(test)]\n#[cfg_attr(all(), path = "cfg_attr_helper.rs")]\nmod cfg_attr_m;\n'
                + "#[cfg(test)]\npub(crate)mod nospace_mod;\n"
                + "mod inner_attr_test;\n"
                + "pub mod inline_inner_test {\n    #![cfg(test)]\n    pub struct Rational { pub n: i64 }\n}\n"
                + "#[cfg(test)]\nmod t {\n    mod inner_t;\n}\n"
                + "#[cfg(test)]\nmod test_support;\n"
                + "mod sub;\n"
                + "#[cfg(test)]\nmod sup;\n",
                encoding="utf-8",
            )

            # 3. Standard src/lib.rs crate + integration tests/ file referencing src/test_support.rs
            src_crate = rust_root / "sciences/physics/src_layout_crate"
            src_crate.mkdir(parents=True, exist_ok=True)
            (src_crate / "Cargo.toml").write_text(
                '[package]\nname = "src_layout_crate"\nversion = "0.1.0"\nedition = "2021"\n\n'
                '[lib]\npath = "src/lib.rs"\n\n'
                '[[test]]\nname = "integ_test"\npath = "tests/integ_test.rs"\n\n'
                '[lints]\nworkspace = true\n',
                encoding="utf-8",
            )
            (src_crate / "src").mkdir(parents=True, exist_ok=True)
            (src_crate / "src/lib.rs").write_text(
                "#[cfg(test)]\nmod test_support;\n",
                encoding="utf-8",
            )
            (src_crate / "src/test_support.rs").write_text(
                "mod support_sub;\n",
                encoding="utf-8",
            )
            (src_crate / "src/test_support").mkdir(parents=True, exist_ok=True)
            (src_crate / "src/test_support/support_sub.rs").write_text(
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            (src_crate / "tests").mkdir(parents=True, exist_ok=True)
            (src_crate / "tests/integ_test.rs").write_text(
                '#[path = "../src/test_support.rs"]\nmod test_helper;\n',
                encoding="utf-8",
            )

            self.assertEqual(
                harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=False),
                [],
            )
            with_tests = harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=True)
            hit_files = {h.file_rel for h in with_tests}
            for expected_rel in (
                "sciences/physics/quantum_physics/cfg_edge_cases.rs",
                "sciences/physics/quantum_physics/custom_t.rs",
                "sciences/physics/quantum_physics/t/inner_t.rs",
                "sciences/physics/quantum_physics/test_support/support_sub.rs",
                "sciences/physics/quantum_physics/sub_dir/inner.rs",
                "sciences/physics/quantum_physics/cfg_attr_helper.rs",
                "sciences/physics/quantum_physics/nospace_mod.rs",
                "sciences/physics/quantum_physics/inner_attr_test.rs",
                "sciences/physics/quantum_physics/lib.rs",
                "sciences/physics/quantum_physics/sub/nested_support/leaf.rs",
                "sciences/physics/quantum_physics/sup/sub_a/sub_b.rs",
                "sciences/physics/src_layout_crate/src/test_support/support_sub.rs",
            ):
                self.assertIn(expected_rel, hit_files)

            # 4. Negative controls:
            #    (a) 70+ char comment inside `#[cfg(test)] const /* ... */ fn` does not swallow following prod struct
            (phys_dir / "long_const_fn.rs").write_text(
                f"#[cfg(test)]\nconst /* {'x' * 72} */ fn helper_long() {{ let a = 1; }}\n"
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            #    (b) Deep unconditional `pub mod a { pub mod b { pub mod prod_sub; } }` + test alias
            (phys_dir / "a/b").mkdir(parents=True, exist_ok=True)
            (phys_dir / "a/b/prod_sub.rs").write_text(
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "sub_carrier.rs").write_text(
                '#[cfg(test)]\n#[path = "a/b/prod_sub.rs"]\nmod alias_in_test;\n',
                encoding="utf-8",
            )
            #    (c) shared_both.rs referenced under BOTH #[cfg(test)] and pub mod, plus child module
            (phys_dir / "shared_both.rs").write_text(
                "pub struct Rational { pub n: i64 }\npub mod shared_child;\n",
                encoding="utf-8",
            )
            (phys_dir / "shared_both").mkdir(parents=True, exist_ok=True)
            (phys_dir / "shared_both/shared_child.rs").write_text(
                "pub struct ExactRat { pub n: i64 }\n",
                encoding="utf-8",
            )
            #    (d) Unconditional `#[cfg_attr(all(), path = "prod_cfg_attr.rs")] pub mod prod_m;` + test alias
            (phys_dir / "prod_cfg_attr.rs").write_text(
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "cfg_attr_carrier.rs").write_text(
                '#[cfg(test)]\n#[path = "prod_cfg_attr.rs"]\nmod t_alias;\n',
                encoding="utf-8",
            )
            lib_rs.write_text(
                lib_rs.read_text(encoding="utf-8")
                + "pub mod long_const_fn;\n"
                + "pub mod a {\n    pub mod b {\n        pub mod prod_sub;\n    }\n}\n"
                + "mod sub_carrier;\n"
                + "#[cfg(test)]\n#[path = \"shared_both.rs\"]\nmod shared_test_alias;\n"
                + "pub mod shared_both;\n"
                + '#[cfg_attr(all(), path = "prod_cfg_attr.rs")]\npub mod prod_m;\n'
                + "mod cfg_attr_carrier;\n",
                encoding="utf-8",
            )
            prod_hits = harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=False)
            prod_files = {h.file_rel for h in prod_hits}
            self.assertIn("sciences/physics/quantum_physics/long_const_fn.rs", prod_files)
            self.assertIn("sciences/physics/quantum_physics/a/b/prod_sub.rs", prod_files)
            self.assertIn("sciences/physics/quantum_physics/shared_both.rs", prod_files)
            self.assertIn("sciences/physics/quantum_physics/shared_both/shared_child.rs", prod_files)
            self.assertIn("sciences/physics/quantum_physics/prod_cfg_attr.rs", prod_files)

    def test_self_17_snf_delegation_vs_reimplementation_and_raw_identifiers(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self17_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            # Thin delegation wrapper in math/homology/integral_chain_complex.rs must NOT trigger
            (rust_root / "math/homology/integral_chain_complex.rs").write_text(
                "use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "pub struct SparseIntegerMatrix;\n"
                "impl SparseIntegerMatrix {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            self.assertEqual(harness.scan_canonical_primitive_duplicates(rust_root), [])

            # Standalone reimplementation in math/homology/smith_normal_form.rs MUST trigger
            (rust_root / "math/homology/smith_normal_form.rs").write_text(
                "pub fn invariant_factors(_a: &[i64]) -> Vec<i64> { Vec::new() }\n",
                encoding="utf-8",
            )
            # Raw identifiers + compute_smith_normal_form + snf + snf_random MUST trigger
            phys_dir = rust_root / "sciences/physics/quantum_physics"
            (phys_dir / "raw_and_snf.rs").write_text(
                "pub struct r#Rational { pub n: i64 }\n"
                "pub fn r#rref() -> usize { 0 }\n"
                "pub fn compute_smith_normal_form(n: usize) -> usize { n }\n"
                "pub fn snf(a: usize) -> usize { a }\n"
                "pub fn snf_random() -> usize { 0 }\n",
                encoding="utf-8",
            )
            hits = harness.scan_canonical_primitive_duplicates(rust_root)
            syms_by_file = {(h.file_rel, h.symbol_or_token) for h in hits}
            self.assertIn(("math/homology/smith_normal_form.rs", "fn invariant_factors"), syms_by_file)
            self.assertIn(("sciences/physics/quantum_physics/raw_and_snf.rs", "struct Rational"), syms_by_file)
            self.assertIn(("sciences/physics/quantum_physics/raw_and_snf.rs", "fn rref"), syms_by_file)
            self.assertIn(
                ("sciences/physics/quantum_physics/raw_and_snf.rs", "fn compute_smith_normal_form"),
                syms_by_file,
            )
            self.assertIn(("sciences/physics/quantum_physics/raw_and_snf.rs", "fn snf"), syms_by_file)
            self.assertIn(("sciences/physics/quantum_physics/raw_and_snf.rs", "fn snf_random"), syms_by_file)
            self.assertFalse(any(h.file_rel == "math/homology/integral_chain_complex.rs" for h in hits))

    def test_self_18_mub_infix_bare_uppercase_exemptions_and_derivation_controls(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self18_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            # Allowlist exemption: checks_g02/tests/test_lean_receipts.rs must NOT trigger
            lean_rec = rust_root / "checks/checks_g02/tests/test_lean_receipts.rs"
            lean_rec.parent.mkdir(parents=True, exist_ok=True)
            lean_rec.write_text(
                "#[test]\nfn mub_import_closure_uses_the_public_pairing_source() {}\n",
                encoding="utf-8",
            )
            # Post-M3 extracted finite_field_gauss_norm.rs & decoupled test_finite_field_gauss_norm.rs -> 0 hits
            ffgn = rust_root / "math/information_theory/information/phase_kernels/finite_field_gauss_norm.rs"
            ffgn.parent.mkdir(parents=True, exist_ok=True)
            ffgn.write_text(
                "//! Exact finite-field Gauss-sum norm checks (MUB checks extracted in M3).\n"
                "pub struct ExplicitFinField { pub q: usize }\n"
                "pub fn quad_gauss_norm_sq() -> i64 { 0 }\n",
                encoding="utf-8",
            )
            test_ffgn = rust_root / "checks/checks_g07/tests/test_finite_field_gauss_norm.rs"
            test_ffgn.parent.mkdir(parents=True, exist_ok=True)
            test_ffgn.write_text(
                "#[test]\nfn control_even_characteristic_gf4_and_gf8_break_gauss_norm() {}\n",
                encoding="utf-8",
            )
            # Non-MUB file in domains/wdp/tests/derivation_controls/ must NOT trigger
            dc_dir = rust_root / "domains/wdp/tests/derivation_controls"
            dc_dir.mkdir(parents=True, exist_ok=True)
            (dc_dir / "plan_wdp_editorial.rs").write_text("pub fn ok() -> bool { true }\n", encoding="utf-8")
            self.assertEqual(harness.scan_mub_containment(repo_root, strict_subcrate_layout=True), [])

            # Pre-M3 finite_field_gauss_norm.rs & test_finite_field_gauss_norm.rs ARE flagged (not hidden)
            ffgn.write_text(
                "pub struct ExplicitFinField { pub q: usize }\n"
                "pub fn verify_complete_mub_suite() -> bool { true }\n",
                encoding="utf-8",
            )
            test_ffgn.write_text(
                "#[test]\nfn odd_prime_and_prime_power_fields_mub_and_gauss_norm() {}\n",
                encoding="utf-8",
            )
            pre_m3_hits = {
                (h.file_rel, h.symbol_or_token)
                for h in harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
            }
            self.assertIn(
                (
                    "math/information_theory/information/phase_kernels/finite_field_gauss_norm.rs",
                    "verify_complete_mub_suite",
                ),
                pre_m3_hits,
            )
            self.assertIn(
                (
                    "checks/checks_g07/tests/test_finite_field_gauss_norm.rs",
                    "odd_prime_and_prime_power_fields_mub_and_gauss_norm",
                ),
                pre_m3_hits,
            )
            ffgn.unlink()
            test_ffgn.unlink()

            # MUB file in domains/wdp/tests/derivation_controls/ MUST trigger
            (dc_dir / "wdp_21_16_mub6.rs").write_text("pub fn witness() {}\n", encoding="utf-8")

            # Concatenated filename + bare/infix/suffix/CamelCase/UPPERCASE declarations MUST trigger
            phys_dir = rust_root / "sciences/physics/quantum_physics"
            (phys_dir / "mubsolver.rs").write_text("pub fn helper() {}\n", encoding="utf-8")
            (phys_dir / "variants.rs").write_text(
                "pub mod mub {\n    pub fn inner() {}\n}\n"
                "pub fn mub() -> usize { 6 }\n"
                "pub fn solve_mub() -> bool { true }\n"
                "pub fn verify_mub6() -> bool { true }\n"
                "pub fn verify_mub_exhaustive() -> bool { true }\n"
                "pub fn carrier_d3_mub_tomography() -> bool { true }\n"
                "pub fn build_mub6_det_cycle() -> bool { true }\n"
                "pub fn qubit_mub_projectors() -> bool { true }\n"
                "pub mod composition_tensor_mub;\n"
                "pub struct QuantumMubState { pub d: usize }\n"
                "pub struct QuantumMub { pub d: usize }\n"
                "pub struct MUBMatrix { pub d: usize }\n",
                encoding="utf-8",
            )
            hits = harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
            hit_pairs = {(h.file_rel, h.symbol_or_token) for h in hits}
            self.assertIn(("domains/wdp/tests/derivation_controls/wdp_21_16_mub6.rs", "wdp_21_16_mub6.rs"), hit_pairs)
            self.assertIn(("sciences/physics/quantum_physics/mubsolver.rs", "mubsolver.rs"), hit_pairs)
            for sym in (
                "mub",
                "solve_mub",
                "verify_mub6",
                "verify_mub_exhaustive",
                "carrier_d3_mub_tomography",
                "build_mub6_det_cycle",
                "qubit_mub_projectors",
                "composition_tensor_mub",
                "QuantumMubState",
                "QuantumMub",
                "MUBMatrix",
            ):
                self.assertIn(("sciences/physics/quantum_physics/variants.rs", sym), hit_pairs)
            self.assertFalse(any(h.file_rel.endswith("test_lean_receipts.rs") for h in hits))
            self.assertFalse(any(h.file_rel.endswith("plan_wdp_editorial.rs") for h in hits))

    def test_self_19_escapes_n6_target_deps_manifest_norm_pycache_and_dir_moves_old_overlap(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self19_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            # 1. Legitimate OUT_DIR & my_path controls produce 0 escape hits
            comb_lib = rust_root / "math/combinatorics/lib.rs"
            comb_lib.write_text(
                comb_lib.read_text(encoding="utf-8")
                + '\ninclude!(concat!(env!("OUT_DIR"), "/generated.rs"));\n'
                + 'include!(concat!(option_env!("OUT_DIR"), "/opt_gen.rs"));\n'
                + '#[cfg_attr(test, my_path = "ignored")]\npub struct SafeCfg;\n',
                encoding="utf-8",
            )
            self.assertEqual(harness.find_path_and_include_escapes(rust_root), [])

            # 2. concat! without CARGO_MANIFEST_DIR, OUT_DIR_fake spoof, loose root CARGO_MANIFEST_DIR, cfg_attr path
            (rust_root / "math/combinatorics/escapes.rs").write_text(
                'include!(concat!("../number_theory/", "lib.rs"));\n'
                'include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../OUT_DIR_fake.rs"));\n'
                '#[cfg_attr(all(), path = "../number_theory/lib.rs")]\nmod s1;\n'
                '#[cfg_attr(unix, path = r#"../number_theory/lib.rs"#)]\nmod s2;\n',
                encoding="utf-8",
            )
            (rust_root / "root_inc.rs").write_text(
                'include!(concat!(env!("CARGO_MANIFEST_DIR"), "/math/number_theory/lib.rs"));\n',
                encoding="utf-8",
            )
            escapes = harness.find_path_and_include_escapes(rust_root)
            esc_tuples = {(h.category, h.file_rel, h.symbol_or_token) for h in escapes}
            self.assertIn(("include_escape", "math/combinatorics/escapes.rs", "../number_theory/lib.rs"), esc_tuples)
            self.assertIn(
                ("include_escape_missing_target", "math/combinatorics/escapes.rs", "../OUT_DIR_fake.rs"),
                esc_tuples,
            )
            self.assertEqual(
                sum(
                    1
                    for h in escapes
                    if h.category == "path_escape" and h.file_rel == "math/combinatorics/escapes.rs"
                ),
                2,
            )
            self.assertIn(("include_escape", "root_inc.rs", "math/number_theory/lib.rs"), esc_tuples)

            # 3. [target.'cfg(unix)'.dependencies] in n6_cover/Cargo.toml caught
            n6_mf = rust_root / "math/mub/n6_cover/Cargo.toml"
            n6_mf.write_text(
                n6_mf.read_text(encoding="utf-8")
                + '\n[target.\'cfg(unix)\'.dependencies]\nengine_kernel = { path = "../../../core/kernel" }\n',
                encoding="utf-8",
            )
            n6_errs = harness.scan_n6_cover_guards(rust_root)
            self.assertTrue(any("target.cfg(unix).dependencies.engine_kernel" in e for e in n6_errs))

            # 4. old-to-old overlap in directory_moves.tsv rejected
            (rust_root / "math/directory_moves.tsv").write_text(
                "previous_directory\tcurrent_directory\n"
                "code/rust/wdp\tcode/rust/domains/wdp\n"
                "code/rust/wdp/ddc\tcode/rust/math/mub/systems\n",
                encoding="utf-8",
            )
            self.assertFalse(harness.parse_and_validate_directory_moves(repo_root).valid)

            # 5. .cargo/config.toml / rustfmt.toml / rust-toolchain.toml NOT orphan manifests
            cargo_cfg = rust_root / ".cargo/config.toml"
            cargo_cfg.parent.mkdir(parents=True, exist_ok=True)
            cargo_cfg.write_text("[build]\njobs = 1\n", encoding="utf-8")
            (rust_root / "rustfmt.toml").write_text('edition = "2021"\n', encoding="utf-8")
            (rust_root / "rust-toolchain.toml").write_text('[toolchain]\nchannel = "1.100.0"\n', encoding="utf-8")
            self.assertEqual(harness.find_orphan_manifests_and_lockfiles(rust_root), [])

            # 6. __pycache__/*.pyc ignored in scan_encoding_and_naming
            pyc = rust_root / "checks/__pycache__/mod.cpython-312.pyc"
            pyc.parent.mkdir(parents=True, exist_ok=True)
            pyc.write_bytes(b"\xff\xfe\r\nbinary\r\n")
            self.assertEqual(harness.scan_encoding_and_naming(repo_root), [])

            # 7. Workspace member normalization + escape rejection
            ws_mf = rust_root / "Cargo.toml"
            ws_raw = ws_mf.read_text(encoding="utf-8")
            ws_mf.write_text(ws_raw.replace('"core/kernel"', '"math/../core/kernel"'), encoding="utf-8")
            ws_info = harness.parse_workspace_cargo(rust_root)
            self.assertIn("core/kernel", ws_info.members)
            self.assertNotIn("math/../core/kernel", ws_info.members)
            ws_mf.write_text(ws_raw.replace('"core/kernel"', '"../outside_crate"'), encoding="utf-8")
            with self.assertRaises(harness.E2EHarnessError):
                harness.parse_workspace_cargo(rust_root)

    def test_self_20_consumer_tightenings_injectors_arch_gate_and_run_e2e_failed_test(self) -> None:
        # 1. Tightened consumer checks fail on all 5 subtle fault mutations
        with tempfile.TemporaryDirectory(prefix="omega_self20_cons_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)

            zed_mf = (
                repo_root
                / "atlas/papers/007_computation_and_information/000_from_u0_to_computation/"
                "sat_solver/zed_witnessed_pairs/Cargo.toml"
            )
            zed_mf.write_text(
                zed_mf.read_text(encoding="utf-8").replace(
                    'omega_zed_solver = { path = "../../../../../../code/rust/compute/solvers/zed" }',
                    'omega_zed_solver = { path = "../../../../../../code/rust/solvers/zed" }',
                ),
                encoding="utf-8",
            )
            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            adapter_py.write_text('MANIFEST = "code/rust/src/Cargo.toml"\nBIN = "wrong_bin"\n', encoding="utf-8")
            gated_rs = repo_root / "code/rust/checks/checks_g07/gated_execution.rs"
            gated_rs.write_text(
                gated_rs.read_text(encoding="utf-8").replace(
                    "dag/v2/receipts/f2_replay_sources/v{edition}/{family}.json",
                    "wrong/path/{family}.json",
                ),
                encoding="utf-8",
            )
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            parity_py.write_text(
                '# fake comment: math/mub/math and math/mub/n6_cover\nCOVER = "code/rust/math/mub"\n',
                encoding="utf-8",
            )
            pairs_json = repo_root / "anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"
            pairs_doc = json.loads(pairs_json.read_text(encoding="utf-8"))
            pairs_doc[0]["evidence"] = ["code/rust/core/kernel/Cargo.toml"]
            pairs_json.write_text(json.dumps(pairs_doc, indent=2), encoding="utf-8")

            cons = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(cons["zed_witnessed_pairs"].valid)
            self.assertFalse(cons["apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"].valid)
            self.assertFalse(cons["apps/codex_search/atlas/infrastructure/git_dag_projection.py"].valid)
            self.assertFalse(cons["atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"].valid)
            self.assertFalse(cons["anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"].valid)

        # 2. Expanded inject_f09_private_primitive, inject_f07_n6_cover_float_token("as f64"), and arch-gate strict
        with tempfile.TemporaryDirectory(prefix="omega_self20_gate_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=True)
            rust_root = repo_root / "code/rust"

            for prim, exp_cat in (
                ("dot", "duplicate_dot"),
                ("dot_product", "duplicate_dot"),
                ("gcd", "duplicate_gcd"),
                ("gcd_usize", "duplicate_gcd"),
                ("row_reduce", "duplicate_rref"),
                ("smith_normal_form", "duplicate_smith_normal_form"),
                ("ChainComplex", "duplicate_chain_complex"),
                ("CochainComplex", "duplicate_cochain_complex"),
                ("Interval", "duplicate_interval"),
                ("Cyc12", "duplicate_cyclotomic"),
            ):
                fixtures.inject_f09_private_primitive(repo_root, prim)
                hits = harness.scan_canonical_primitive_duplicates(rust_root)
                self.assertTrue(any(h.category == exp_cat for h in hits), msg=prim)

            # Private (non-pub) duplicate primitive + category_theory -> lie_theory + workspace/build-dep in arch-gate
            phys_priv = rust_root / "sciences/physics/quantum_physics/priv_dup.rs"
            phys_priv.write_text("struct Rational { n: i64 }\n", encoding="utf-8")
            cat_dir = rust_root / "math/category_theory"
            cat_dir.mkdir(parents=True, exist_ok=True)
            (cat_dir / "Cargo.toml").write_text(
                '[package]\nname = "engine_category_theory"\nversion = "0.1.0"\nedition = "2021"\n'
                'license = "PolyForm-Noncommercial-1.0.0"\n\n[lib]\npath = "lib.rs"\n\n'
                '[build-dependencies]\nengine_lie_theory.workspace = true\n\n'
                '[lints]\nworkspace = true\n',
                encoding="utf-8",
            )
            (cat_dir / "lib.rs").write_text("pub fn cat_ok() -> bool { true }\n", encoding="utf-8")

            fixtures.inject_f11_duplicate_pyjson(repo_root)
            gate_dup = harness.run_cargo_cmd(
                rust_root,
                [
                    "run",
                    "-p",
                    "governance",
                    "--bin",
                    "arch-gate",
                    "--",
                    "--root",
                    str(repo_root),
                    "--mode",
                    "strict",
                    "--format",
                    "json",
                ],
                locked=True,
            )
            self.assertEqual(gate_dup.returncode, 1, msg=gate_dup.stdout + gate_dup.stderr)
            dup_doc = json.loads(gate_dup.stdout)
            self.assertGreaterEqual(dup_doc["violation_count"], 13)
            self.assertTrue(
                any(
                    f["rule"] == "duplicate_primitive" and "priv_dup.rs" in f["path"]
                    for f in dup_doc["findings"]
                )
            )
            self.assertTrue(
                any(
                    f["rule"] == "intra_math_inversion" and "math/category_theory" in f["path"]
                    for f in dup_doc["findings"]
                )
            )

            fixtures.inject_f07_n6_cover_float_token(repo_root, "as f64")
            self.assertTrue(any("as f64" in e for e in harness.scan_n6_cover_guards(rust_root)))
            n6_chk = harness.run_cargo_cmd(rust_root, ["check", "-p", "mub_n6_cover"], locked=True)
            self.assertEqual(n6_chk.returncode, 0, msg=n6_chk.stderr)
            n6_tst = harness.run_cargo_cmd(rust_root, ["test", "-p", "mub_n6_cover"], locked=True)
            self.assertNotEqual(n6_tst.returncode, 0)

        # 3. run_e2e preserves unittest.loader._FailedTest under --feature and prints details at -v
        with tempfile.TemporaryDirectory(prefix="omega_self20_cli_") as tmp:
            bad_mod = Path(tmp) / "test_tier1_broken.py"
            bad_mod.write_text("def broken(:\n", encoding="utf-8")
            broken_suite = unittest.TestLoader().discover(tmp, pattern="test_tier1_*.py")
            broken_cases = run_e2e._iter_test_cases(broken_suite)
            self.assertEqual(len(broken_cases), 1)
            self.assertTrue(run_e2e._matches_feature(broken_cases[0], "F01", "tier1"))

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                res = run_e2e._run_suite(broken_suite, verbosity=1)
            self.assertFalse(res["passed"])
            self.assertIn("[ERROR]", buf.getvalue())
            self.assertIn("SyntaxError", buf.getvalue())

    def test_self_21_r3_mub_snf_escapes_gov_pruning_and_dir_moves(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self21_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            # 1. MUB plural `mubs`, digit-prefixed `5mub`/`6mub`, and MixedCase `Mub[a-z]`
            phys_dir = rust_root / "sciences/physics/quantum_physics"
            (phys_dir / "finite_maps.rs").write_text(
                "pub fn build_qutrit_mubs() {}\n"
                "pub fn canonical_5mub_gramian() {}\n"
                "pub fn canonical_6mub_gramian() {}\n"
                "pub fn verify_d6_product_mubs() {}\n"
                "pub struct Mubsolver;\n"
                "pub struct QutritMubs;\n",
                encoding="utf-8",
            )
            mub_hits = harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
            mub_syms = {h.symbol_or_token for h in mub_hits if h.file_rel.endswith("finite_maps.rs")}
            self.assertEqual(
                mub_syms,
                {
                    "build_qutrit_mubs",
                    "canonical_5mub_gramian",
                    "canonical_6mub_gramian",
                    "verify_d6_product_mubs",
                    "Mubsolver",
                    "QutritMubs",
                },
            )

            # 2. _is_delegating_snf_wrapper: [usize; 2] array param exempted vs spoof/loop caught
            (rust_root / "math/homology/integral_chain_complex.rs").write_text(
                "use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "pub struct SparseIntegerMatrix;\n"
                "impl SparseIntegerMatrix {\n"
                "    pub fn invariant_factors(&self, _dims: [usize; 2]) -> Vec<i64> {\n"
                "        let _ = smith_normal_form_checked().map_err(|_e| 0usize);\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            nf_tests = rust_root / "checks/normal_forms/tests"
            nf_tests.mkdir(parents=True, exist_ok=True)
            (nf_tests / "domain_forms_reference.rs").write_text(
                "use normal_forms::domain::topology::*;\n"
                "fn snf() -> Value {\n"
                "    for m in [vec![1]] {\n"
                "        let _ = compute_smith_normal_form_i64(&m);\n"
                "    }\n"
                "    Value::Null\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "spoof_snf.rs").write_text(
                "use linear_algebra::OtherType;\n"
                "pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "    let smith_normal_form_checked = 42;\n"
                "    vec![smith_normal_form_checked]\n"
                "}\n"
                "pub fn snf() -> Value {\n"
                "    let _unused = || compute_smith_normal_form();\n"
                "    Value::Null\n"
                "}\n",
                encoding="utf-8",
            )
            (rust_root / "math/homology/loop_snf.rs").write_text(
                "use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "    while false { let _ = smith_normal_form_checked(); }\n"
                "    Vec::new()\n"
                "}\n",
                encoding="utf-8",
            )
            dups = harness.scan_canonical_primitive_duplicates(rust_root)
            dup_pairs = {(h.file_rel, h.symbol_or_token) for h in dups}
            self.assertNotIn(("math/homology/integral_chain_complex.rs", "fn invariant_factors"), dup_pairs)
            self.assertNotIn(("checks/normal_forms/tests/domain_forms_reference.rs", "fn snf"), dup_pairs)
            self.assertIn(("sciences/physics/quantum_physics/spoof_snf.rs", "fn invariant_factors"), dup_pairs)
            self.assertIn(("sciences/physics/quantum_physics/spoof_snf.rs", "fn snf"), dup_pairs)
            self.assertIn(("math/homology/loop_snf.rs", "fn invariant_factors"), dup_pairs)

            # 3. `concat !` space & `std::concat!` escapes caught
            (rust_root / "math/combinatorics/concat_escapes.rs").write_text(
                'include!(concat ! ("../number_theory/", "lib.rs"));\n'
                'include!(std::concat!("../number_theory/", "lib.rs"));\n',
                encoding="utf-8",
            )
            esc = harness.find_path_and_include_escapes(rust_root)
            concat_hits = [
                h
                for h in esc
                if h.file_rel == "math/combinatorics/concat_escapes.rs" and h.category == "include_escape"
            ]
            self.assertEqual(len(concat_hits), 2)

            # 4. verify_governance_records prunes code/rust/target/ cleanly
            target_junk = rust_root / "target/debug/junk.contract.score.yaml"
            target_junk.parent.mkdir(parents=True, exist_ok=True)
            target_junk.write_text("{corrupt invalid json", encoding="utf-8")
            gov_rep = harness.verify_governance_records(repo_root)
            self.assertTrue(gov_rep.valid, msg=gov_rep)

            # 5. directory_moves.tsv whitespace around tab, `//`, `/..`, `/.` rejected
            tsv = rust_root / "math/directory_moves.tsv"
            for bad_row in (
                "code/rust/wdp \tcode/rust/domains/wdp",
                "code/rust/wdp\t code/rust/domains/wdp",
                "code/rust/wdp/..\tcode/rust/domains/wdp",
                "code/rust/wdp/.\tcode/rust/domains/wdp",
                "code/rust//wdp\tcode/rust/domains/wdp",
            ):
                tsv.write_text(f"previous_directory\tcurrent_directory\n{bad_row}\n", encoding="utf-8")
                self.assertFalse(
                    harness.parse_and_validate_directory_moves(repo_root, check_targets_exist=False).valid,
                    msg=bad_row,
                )

    def test_self_22_r3_consumers_composable_injectors_arch_gate_mub_and_cli_module_mode(self) -> None:
        # 1. Consumer checks: valid MUB_ROOT / "math" accepted; all bypasses rejected
        with tempfile.TemporaryDirectory(prefix="omega_self22_cons_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            parity_py.write_text(
                'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                'MATH_DIR = MUB_ROOT / "math"\n'
                'COVER_DIR = MUB_ROOT / "n6_cover"\n',
                encoding="utf-8",
            )
            cons_ok = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertTrue(cons_ok["atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"].valid)

            for bad_parity in (
                'COVER = ROOT / "code/rust/math/mub"\nMSG = "math/mub/math and math/mub/n6_cover"\n',
                'MUB_ROOT = ROOT / "code" / "rust" / "math" / "mub"\n',
            ):
                parity_py.write_text(bad_parity, encoding="utf-8")
                c_bad = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
                self.assertFalse(
                    c_bad["atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"].valid,
                    msg=bad_parity,
                )

            # Split-path `Path("code") / "rust" / "src" / "Cargo.toml"` + dead tuple rejected;
            # live-style self._repo_root / "code" / "rust" / "Cargo.toml" accepted
            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            adapter_py.write_text(
                "class Adapter:\n"
                "    def cmd(self):\n"
                '        mf = self._repo_root / "code" / "rust" / "Cargo.toml"\n'
                '        return ["cargo", "--manifest-path", str(mf), "-p", "checks_g03", "--bin", "dag_v2_gate"]\n',
                encoding="utf-8",
            )
            c_ad_ok = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertTrue(c_ad_ok["apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"].valid)

            adapter_py.write_text(
                'DEAD = ("code/rust/Cargo.toml", "checks_g03", "dag_v2_gate")\n'
                'ACTUAL = Path("code") / "rust" / "src" / "Cargo.toml"\n',
                encoding="utf-8",
            )
            c_ad_bad = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_ad_bad["apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"].valid)

            # reviewed_language_pairs.json: null evidence and mismatched rust.path dir rejected
            pairs_json = repo_root / "anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"
            orig_pairs = json.loads(pairs_json.read_text(encoding="utf-8"))
            bad_null = json.loads(json.dumps(orig_pairs))
            bad_null[0]["evidence"] = None
            pairs_json.write_text(json.dumps(bad_null, indent=2), encoding="utf-8")
            c_p1 = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_p1["anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"].valid)

            bad_dir = json.loads(json.dumps(orig_pairs))
            kernel_rs = repo_root / "code/rust/core/kernel/lib.rs"
            bad_dir[0]["rust"]["path"] = "code/rust/core/kernel/lib.rs"
            bad_dir[0]["rust"]["sha256"] = hashlib.sha256(kernel_rs.read_bytes()).hexdigest()
            bad_dir[0]["rust"]["symbols"] = [{"name": "omega_mub_math::crate_ready", "line": 1}]
            pairs_json.write_text(json.dumps(bad_dir, indent=2), encoding="utf-8")
            c_p2 = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_p2["anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"].valid)

            # zed_witnessed_pairs: deleted engine_solvers and core/kernel hijack rejected
            zed_mf = (
                repo_root
                / "atlas/papers/007_computation_and_information/000_from_u0_to_computation/"
                "sat_solver/zed_witnessed_pairs/Cargo.toml"
            )
            zed_orig = zed_mf.read_text(encoding="utf-8")
            zed_mf.write_text(zed_orig.replace("engine_solvers.workspace = true\n", ""), encoding="utf-8")
            c_z1 = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_z1["zed_witnessed_pairs"].valid)

            zed_mf.write_text(
                zed_orig.replace(
                    "engine_solvers.workspace = true",
                    'engine_solvers = { path = "../../../../../../code/rust/core/kernel" }',
                ),
                encoding="utf-8",
            )
            c_z2 = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_z2["zed_witnessed_pairs"].valid)

            zed_mf.write_text(zed_orig, encoding="utf-8")
            ws_zed = repo_root / "code/rust/compute/solvers/zed/Cargo.toml"
            ws_zed.write_text(
                ws_zed.read_text(encoding="utf-8").replace(
                    'engine_solvers = { path = ".." }',
                    'engine_solvers = { path = "../../../core/kernel" }',
                ),
                encoding="utf-8",
            )
            c_z3 = {c.consumer: c for c in harness.verify_consumer_paths(repo_root)}
            self.assertFalse(c_z3["zed_witnessed_pairs"].valid)

        # 2. Composable _append_dep after inject_f03_missing_workspace_lints
        with tempfile.TemporaryDirectory(prefix="omega_self22_dep_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            fixtures.inject_f03_missing_workspace_lints(repo_root, "core/kernel")
            fixtures.inject_f03_build_dep_upward(repo_root)
            fixtures.inject_f03_missing_workspace_lints(repo_root, "math/number_theory")
            fixtures.inject_f06_intra_math_inversion(repo_root, dev_dep=True)
            v = harness.validate_tier_dag(repo_root / "code/rust", include_dev_deps=True)
            rules = {x.rule_id for x in v}
            self.assertIn("core_upward_inversion", rules)
            self.assertIn("intra_math_inversion", rules)

        # 3. Compiled arch-gate --mode strict catches mixed-case math/Mub/lib.rs & MubLeak.rs
        with tempfile.TemporaryDirectory(prefix="omega_self22_arch_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=True)
            rust_root = repo_root / "code/rust"
            (rust_root / "math/Mub").mkdir(parents=True, exist_ok=True)
            (rust_root / "math/Mub/lib.rs").write_text("pub fn mixed() {}\n", encoding="utf-8")
            (rust_root / "sciences/physics/quantum_physics/MubLeak.rs").write_text(
                "pub fn mub_leak() {}\n", encoding="utf-8"
            )
            gate = harness.run_cargo_cmd(
                rust_root,
                [
                    "run",
                    "-p",
                    "governance",
                    "--bin",
                    "arch-gate",
                    "--",
                    "--root",
                    str(repo_root),
                    "--mode",
                    "strict",
                    "--format",
                    "json",
                ],
                locked=True,
            )
            self.assertEqual(gate.returncode, 1, msg=gate.stdout + gate.stderr)
            doc = json.loads(gate.stdout)
            rules = {(f["rule"], f["path"]) for f in doc["findings"]}
            self.assertIn(("mub_case_collision", "code/rust/math/Mub/lib.rs"), rules)
            self.assertIn(("mub_outside_canonical_dir", "code/rust/sciences/physics/quantum_physics/MubLeak.rs"), rules)

        # 4. run_e2e.py `-m` module mode handles SyntaxError, RuntimeError, and SkipTest identically to script mode
        with tempfile.TemporaryDirectory(prefix="omega_self22_cli_") as tmp:
            tmp_path = Path(tmp)
            pkg = tmp_path / "fake_suite"
            pkg.mkdir(parents=True, exist_ok=True)
            for fname in ("__init__.py", "harness.py", "run_e2e.py"):
                (pkg / fname).write_text((_SUITE_DIR / fname).read_text(encoding="utf-8"), encoding="utf-8")
            (pkg / "test_tier2_ok.py").write_text(
                "import unittest\nclass Ok(unittest.TestCase):\n    def test_t2_f01_ok(self): pass\n",
                encoding="utf-8",
            )
            bad_mod = pkg / "test_tier1_bad.py"
            for bad_src, err_tok in (
                ("def broken(:\n", "SyntaxError"),
                ('raise RuntimeError("import boom")\n', "RuntimeError"),
            ):
                bad_mod.write_text(bad_src, encoding="utf-8")
                rep = tmp_path / f"rep_{err_tok}.json"
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        "-m",
                        "fake_suite.run_e2e",
                        "--mode",
                        "fixture",
                        "--tier",
                        "all",
                        "--feature",
                        "F01",
                        "--json-report",
                        str(rep),
                        "-v",
                    ],
                    cwd=tmp_path,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertEqual(proc.returncode, 1, msg=proc.stdout + proc.stderr)
                self.assertIn("[ERROR]", proc.stdout)
                self.assertIn(err_tok, proc.stdout)
                self.assertTrue(rep.is_file())
                rep_doc = json.loads(rep.read_text(encoding="utf-8"))
                self.assertEqual(rep_doc["overall_status"], "FAIL")
                self.assertEqual(rep_doc["total_errors"], 1)
                self.assertEqual(rep_doc["total_tests_run"], 2)

            bad_mod.write_text('import unittest\nraise unittest.SkipTest("mod skip")\n', encoding="utf-8")
            skip_rep = tmp_path / "rep_skip.json"
            skip_proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "fake_suite.run_e2e",
                    "--mode",
                    "fixture",
                    "--tier",
                    "all",
                    "--json-report",
                    str(skip_rep),
                ],
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(skip_proc.returncode, 0, msg=skip_proc.stdout + skip_proc.stderr)
            self.assertTrue(skip_rep.is_file())

    def test_self_23_r4_snf_mub_escapes_consumers_and_lints_injector(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self23_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            # 1. SNF wrapper: 3 bypasses caught + 2 false positives + aliases exempted
            (phys_dir / "snf_r4.rs").write_text(
                "use linear_algebra::smith_normal_form::{self, smith_normal_form_checked};\n"
                "use linear_algebra as la;\n"
                "use linear_algebra::smith_normal_form as snf_mod;\n"
                "pub struct DeadFn; impl DeadFn {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        fn _dead() { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadIf; impl DeadIf {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if (!true) { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadArm; impl DeadArm {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _d = match 0 { _ => || smith_normal_form_checked() };\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct MatchOr; impl MatchOr {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        match self.mode() {\n"
                "            | 0 | 1 => { let _ = smith_normal_form_checked(); Vec::new() }\n"
                "            _ => Vec::new(),\n"
                "        }\n"
                "    }\n"
                "}\n"
                "pub struct SubQual; impl SubQual {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct CrateAlias; impl CrateAlias {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = la::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ModAlias; impl ModAlias {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = snf_mod::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            nf_dir = rust_root / "checks/normal_forms/tests"
            nf_dir.mkdir(parents=True, exist_ok=True)
            (nf_dir / "spoof_r4.rs").write_text(
                "fn snf() -> Value {\n"
                "    let _u = match 0 { _ => || compute_smith_normal_form() };\n"
                "    Value::Null\n"
                "}\n",
                encoding="utf-8",
            )
            dups = harness.scan_canonical_primitive_duplicates(rust_root)
            snf_hits = {(h.file_rel, h.line_no) for h in dups if h.category == "duplicate_smith_normal_form"}
            self.assertEqual(
                snf_hits,
                {
                    ("sciences/physics/quantum_physics/snf_r4.rs", 5),
                    ("sciences/physics/quantum_physics/snf_r4.rs", 11),
                    ("sciences/physics/quantum_physics/snf_r4.rs", 17),
                    ("checks/normal_forms/tests/spoof_r4.rs", 1),
                },
            )

            # 2. MUB case-insensitive substring + const + macro_rules! declarations
            (phys_dir / "hostile_decls.rs").write_text(
                "pub fn build_qutritmubs() {}\n"
                "#[allow(non_camel_case_types)] pub struct mubsolver;\n"
                "pub fn check_submub() {}\n"
                "pub fn mubify() {}\n"
                "pub fn qutritmub() {}\n"
                "#[allow(non_snake_case)] pub fn mUb() {}\n"
                "pub const MUB_BOUND: usize = 6;\n"
                "macro_rules! mub_macro { () => {} }\n",
                encoding="utf-8",
            )
            mub_syms = {
                h.symbol_or_token
                for h in harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
                if h.file_rel.endswith("hostile_decls.rs")
            }
            self.assertEqual(
                mub_syms,
                {
                    "build_qutritmubs",
                    "mubsolver",
                    "check_submub",
                    "mubify",
                    "qutritmub",
                    "mUb",
                    "MUB_BOUND",
                    "mub_macro",
                },
            )

            # 3. ::std::concat! and ::std::env! escape detection + ::std::env!("OUT_DIR") allow
            (rust_root / "math/combinatorics/global_concat.rs").write_text(
                'include!(::std::concat!("../number_theory/", "lib.rs"));\n'
                'include!(::std::concat!(::std::env!("CARGO_MANIFEST_DIR"), "/../number_theory/lib.rs"));\n'
                'include!(::std::env!("OUT_DIR"));\n',
                encoding="utf-8",
            )
            esc_hits = [
                h
                for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("global_concat.rs")
            ]
            self.assertEqual(len(esc_hits), 2)

            # 4. All 5 hardened consumer checks (valid forms + subtle spoofs)
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            for valid_parity in (
                (
                    'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, COVER_DIR = MUB_ROOT / "math", MUB_ROOT / "n6_cover"\n'
                    "def run():\n    return (MATH_DIR, COVER_DIR)\n"
                ),
                (
                    'MUB_BASE = "code/rust/math/mub"\n'
                    'MATH_DIR = ROOT / f"{MUB_BASE}/math"\n'
                    'COVER_DIR = ROOT / f"{MUB_BASE}/n6_cover"\n'
                ),
                'DIRS = [ROOT / "code/rust/math/mub" / s for s in ("math", "n6_cover")]\n',
            ):
                parity_py.write_text(valid_parity, encoding="utf-8")
                self.assertTrue(harness._check_dual_home_parity_consumer(repo_root).valid, msg=valid_parity)
            for bad_parity in (
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'DOCS = ("code/rust/math/mub/math", "code/rust/math/mub/n6_cover")\n'
                ),
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    "def expected_files():\n"
                    '    _ = ("code/rust/math/mub/math", "code/rust/math/mub/n6_cover")\n'
                    '    return list(COVER.rglob("*.rs"))\n'
                ),
            ):
                parity_py.write_text(bad_parity, encoding="utf-8")
                self.assertFalse(harness._check_dual_home_parity_consumer(repo_root).valid, msg=bad_parity)

            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            for valid_ad in (
                (
                    "class A:\n    def cmd(self):\n"
                    '        r = "code/rust"\n'
                    '        return [str(self._repo_root / f"{r}/Cargo.toml"), "checks_g03", "dag_v2_gate"]\n'
                ),
                (
                    'RUST_DIR, MF = "code/rust", "Cargo.toml"\n'
                    "class A:\n    def cmd(self):\n"
                    '        return [str(self._repo_root / RUST_DIR / MF), "checks_g03", "dag_v2_gate"]\n'
                ),
            ):
                adapter_py.write_text(valid_ad, encoding="utf-8")
                self.assertTrue(harness._check_rust_gate_adapter_consumer(repo_root).valid, msg=valid_ad)
            adapter_py.write_text(
                'a, b = "sr", "c"\n'
                'mf = self._repo_root / "code" / "rust" / f"{a}{b}" / "Cargo.toml"\n'
                'OK = ("code/rust/Cargo.toml", "checks_g03", "dag_v2_gate")\n',
                encoding="utf-8",
            )
            self.assertFalse(harness._check_rust_gate_adapter_consumer(repo_root).valid)

            pairs_json = repo_root / "anomalon/omega_engine/operations/operations/dag/taxonomy/reviewed_language_pairs.json"
            orig_pairs = json.loads(pairs_json.read_text(encoding="utf-8"))
            for mut in ({"rust": None}, {"rust": {**orig_pairs[0]["rust"], "symbols": []}}):
                pairs_json.write_text(json.dumps([dict(orig_pairs[0], **mut)]), encoding="utf-8")
                self.assertFalse(harness._check_reviewed_language_pairs_consumer(repo_root).valid, msg=str(mut))

            proj_py = repo_root / "apps/codex_search/atlas/infrastructure/git_dag_projection.py"
            proj_py.write_text('STALE = "code/rust/src/checks/checks_g07/gated_execution.rs"\n', encoding="utf-8")
            self.assertFalse(harness._check_git_dag_projection_consumer(repo_root).valid)

            # Stale pre-M4 zed path rejected even when target dir solvers/zed exists
            pre_m4_zed = rust_root / "solvers/zed"
            pre_m4_zed.mkdir(parents=True, exist_ok=True)
            (rust_root / "solvers/Cargo.toml").write_text(
                '[package]\nname = "engine_solvers"\nversion = "0.1.0"\nedition = "2021"\n'
                '[lib]\npath = "lib.rs"\n',
                encoding="utf-8",
            )
            (rust_root / "solvers/lib.rs").write_text("pub fn old() {}\n", encoding="utf-8")
            (pre_m4_zed / "Cargo.toml").write_text(
                '[package]\nname = "omega_zed_solver"\nversion = "0.1.0"\nedition = "2021"\n'
                '[lib]\npath = "lib.rs"\n[workspace]\nmembers = [\n'
                '    "../../../../atlas/papers/007_computation_and_information/'
                '000_from_u0_to_computation/sat_solver/zed_witnessed_pairs"\n]\n'
                '[workspace.dependencies]\nengine_solvers = { path = ".." }\n'
                '[dependencies]\nengine_solvers.workspace = true\n',
                encoding="utf-8",
            )
            (pre_m4_zed / "lib.rs").write_text("pub fn old_zed() {}\n", encoding="utf-8")
            fixtures.inject_f12_stale_consumer_path(repo_root, consumer="zed")
            self.assertFalse(harness._check_zed_witnessed_pairs_consumer(repo_root).valid)

            # 5. inject_f03_missing_workspace_lints preserves [dependencies.*] workspace = true
            nt_mf = rust_root / "math/number_theory/Cargo.toml"
            nt_mf.write_text(
                nt_mf.read_text(encoding="utf-8") + "\n[dependencies.engine_kernel]\nworkspace = true\n",
                encoding="utf-8",
            )
            fixtures.inject_f03_missing_workspace_lints(repo_root, "math/number_theory")
            nt_after = nt_mf.read_text(encoding="utf-8")
            self.assertIn("[dependencies.engine_kernel]\nworkspace = true", nt_after)
            self.assertNotIn("[lints]", nt_after)

    def test_self_24_r5_snf_delims_consumer_ast_cfg_attr_and_lints(self) -> None:
        with tempfile.TemporaryDirectory(prefix="omega_self24_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            # 1. Gap 1: SNF dead else, nested if false in then, 1==2 / 0!=0 / 1!=1, closure generics & turbofish
            (phys_dir / "snf_r5.rs").write_text(
                "use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "pub struct DeadElse; impl DeadElse {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if true { Vec::new() } else { let _ = smith_normal_form_checked(); Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct NestedDead; impl NestedDead {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if true {\n"
                "            if false { let _ = smith_normal_form_checked(); }\n"
                "            Vec::new()\n"
                "        } else {\n"
                "            let _ = smith_normal_form_checked();\n"
                "            Vec::new()\n"
                "        }\n"
                "    }\n"
                "}\n"
                "pub struct ElseIfChain; impl ElseIfChain {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if 0 != 1 { Vec::new() } else if x { let _ = smith_normal_form_checked(); Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct ArithFalse; impl ArithFalse {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if (1 == 2) { let _ = smith_normal_form_checked(); }\n"
                "        if 0 != 0 { let _ = smith_normal_form_checked(); }\n"
                "        if 1 != 1 { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ClosureGenericRet; impl ClosureGenericRet {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = |_x: i32| -> Result<Vec<i64>, ()> {\n"
                "            let _ = smith_normal_form_checked();\n"
                "            Ok(Vec::new())\n"
                "        };\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ClosureTurbofish; impl ClosureTurbofish {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = || foo::<Vec<i32>, Result<i64, ()>>(smith_normal_form_checked());\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct RealThenLive; impl RealThenLive {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if true { let _ = smith_normal_form_checked(); Vec::new() } else { Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct RealElseLive; impl RealElseLive {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if false { Vec::new() } else { let _ = smith_normal_form_checked(); Vec::new() }\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )

            # 2. Gap 4: generalized #[cfg_attr(...)] test predicate vs non-test attr
            (phys_dir / "cfg_attr_r5.rs").write_text(
                "#[cfg_attr(all( ), cfg(test))]\n"
                "pub struct Rational { pub n: i64 }\n"
                "#[cfg_attr(all(unix, test), cfg(test))]\n"
                "pub struct ExactRat { pub n: i64 }\n"
                "#[cfg_attr(all(unix, test), allow(dead_code))]\n"
                "pub struct BasicMatrix { pub rows: usize }\n",
                encoding="utf-8",
            )
            dups_prod = harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=False)
            snf_r5_lines = {h.line_no for h in dups_prod if h.file_rel.endswith("snf_r5.rs")}
            self.assertEqual(snf_r5_lines, {3, 8, 19, 24, 32, 41})
            cfg_prod = {h.symbol_or_token for h in dups_prod if h.file_rel.endswith("cfg_attr_r5.rs")}
            self.assertEqual(cfg_prod, {"struct ExactRat", "struct BasicMatrix"})
            dups_all = harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=True)
            cfg_all = {h.symbol_or_token for h in dups_all if h.file_rel.endswith("cfg_attr_r5.rs")}
            self.assertEqual(cfg_all, {"struct Rational", "struct ExactRat", "struct BasicMatrix"})

            # 3. Gap 2: [...] and {...} macro delimiters in include! / concat! / env!
            (rust_root / "math/combinatorics/bracket_inc.rs").write_text(
                'include!["../number_theory/lib.rs"];\n'
                'include!{"../number_theory/lib.rs"}\n'
                'include!(concat!["../number_theory/", "lib.rs"]);\n'
                'include!{concat!{"../number_theory/", "lib.rs"}}\n'
                'include![concat![env!["CARGO_MANIFEST_DIR"], "/../number_theory/lib.rs"]];\n'
                'include![env!["OUT_DIR"]];\n'
                'include!{env!{"OUT_DIR"}}\n'
                'include![concat![env!["OUT_DIR"], "/gen.rs"]];\n'
                'include!{concat!{option_env!{"OUT_DIR"}, "/gen.rs"}}\n',
                encoding="utf-8",
            )
            br_hits = [
                h
                for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("bracket_inc.rs")
            ]
            self.assertEqual([h.line_no for h in br_hits], [1, 2, 3, 4, 5])

            # 4. Gap 3: 5 consumer AST & gates.toml precision fixes
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            for valid_p in (
                (
                    'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                    'FILES = [p for s in ("math", "n6_cover") for p in (MUB_ROOT / s).rglob("*.rs")]\n'
                    "def run():\n    return FILES\n"
                ),
                (
                    'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                    "def run():\n"
                    "    out = []\n"
                    '    for s, _tag in [("math", 1), ("n6_cover", 2)]:\n'
                    "        out.append(MUB_ROOT / s)\n"
                    "    return out\n"
                ),
            ):
                parity_py.write_text(valid_p, encoding="utf-8")
                self.assertTrue(harness._check_dual_home_parity_consumer(repo_root).valid, msg=valid_p)

            for bad_p in (
                (
                    'USED, FAKE_M, FAKE_N = 1, ROOT / "code/rust/math/mub/math", ROOT / "code/rust/math/mub/n6_cover"\n'
                    "def run():\n    return USED\n"
                ),
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "import os\n"
                    "def walk_all():\n"
                    "    os.walk(top=COVER)\n"
                    "    return (MATH_DIR, N6_DIR)\n"
                ),
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "import os\n"
                    "def walk_pos():\n"
                    "    os.walk(COVER)\n"
                    "    return (MATH_DIR, N6_DIR)\n"
                ),
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "def walk_path_method():\n"
                    "    return (list(COVER.walk()), MATH_DIR, N6_DIR)\n"
                ),
                (
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "import os\n"
                    "def scan_all():\n"
                    "    return (list(os.scandir(path=COVER)), MATH_DIR, N6_DIR)\n"
                ),
            ):
                parity_py.write_text(bad_p, encoding="utf-8")
                self.assertFalse(harness._check_dual_home_parity_consumer(repo_root).valid, msg=bad_p)

            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            adapter_py.write_text(
                "class SubprocessRustGateAdapter:\n"
                '    MANIFEST_REL = "code/rust/Cargo.toml"\n'
                '    CRATE = "checks_" + "g03"\n'
                '    BIN = "dag_v2_gate"\n'
                "    def _build_command(self):\n"
                "        return [\n"
                '            "cargo",\n'
                '            "--manifest-path",\n'
                "            str(self._repo_root / self.MANIFEST_REL),\n"
                '            "-p",\n'
                "            self.CRATE,\n"
                '            "--bin",\n'
                "            self.BIN,\n"
                "        ]\n",
                encoding="utf-8",
            )
            self.assertTrue(harness._check_rust_gate_adapter_consumer(repo_root).valid)

            for bad_ad in (
                (
                    "class SubprocessRustGateAdapter:\n"
                    '    MANIFEST_REL = "code/rust/Cargo.toml"\n'
                    '    CRATE = "checks_g03"\n'
                    '    BIN = "dag_v2_gate"\n'
                    "    def _build_command(self):\n"
                    '        return ["cargo"]\n'
                ),
                (
                    "class Adapter:\n"
                    "    def cmd(self):\n"
                    '        ok = self._repo_root / "code" / "rust" / "Cargo.toml"\n'
                    '        bad = self._repo_root / "code" / "rust" / ("s" + "rc") / "Cargo.toml"\n'
                    '        return [str(ok), str(bad), "checks_g03", "dag_v2_gate"]\n'
                ),
            ):
                adapter_py.write_text(bad_ad, encoding="utf-8")
                self.assertFalse(harness._check_rust_gate_adapter_consumer(repo_root).valid, msg=bad_ad)

            gates_toml = repo_root / "anomalon/omega_engine/operations/operations/cicd/gates.toml"
            gates_toml.write_text(
                '[[gate]]\nid = "eq_stale"\ndisposition = "REQUIRED"\n'
                'run = ["cargo", "test", "--offline", "--manifest-path=code/rust/src/ravera_dfm/Cargo.toml"]\n'
                'paths = ["code/rust/**"]\n',
                encoding="utf-8",
            )
            self.assertFalse(harness._check_gates_toml_consumer(repo_root).valid)

            # 5. Gap 5 + fixtures polish: zero ast.Assert in non-test code, [lints] # comment, gated_execution [[bin]]
            for py_name in ("__init__.py", "harness.py", "fixtures.py", "run_e2e.py"):
                tree = ast.parse((_SUITE_DIR / py_name).read_text(encoding="utf-8"), filename=py_name)
                asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(asserts, [], msg=f"{py_name} has runtime assert statements: {asserts}")

            comb_mf = rust_root / "math/combinatorics/Cargo.toml"
            comb_mf.write_text(
                '[package]\nname = "engine_combinatorics"\nversion = "0.1.0"\nedition = "2021"\n\n'
                "[dependencies.engine_kernel]\nworkspace = true\n\n"
                "[lints] # trailing comment\nworkspace = true\n",
                encoding="utf-8",
            )
            fixtures.inject_f03_missing_workspace_lints(repo_root, "math/combinatorics")
            comb_after = comb_mf.read_text(encoding="utf-8")
            self.assertIn("[dependencies.engine_kernel]\nworkspace = true", comb_after)
            self.assertNotIn("[lints]", comb_after)

            g07_doc = tomllib.loads((rust_root / "checks/checks_g07/Cargo.toml").read_text(encoding="utf-8"))
            g07_bins = {b["name"] for b in g07_doc.get("bin", []) if isinstance(b, dict)}
            self.assertEqual(g07_bins, {"select_checks", "gated_execution"})

    def test_self_25_r6_spec_alignment_and_adversarial_scanners(self) -> None:
        # 1. Simulated post-M2 compliant repo keeping ALL 151 pure-math math/information_theory files,
        #    core/policy/trichotomy.rs DTO only + compute/functional/trichotomy.rs, and q_continuum.rs DTOs -> 0 hits
        real_root = harness.discover_repo_root(_SUITE_DIR)
        inv_text = (real_root / "code/rust/rust_file_inventory.md").read_text(encoding="utf-8")
        info_stay_paths: list[str] = []
        for ln in inv_text.splitlines():
            if ln.startswith("| math/information_theory/"):
                parts = [p.strip() for p in ln.strip("|").split("|")]
                if len(parts) == 9 and parts[6] == "stay":
                    info_stay_paths.append(parts[0])
        self.assertEqual(len(info_stay_paths), 151)

        with tempfile.TemporaryDirectory(prefix="omega_self25_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"

            for rel_rs in info_stay_paths:
                dest = rust_root / rel_rs
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text("pub fn pure_info_math() -> u64 { 1 }\n", encoding="utf-8")
            (rust_root / "core/types/q_continuum.rs").write_text(
                "pub enum TerminalStatus { Speculative, Supported }\n",
                encoding="utf-8",
            )
            (rust_root / "core/policy").mkdir(parents=True, exist_ok=True)
            (rust_root / "core/policy/trichotomy.rs").write_text(
                "pub enum ObstructionDiagnosticClass { ExactRepair }\n"
                "#[cfg(test)]\nmod tests { fn classify_exact() {} }\n",
                encoding="utf-8",
            )
            (rust_root / "compute/functional/trichotomy.rs").write_text(
                "pub fn classify_exact() -> bool { true }\n",
                encoding="utf-8",
            )
            self.assertEqual(harness.scan_twin_crates_and_misplaced_domains(rust_root), [])

            # Leaving only the second witness function in q_continuum.rs still triggers 1 hit
            (rust_root / "core/types/q_continuum.rs").write_text(
                "pub enum TerminalStatus { Speculative }\n"
                "pub fn holonomy_ladder_descent_ledger() -> bool { false }\n",
                encoding="utf-8",
            )
            q_hits = [
                h for h in harness.scan_twin_crates_and_misplaced_domains(rust_root)
                if h.file_rel == "core/types/q_continuum.rs"
            ]
            self.assertEqual(len(q_hits), 1)
            self.assertEqual(q_hits[0].symbol_or_token, "fn holonomy_ladder_descent_ledger")

        # 2. Round 6 SNF adversarial bypasses + bitwise-OR & type-annotation negative controls
        with tempfile.TemporaryDirectory(prefix="omega_self25_snf_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            (phys_dir / "snf_r6.rs").write_text(
                "use linear_algebra::smith_normal_form::{self, smith_normal_form_checked};\n"
                "pub struct RefClosure; impl RefClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = &|| smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct RefMutClosure; impl RefMutClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = &mut || smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct SpacedTurbo; impl SpacedTurbo {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = || foo:: <i32, i64>(smith_normal_form_checked());\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct UfcsClosure; impl UfcsClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = || <S as Tr<i32, i64>>::call(smith_normal_form_checked());\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadMacro; impl DeadMacro {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        #[allow(unused_macros)]\n"
                "        macro_rules! _u { () => { let _ = smith_normal_form_checked(); }; }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ParamShadow; impl ParamShadow {\n"
                "    pub fn invariant_factors(&self, smith_normal_form_checked: fn() -> Vec<i64>) -> Vec<i64> {\n"
                "        smith_normal_form_checked()\n"
                "    }\n"
                "}\n"
                "pub struct InnerUseShadow; impl InnerUseShadow {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        use crate::fake::smith_normal_form_checked;\n"
                "        smith_normal_form_checked()\n"
                "    }\n"
                "}\n"
                "pub struct InnerModShadow; impl InnerModShadow {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        use crate::fake::smith_normal_form;\n"
                "        smith_normal_form::smith_normal_form_checked()\n"
                "    }\n"
                "}\n"
                "pub struct DeadBraceIf; impl DeadBraceIf {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if { false } { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadNotParenIf; impl DeadNotParenIf {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if ! (true) { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadNotBraceIf; impl DeadNotBraceIf {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if ! { true } { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct BitOrValid; impl BitOrValid {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _b = 1 | smith_normal_form_checked().is_ok() as i32 | 2;\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct TypeAnnotValid; impl TypeAnnotValid {\n"
                "    pub fn invariant_factors(&self, _cfg: &smith_normal_form_checked::Cfg) -> Vec<i64> {\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct InnerLaValid; impl InnerLaValid {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "        smith_normal_form_checked()\n"
                "    }\n"
                "}\n"
                "pub struct CmpClosureValid; impl CmpClosureValid {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        foo(|| a < b, smith_normal_form_checked())\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            nf_dir = rust_root / "checks/normal_forms/tests"
            nf_dir.mkdir(parents=True, exist_ok=True)
            (nf_dir / "spoof_r6.rs").write_text(
                "fn snf() -> Value {\n"
                "    let _f = &|| compute_smith_normal_form();\n"
                "    Value::Null\n"
                "}\n"
                "mod m2 {\n"
                "    fn snf() -> Value {\n"
                "        use fake::compute_smith_normal_form;\n"
                "        compute_smith_normal_form()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            snf_dups = harness.scan_canonical_primitive_duplicates(rust_root)
            snf_r6_lines = {h.line_no for h in snf_dups if h.file_rel.endswith("snf_r6.rs")}
            self.assertEqual(snf_r6_lines, {3, 9, 15, 21, 27, 34, 39, 45, 51, 57, 63})
            spoof_r6_lines = {h.line_no for h in snf_dups if h.file_rel.endswith("spoof_r6.rs")}
            self.assertEqual(spoof_r6_lines, {1, 6})

        # 3. Round 6 consumer AST, glob.glob, Starred unpack, AugAssign, Attribute reads, and gates.toml
        with tempfile.TemporaryDirectory(prefix="omega_self25_cons_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            for valid_p in (
                (
                    'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                    'MATH_FILES = list((MUB_ROOT / "math" / "src").rglob("*.rs"))\n'
                    'COVER_FILES = list((MUB_ROOT / "n6_cover" / "src").rglob("*.rs"))\n'
                    "def run(): return (MATH_FILES, COVER_FILES)\n"
                ),
                (
                    'MATH_DIR = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR /= "math"\n'
                    'COVER_DIR = ROOT / "code/rust/math/mub"\n'
                    'COVER_DIR /= "n6_cover"\n'
                    "def run(): return (MATH_DIR, COVER_DIR)\n"
                ),
                (
                    "class ParityChecker:\n"
                    "    def __init__(self, root):\n"
                    '        self.math_dir = root / "code/rust/math/mub/math"\n'
                    '        self.cover_dir = root / "code/rust/math/mub/n6_cover"\n'
                    "    def run(self):\n"
                    "        return (self.math_dir, self.cover_dir)\n"
                ),
                (
                    "import glob\n"
                    'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
                    'A = glob.glob(str((MUB_ROOT / "math" / "src") / "*.rs"))\n'
                    'B = MUB_ROOT / "n6_cover" / "src"\n'
                ),
            ):
                parity_py.write_text(valid_p, encoding="utf-8")
                self.assertTrue(harness._check_dual_home_parity_consumer(repo_root).valid, msg=valid_p)

            for bad_p in (
                (
                    "class S:\n"
                    "    def dead(self):\n"
                    '        self.m = ROOT / "code/rust/math/mub/math"\n'
                    '        self.n = ROOT / "code/rust/math/mub/n6_cover"\n'
                    "def run(): return 1\n"
                ),
                (
                    "import glob\n"
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "def run():\n"
                    '    return (glob.glob(str(COVER / "**/*.rs")), MATH_DIR, N6_DIR)\n'
                ),
                (
                    'USED, *FAKE = 1, ROOT / "code/rust/math/mub/math", ROOT / "code/rust/math/mub/n6_cover"\n'
                    "def run(): return USED\n"
                ),
            ):
                parity_py.write_text(bad_p, encoding="utf-8")
                self.assertFalse(harness._check_dual_home_parity_consumer(repo_root).valid, msg=bad_p)

            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            for bad_ad in (
                (
                    "class Adapter:\n"
                    "    def cmd(self):\n"
                    '        ok = self._repo_root / "code" / "rust" / "Cargo.toml"\n'
                    '        bad = "code/rust/sr"\n'
                    '        bad += "c/Cargo.toml"\n'
                    '        return [str(ok), str(bad), "checks_g03", "dag_v2_gate"]\n'
                ),
                (
                    "class Adapter:\n"
                    "    def dead(self):\n"
                    '        self._mf = "code/rust/Cargo.toml"\n'
                    '        self._c = "checks_g03"\n'
                    '        self._b = "dag_v2_gate"\n'
                    "    def cmd(self): return []\n"
                ),
            ):
                adapter_py.write_text(bad_ad, encoding="utf-8")
                self.assertFalse(harness._check_rust_gate_adapter_consumer(repo_root).valid, msg=bad_ad)

            gates_toml = repo_root / "anomalon/omega_engine/operations/operations/cicd/gates.toml"
            for bad_gates_toml in (
                (
                    '[[gate]]\nid = "str_run_only"\ndisposition = "REQUIRED"\n'
                    'run = "cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dot_slash_stale_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["./code/rust/src/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dot_slash_missing_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["./code/rust/nonexistent/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dbl_slash_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["code//rust/src/**"]\n'
                ),
                (
                    '[[gate]]\nid = "sh_c_stale"\ndisposition = "REQUIRED"\n'
                    'run = "sh -c \'cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml\'"\n'
                    'paths = ["code/rust/**"]\n'
                ),
            ):
                gates_toml.write_text(bad_gates_toml, encoding="utf-8")
                self.assertFalse(harness._check_gates_toml_consumer(repo_root).valid, msg=bad_gates_toml)

            stale_src_mf = repo_root / "code/rust/src/ravera_dfm/Cargo.toml"
            stale_src_mf.parent.mkdir(parents=True, exist_ok=True)
            stale_src_mf.write_text('[package]\nname = "stale_src"\nversion = "0.1.0"\n', encoding="utf-8")
            try:
                gates_toml.write_text(
                    '[[gate]]\nid = "dot_slash_src_manifest_on_disk"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "test", "--manifest-path", "./code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n',
                    encoding="utf-8",
                )
                self.assertFalse(harness._check_gates_toml_consumer(repo_root).valid)
            finally:
                stale_src_mf.unlink()
                stale_src_mf.parent.rmdir()
                stale_src_mf.parent.parent.rmdir()

            gates_toml.write_text(
                '[[gate]]\nid = "dot_slash_valid"\ndisposition = "REQUIRED"\n'
                'run = "cargo check --offline --manifest-path ./code/rust/Cargo.toml"\n'
                'paths = ["./code/rust/**"]\n',
                encoding="utf-8",
            )
            self.assertTrue(harness._check_gates_toml_consumer(repo_root).valid)

        # 4. concat! non-leading env!, 3-valued cfg/cfg_attr, and pub union MubUnion
        with tempfile.TemporaryDirectory(prefix="omega_self25_cfg_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            (rust_root / "math/combinatorics/concat_r6.rs").write_text(
                'include!(concat!("", env!("OUT_DIR"), "/gen.rs"));\n'
                'include!(concat!("", ::std::option_env!("OUT_DIR"), "/gen.rs"));\n'
                'include!(concat!("", env!("CARGO_MANIFEST_DIR"), "/../number_theory/lib.rs"));\n',
                encoding="utf-8",
            )
            esc_hits = [
                h for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("concat_r6.rs")
            ]
            self.assertEqual([h.line_no for h in esc_hits], [3])
            self.assertEqual(esc_hits[0].category, "include_escape")

            (phys_dir / "cfg_r6.rs").write_text(
                "#[cfg(not(not(test)))]\npub struct Rational { pub n: i64 }\n"
                "#[cfg(all(unix, test))]\npub struct ExactRat { pub n: i64 }\n"
                "#[cfg(any(test, test))]\npub struct Interval { pub lo: i64 }\n"
                "#[cfg(any())]\npub struct Cyc12 { pub coeffs: [i64; 4] }\n"
                "#[cfg_attr(any(all(), unix), cfg(test))]\npub struct GaussianRat { pub re: i64 }\n"
                "#[cfg_attr(not(any()), cfg(test))]\npub struct EisensteinRat { pub a: i64 }\n"
                "#[cfg(any(test, unix))]\npub struct BasicMatrix { pub rows: usize }\n"
                "#[cfg(not(test))]\npub struct ExactMatrix { pub rows: usize }\n"
                "#[cfg_attr(all(unix, test), cfg(test))]\npub struct F2Matrix { pub rows: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "cfg_path_test_only.rs").write_text(
                "pub struct SimplicialComplex { pub dim: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "cfg_path_prod_only.rs").write_text(
                "pub struct ChainComplex { pub rank: usize }\n",
                encoding="utf-8",
            )
            lib_rs = phys_dir / "lib.rs"
            lib_rs.write_text(
                lib_rs.read_text(encoding="utf-8")
                + '\n#[cfg_attr(all(unix, test), path = "cfg_path_test_only.rs")]\nmod tp;\n'
                + '#[cfg_attr(any(test, unix), path = "cfg_path_prod_only.rs")]\nmod pp;\n',
                encoding="utf-8",
            )
            prod_dups = {
                (h.file_rel, h.symbol_or_token)
                for h in harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=False)
            }
            self.assertEqual(
                prod_dups,
                {
                    ("sciences/physics/quantum_physics/cfg_r6.rs", "struct BasicMatrix"),
                    ("sciences/physics/quantum_physics/cfg_r6.rs", "struct ExactMatrix"),
                    ("sciences/physics/quantum_physics/cfg_r6.rs", "struct F2Matrix"),
                    ("sciences/physics/quantum_physics/cfg_path_prod_only.rs", "struct ChainComplex"),
                },
            )
            all_dups = {
                h.symbol_or_token
                for h in harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=True)
                if h.file_rel.endswith("cfg_r6.rs")
            }
            self.assertEqual(
                all_dups,
                {
                    "struct Rational",
                    "struct ExactRat",
                    "struct Interval",
                    "struct Cyc12",
                    "struct GaussianRat",
                    "struct EisensteinRat",
                    "struct BasicMatrix",
                    "struct ExactMatrix",
                    "struct F2Matrix",
                },
            )

            (phys_dir / "union_decl.rs").write_text(
                "pub union MubUnion { pub a: u64, pub b: i64 }\n",
                encoding="utf-8",
            )
            mub_hits = {
                (h.file_rel, h.symbol_or_token)
                for h in harness.scan_mub_containment(repo_root, strict_subcrate_layout=True)
                if h.file_rel.endswith("union_decl.rs")
            }
            self.assertEqual(mub_hits, {("sciences/physics/quantum_physics/union_decl.rs", "MubUnion")})

    def test_self_26_r7_snf_consumer_concat_cfg_and_clippy_fixes(self) -> None:
        # 1. Round 7 SNF bypasses + valid wrapper false-positive guards
        with tempfile.TemporaryDirectory(prefix="omega_self26_snf_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            (phys_dir / "snf_r7.rs").write_text(
                "use linear_algebra::smith_normal_form::*;\n"
                "use linear_algebra::smith_normal_form::smith_normal_form_checked as mod_helper;\n"
                "pub fn real_user() {\n"
                "    use linear_algebra::smith_normal_form::smith_normal_form_checked as helper;\n"
                "    let _ = helper();\n"
                "}\n"
                "fn helper() -> Vec<i64> { Vec::new() }\n"
                "pub struct StructParam; impl StructParam {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = |S { x: _, a: _ }: S| smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LabelBreak; impl LabelBreak {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _f = 'blk: { break 'blk || smith_normal_form_checked(); };\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct RangeToClosure; impl RangeToClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _r = ..|| smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct DeadElseIfLet; impl DeadElseIfLet {\n"
                "    pub fn invariant_factors(&self, s: S) -> Vec<i64> {\n"
                "        if true { Vec::new() } else if let S { a: 0, .. } = s {\n"
                "            let _ = smith_normal_form_checked(); Vec::new()\n"
                "        } else { Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct DeadConstFold; impl DeadConstFold {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if false || false { let _ = smith_normal_form_checked(); }\n"
                "        if true && false { let _ = smith_normal_form_checked(); }\n"
                "        if 1 > 2 { let _ = smith_normal_form_checked(); }\n"
                "        if const { false } { let _ = smith_normal_form_checked(); }\n"
                "        if unsafe { false } { let _ = smith_normal_form_checked(); }\n"
                "        if true || smith_normal_form_checked().is_ok() { Vec::new() } else { Vec::new() }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct RhsFalse; impl RhsFalse {\n"
                "    pub fn invariant_factors(&self, flag: bool) -> Vec<i64> {\n"
                "        if flag && false { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LetStructShadow; impl LetStructShadow {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let Wrap { f: smith_normal_form_checked, .. } = make_wrap();\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct MatchArmShadow; impl MatchArmShadow {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        match Some(dummy_ok) {\n"
                "            Some(smith_normal_form_checked) => { let _ = smith_normal_form_checked(); }\n"
                "            None => {}\n"
                "        }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct SiblingModFn; impl SiblingModFn {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        helper()\n"
                "    }\n"
                "}\n"
                "pub struct NestedShadow; impl NestedShadow {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        fn mod_helper() -> Vec<i64> { Vec::new() }\n"
                "        mod_helper()\n"
                "    }\n"
                "}\n"
                "pub struct InnerGlobFake; impl InnerGlobFake {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        use fake::*;\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ValidPrefixIdent; impl ValidPrefixIdent {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let use_smith_normal_form_checked = true;\n"
                "        if use_smith_normal_form_checked { let _ = smith_normal_form_checked(); }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ValidTypeAnnot; impl ValidTypeAnnot {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _tag: Option<linear_algebra::Tag> = None;\n"
                "        let _ = linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ValidMatchOrStruct; impl ValidMatchOrStruct {\n"
                "    pub fn invariant_factors(&self, e: E) -> Vec<i64> {\n"
                "        match e {\n"
                "            | E::A { a: 0 } | E::B { b: 1 } => { let _ = smith_normal_form_checked(); Vec::new() }\n"
                "            _ => Vec::new(),\n"
                "        }\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            nf_dir = rust_root / "checks/normal_forms/tests"
            nf_dir.mkdir(parents=True, exist_ok=True)
            (nf_dir / "snf_r7_tests.rs").write_text(
                "fn snf() -> Value {\n"
                "    let _f = |S { x: _ }: S| compute_smith_normal_form();\n"
                "    Value::Null\n"
                "}\n"
                "mod m_glob {\n"
                "    fn snf() -> Value {\n"
                "        use fake::*;\n"
                "        compute_smith_normal_form()\n"
                "    }\n"
                "}\n"
                "mod m_let_struct {\n"
                "    fn snf() -> Value {\n"
                "        let Wrap { f: compute_smith_normal_form, .. } = make_wrap();\n"
                "        compute_smith_normal_form()\n"
                "    }\n"
                "}\n"
                "mod m_valid {\n"
                "    fn snf() -> Value {\n"
                "        let use_compute_smith_normal_form = true;\n"
                "        if use_compute_smith_normal_form { compute_smith_normal_form() } else { Value::Null }\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            dups = harness.scan_canonical_primitive_duplicates(rust_root)
            snf_r7_lines = {h.line_no for h in dups if h.file_rel.endswith("snf_r7.rs")}
            self.assertEqual(snf_r7_lines, {9, 15, 21, 27, 34, 45, 51, 58, 67, 72, 78})
            nf_r7_lines = {h.line_no for h in dups if h.file_rel.endswith("snf_r7_tests.rs")}
            self.assertEqual(nf_r7_lines, {1, 6, 12})

        # 2. Cross-method self.* propagation, private read attrs, non-poisoning, os.fspath, and gates.toml
        with tempfile.TemporaryDirectory(prefix="omega_self26_cons_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            for valid_p in (
                (
                    "class ParityChecker:\n"
                    "    def run(self):\n"
                    '        return (self.mub_root / "math", self.mub_root / "n6_cover")\n'
                    "    def __init__(self, root):\n"
                    '        self.mub_root = root / "code/rust/math/mub"\n'
                ),
                (
                    "class ParityChecker:\n"
                    "    def __init__(self, root):\n"
                    '        self.m = root / "code/rust/math/mub"\n'
                    '        self.n = root / "code/rust/math/mub/n6_cover"\n'
                    "    def step(self):\n"
                    '        self.m /= "math"\n'
                    "    def run(self):\n"
                    "        return (self.m, self.n)\n"
                ),
                (
                    "class ParityChecker:\n"
                    "    def __init__(self, root):\n"
                    '        self._math_dir = root / "code/rust/math/mub/math"\n'
                    '        self._cover_dir = root / "code/rust/math/mub/n6_cover"\n'
                    "    def run(self):\n"
                    '        return (list(self._math_dir.rglob("*.rs")), list(self._cover_dir.rglob("*.rs")))\n'
                ),
            ):
                parity_py.write_text(valid_p, encoding="utf-8")
                self.assertTrue(harness._check_dual_home_parity_consumer(repo_root).valid, msg=valid_p)

            for bad_p in (
                (
                    "import os\n"
                    "class Parity:\n"
                    "    def __init__(self, root):\n"
                    '        self.cover = root / "code/rust/math/mub"\n'
                    '        self.math_dir = root / "code/rust/math/mub/math"\n'
                    '        self.n6_dir = root / "code/rust/math/mub/n6_cover"\n'
                    "    def run(self):\n"
                    "        for _dp, _, _ in os.walk(self.cover):\n"
                    "            pass\n"
                    "        return (self.math_dir, self.n6_dir)\n"
                ),
                (
                    "class DeadHolder:\n"
                    "    def dead(self):\n"
                    '        self.m = ROOT / "code/rust/math/mub/math"\n'
                    '        self.n = ROOT / "code/rust/math/mub/n6_cover"\n'
                    "class Other:\n"
                    "    def read(self, obj):\n"
                    "        return (obj.m, obj.n)\n"
                    "UNUSED = helper.m\n"
                ),
                (
                    "import os\n"
                    'COVER = ROOT / "code/rust/math/mub"\n'
                    'MATH_DIR, N6_DIR = COVER / "math", COVER / "n6_cover"\n'
                    "def run():\n"
                    "    list(os.walk(os.fspath(COVER)))\n"
                    "    return (MATH_DIR, N6_DIR)\n"
                ),
            ):
                parity_py.write_text(bad_p, encoding="utf-8")
                self.assertFalse(harness._check_dual_home_parity_consumer(repo_root).valid, msg=bad_p)

            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            adapter_py.write_text(
                "class SubprocessRustGateAdapter:\n"
                "    def __init__(self, repo_root):\n"
                "        self._repo_root = repo_root\n"
                '        self._rust_root = repo_root / "code" / "rust"\n'
                '        self._crate = "checks_g03"\n'
                '        self._bin = "dag_v2_gate"\n'
                "    def _build_command(self):\n"
                "        return [\n"
                '            "cargo",\n'
                '            "--manifest-path",\n'
                '            str(self._rust_root / "Cargo.toml"),\n'
                '            "-p",\n'
                "            self._crate,\n"
                '            "--bin",\n'
                "            self._bin,\n"
                "        ]\n",
                encoding="utf-8",
            )
            self.assertTrue(harness._check_rust_gate_adapter_consumer(repo_root).valid)

            adapter_py.write_text(
                "class DeadAdapter:\n"
                "    def dead(self):\n"
                '        self.mf = "code/rust/Cargo.toml"\n'
                '        self.c = "checks_g03"\n'
                '        self.b = "dag_v2_gate"\n'
                "class Other:\n"
                "    def read(self, obj):\n"
                "        return (obj.mf, obj.c, obj.b)\n",
                encoding="utf-8",
            )
            self.assertFalse(harness._check_rust_gate_adapter_consumer(repo_root).valid)

            gates_toml = repo_root / "anomalon/omega_engine/operations/operations/cicd/gates.toml"
            for bad_g in (
                (
                    '[[gate]]\nid = "bash_lc"\ndisposition = "REQUIRED"\n'
                    'run = ["bash", "-euo", "pipefail", "-lc", '
                    '"echo ok && cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dotdot_escape_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["code/rust/math/../../outside/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dotdot_repo_escape_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["code/rust/math/../../../outside/**"]\n'
                ),
                (
                    '[[gate]]\nid = "dotdot_src_path"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["atlas/../code/rust/src/**"]\n'
                ),
            ):
                gates_toml.write_text(bad_g, encoding="utf-8")
                self.assertFalse(harness._check_gates_toml_consumer(repo_root).valid, msg=bad_g)

        # 3. Recursive concat!, Rust bool literal cfg(false)/cfg(true), nested cfg_attr, and clippy clean controls
        with tempfile.TemporaryDirectory(prefix="omega_self26_cfg_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            (rust_root / "math/combinatorics/gen_1.rs").write_text("pub fn g1() -> i32 { 1 }\n", encoding="utf-8")
            (rust_root / "math/combinatorics/concat_r7.rs").write_text(
                'include!(concat!("gen_", 1, ".rs"));\n'
                'include!(concat!(concat!("", env!("OUT_DIR")), "/gen.rs"));\n'
                'include!(concat!("gen_", unknown_macro!(), ".rs"));\n'
                'include!(concat!(concat!("", env!("CARGO_MANIFEST_DIR")), "/../number_theory/lib.rs"));\n'
                'include!(concat!("../number_theory/missing_", 1, ".rs"));\n'
                'include!(concat!("../number_theory/missing_", 1.5, ".rs"));\n'
                'include!(concat!("../number_theory/missing_", true, ".rs"));\n',
                encoding="utf-8",
            )
            esc_r7 = [
                h for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("concat_r7.rs")
            ]
            self.assertEqual([h.line_no for h in esc_r7], [4, 5, 6, 7])
            self.assertEqual(
                [(h.category, h.symbol_or_token) for h in esc_r7],
                [
                    ("include_escape", "../number_theory/lib.rs"),
                    ("include_escape_missing_target", "../number_theory/missing_1.rs"),
                    ("include_escape_missing_target", "../number_theory/missing_1.5.rs"),
                    ("include_escape_missing_target", "../number_theory/missing_true.rs"),
                ],
            )

            (phys_dir / "cfg_r7.rs").write_text(
                "#[cfg(false)]\npub struct Rational { pub n: i64 }\n"
                "#[cfg(any(false, test))]\npub struct ExactRat { pub n: i64 }\n"
                "#[cfg_attr(true, cfg(test))]\npub struct Interval { pub lo: i64 }\n"
                "#[cfg_attr(not(false), cfg(test))]\npub struct Cyc12 { pub coeffs: [i64; 4] }\n"
                "#[cfg_attr(false, cfg(test))]\npub struct BasicMatrix { pub rows: usize }\n",
                encoding="utf-8",
            )
            (phys_dir / "test_only_nested.rs").write_text(
                "pub struct Rational { pub n: i64 }\n",
                encoding="utf-8",
            )
            (phys_dir / "m.rs").write_text("pub fn normal_m() {}\n", encoding="utf-8")
            lib_rs = phys_dir / "lib.rs"
            lib_rs.write_text(
                lib_rs.read_text(encoding="utf-8")
                + '\n#[cfg_attr(all(), cfg_attr(test, path = "test_only_nested.rs"))]\n'
                + '#[cfg_attr(false, path = "missing_never_loaded.rs")]\n'
                + "mod m;\n",
                encoding="utf-8",
            )
            self.assertEqual(
                [
                    h for h in harness.find_path_and_include_escapes(rust_root)
                    if "missing_never_loaded" in h.symbol_or_token
                ],
                [],
            )
            prod_r7 = {
                (h.file_rel, h.symbol_or_token)
                for h in harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=False)
                if h.file_rel in {
                    "sciences/physics/quantum_physics/cfg_r7.rs",
                    "sciences/physics/quantum_physics/test_only_nested.rs",
                }
            }
            self.assertEqual(
                prod_r7,
                {("sciences/physics/quantum_physics/cfg_r7.rs", "struct BasicMatrix")},
            )
            all_r7 = {
                (h.file_rel, h.symbol_or_token)
                for h in harness.scan_canonical_primitive_duplicates(rust_root, include_cfg_test=True)
                if h.file_rel in {
                    "sciences/physics/quantum_physics/cfg_r7.rs",
                    "sciences/physics/quantum_physics/test_only_nested.rs",
                }
            }
            self.assertEqual(
                all_r7,
                {
                    ("sciences/physics/quantum_physics/cfg_r7.rs", "struct Rational"),
                    ("sciences/physics/quantum_physics/cfg_r7.rs", "struct ExactRat"),
                    ("sciences/physics/quantum_physics/cfg_r7.rs", "struct Interval"),
                    ("sciences/physics/quantum_physics/cfg_r7.rs", "struct Cyc12"),
                    ("sciences/physics/quantum_physics/cfg_r7.rs", "struct BasicMatrix"),
                    ("sciences/physics/quantum_physics/test_only_nested.rs", "struct Rational"),
                },
            )

            # Benign inject_f09_private_primitive controls pass clippy -D warnings cleanly
            with tempfile.TemporaryDirectory(prefix="omega_self26_clippy_") as clip_tmp:
                clip_repo = fixtures.build_clean_target_repo(Path(clip_tmp), generate_lockfile=True)
                fixtures.inject_f09_private_primitive(clip_repo, "Rational", in_comment=True)
                fixtures.inject_f09_private_primitive(clip_repo, "ExactRat", in_string=True)
                fixtures.inject_f09_private_primitive(clip_repo, "Interval", in_cfg_test=True)
                self.assertEqual(
                    harness.scan_canonical_primitive_duplicates(clip_repo / "code/rust", include_cfg_test=False),
                    [],
                )
                clip_res = harness.run_cargo_cmd(
                    clip_repo / "code/rust",
                    ["clippy", "-p", "engine_quantum_physics", "--all-targets", "--", "-D", "warnings"],
                    locked=True,
                )
                self.assertEqual(clip_res.returncode, 0, msg=clip_res.stdout + clip_res.stderr)

    def test_self_27_r8_closure_regressions_and_new_bypasses(self) -> None:
        # 1. SNF Group A: monotonicity, embedded if, paren true||, local/top shadows, closures, and valid let
        with tempfile.TemporaryDirectory(prefix="omega_self27_snf_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            phys_dir = rust_root / "sciences/physics/quantum_physics"

            (phys_dir / "snf_r8.rs").write_text(
                "use linear_algebra::smith_normal_form::*;\n"
                "pub fn dummy_ok() -> Result<Vec<i64>, ()> { Ok(Vec::new()) }\n"
                "pub struct ScOrNestedNoElse; impl ScOrNestedNoElse {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if true || (if true { let _ = smith_normal_form_checked(); false } else { true }) {\n"
                "            Vec::<i64>::new();\n"
                "        }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ScOrNestedThenDead; impl ScOrNestedThenDead {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if true || (if false { 1 } else { 2 } == 1) {\n"
                "            if false { let _ = smith_normal_form_checked(); }\n"
                "        }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ScOrBareIfWithElse; impl ScOrBareIfWithElse {\n"
                "    pub fn invariant_factors(&self, b: bool) -> Vec<i64> {\n"
                "        if true || if b { let _ = smith_normal_form_checked(); true } else { false } {\n"
                "            Vec::new()\n"
                "        } else { Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct ScOrBareIfNoOuterElse; impl ScOrBareIfNoOuterElse {\n"
                "    pub fn invariant_factors(&self, b: bool) -> Vec<i64> {\n"
                "        if true || if b { let _ = smith_normal_form_checked(); true } else { false } {\n"
                "            Vec::<i64>::new();\n"
                "        }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ParenTrueOr; impl ParenTrueOr {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if (true || smith_normal_form_checked().is_ok()) {\n"
                "            Vec::<i64>::new();\n"
                "        }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LiveNestedIfAfterFalse; impl LiveNestedIfAfterFalse {\n"
                "    pub fn invariant_factors(&self, b: bool) -> Vec<i64> {\n"
                "        if false || if b { let _ = smith_normal_form_checked(); true } else { false } {\n"
                "            Vec::new()\n"
                "        } else { Vec::new() }\n"
                "    }\n"
                "}\n"
                "pub struct LocalConst; impl LocalConst {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        const smith_normal_form_checked: fn() -> Result<Vec<i64>, ()> = dummy_ok;\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LocalStatic; impl LocalStatic {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        static smith_normal_form_checked: fn() -> Result<Vec<i64>, ()> = dummy_ok;\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LocalMod; impl LocalMod {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        mod linear_algebra {\n"
                "            pub mod smith_normal_form { pub use fake::smith_normal_form_checked; }\n"
                "        }\n"
                "        let _ = linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ValidConstBlock; impl ValidConstBlock {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = const { 1 + 2 };\n"
                "        let _ = linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct BlockEmptyClosure; impl BlockEmptyClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _c = { {} || smith_normal_form_checked() };\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct AsyncClosure; impl AsyncClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _c = async || smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct AsyncMoveClosure; impl AsyncMoveClosure {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _c = async move || smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct LiveBlockOr; impl LiveBlockOr {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        if { false } || smith_normal_form_checked().is_ok() { return vec![1]; }\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n"
                "pub struct ValidLetShadowResult; impl ValidLetShadowResult {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let smith_normal_form_checked = "
                "linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        smith_normal_form_checked.unwrap_or_default()\n"
                "    }\n"
                "}\n"
                "pub struct FakeLetShadowCall; impl FakeLetShadowCall {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let smith_normal_form_checked = dummy_ok;\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "snf_r8_top_alias.rs").write_text(
                "use fake as linear_algebra;\n"
                "pub struct C; impl C {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "snf_r8_top_mod.rs").write_text(
                "mod linear_algebra { pub mod smith_normal_form { pub use fake::smith_normal_form_checked; } }\n"
                "pub struct C; impl C {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = linear_algebra::smith_normal_form::smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "snf_r8_top_explicit_shadow.rs").write_text(
                "use linear_algebra::smith_normal_form::*;\n"
                "use fake::smith_normal_form_checked;\n"
                "pub struct C; impl C {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "snf_r8_method.rs").write_text(
                "use linear_algebra::smith_normal_form::smith_normal_form_checked;\n"
                "pub struct C; impl C {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = fake::Helper.smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (phys_dir / "snf_r8_top_const.rs").write_text(
                "use linear_algebra::smith_normal_form::*;\n"
                "const smith_normal_form_checked: fn() -> Result<Vec<i64>, ()> = dummy_ok;\n"
                "pub struct C; impl C {\n"
                "    pub fn invariant_factors(&self) -> Vec<i64> {\n"
                "        let _ = smith_normal_form_checked();\n"
                "        Vec::new()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )

            nf_dir = rust_root / "checks/normal_forms/tests"
            nf_dir.mkdir(parents=True, exist_ok=True)
            (nf_dir / "snf_r8_tests.rs").write_text(
                "fn snf() -> Value {\n"
                "    fake_mod::compute_smith_normal_form()\n"
                "}\n"
                "mod m_method {\n"
                "    fn snf() -> Value {\n"
                "        helper.compute_smith_normal_form()\n"
                "    }\n"
                "}\n"
                "mod m_const {\n"
                "    fn snf() -> Value {\n"
                "        const compute_smith_normal_form: fn() -> Value = dummy;\n"
                "        compute_smith_normal_form()\n"
                "    }\n"
                "}\n"
                "mod m_valid_nf {\n"
                "    use normal_forms::domain::tower_forms;\n"
                "    fn snf() -> Value {\n"
                "        tower_forms::compute_smith_normal_form()\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            (nf_dir / "snf_r8_top_shadow_tests.rs").write_text(
                "use normal_forms::domain::tower_forms::*;\n"
                "use fake::compute_smith_normal_form;\n"
                "fn snf() -> Value {\n"
                "    compute_smith_normal_form()\n"
                "}\n",
                encoding="utf-8",
            )

            dups = harness.scan_canonical_primitive_duplicates(rust_root)
            hits_by_file: dict[str, set[int]] = {}
            for h in dups:
                hits_by_file.setdefault(h.file_rel, set()).add(h.line_no)
            self.assertEqual(
                hits_by_file.get("sciences/physics/quantum_physics/snf_r8.rs"),
                {4, 12, 20, 27, 35, 50, 57, 64, 80, 86, 92, 110},
            )
            self.assertEqual(hits_by_file.get("sciences/physics/quantum_physics/snf_r8_top_alias.rs"), {3})
            self.assertEqual(hits_by_file.get("sciences/physics/quantum_physics/snf_r8_top_mod.rs"), {3})
            self.assertEqual(
                hits_by_file.get("sciences/physics/quantum_physics/snf_r8_top_explicit_shadow.rs"), {4}
            )
            self.assertEqual(hits_by_file.get("sciences/physics/quantum_physics/snf_r8_method.rs"), {3})
            self.assertEqual(hits_by_file.get("sciences/physics/quantum_physics/snf_r8_top_const.rs"), {4})
            self.assertEqual(
                hits_by_file.get("checks/normal_forms/tests/snf_r8_tests.rs"), {1, 5, 10}
            )
            self.assertEqual(
                hits_by_file.get("checks/normal_forms/tests/snf_r8_top_shadow_tests.rs"), {3}
            )

        # 2. Group B: gates.toml env flags + */src/**, method ordering, self._setup, @classmethod, inheritance
        with tempfile.TemporaryDirectory(prefix="omega_self27_cons_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            gates_toml = repo_root / "anomalon/omega_engine/operations/operations/cicd/gates.toml"
            for bad_g in (
                (
                    '[[gate]]\nid = "env_u"\ndisposition = "REQUIRED"\n'
                    'run = ["env", "-u", "RUSTFLAGS", "sh", "-c", '
                    '"cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "env_i"\ndisposition = "REQUIRED"\n'
                    'run = ["env", "-i", "PATH=/usr/bin", "sh", "-c", '
                    '"cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "env_unset_eq"\ndisposition = "REQUIRED"\n'
                    'run = ["env", "--unset=RUSTFLAGS", "sh", "-c", '
                    '"cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "env_split"\ndisposition = "REQUIRED"\n'
                    'run = ["env", "-S", "sh -c \'cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml\'"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "timeout_sh"\ndisposition = "REQUIRED"\n'
                    'run = ["timeout", "-k", "5", "30", "sh", "-c", '
                    '"cargo test --manifest-path code/rust/src/ravera_dfm/Cargo.toml"]\n'
                    'paths = ["code/rust/**"]\n'
                ),
                (
                    '[[gate]]\nid = "wild_src_1"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["code/rust/*/src/**"]\n'
                ),
                (
                    '[[gate]]\nid = "wild_src_2"\ndisposition = "REQUIRED"\n'
                    'run = ["cargo", "check", "--offline", "--manifest-path", "code/rust/Cargo.toml"]\n'
                    'paths = ["code/rust/crates/*/src/**"]\n'
                ),
            ):
                gates_toml.write_text(bad_g, encoding="utf-8")
                self.assertFalse(harness._check_gates_toml_consumer(repo_root).valid, msg=bad_g)

            parity_py = repo_root / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
            for valid_p in (
                (
                    "class ParityChecker:\n"
                    "    def __init__(self, root):\n"
                    "        self._setup(root)\n"
                    "    def run(self):\n"
                    '        return (self.mub_root / "math", self.mub_root / "n6_cover")\n'
                    "    def _setup(self, root):\n"
                    '        self.mub_root = root / "code/rust/math/mub"\n'
                ),
                (
                    "class ParityChecker:\n"
                    "    def run(self):\n"
                    '        return (self.mub_root / "math", self.mub_root / "n6_cover")\n'
                    "    @classmethod\n"
                    "    def configure(cls, root):\n"
                    '        cls.mub_root = root / "code/rust/math/mub"\n'
                ),
                (
                    "class Base:\n"
                    "    def __init__(self, root):\n"
                    '        self.mub_root = root / "code/rust/math/mub"\n'
                    "class Sub(Base):\n"
                    "    def run(self):\n"
                    '        return (self.mub_root / "math", self.mub_root / "n6_cover")\n'
                ),
                (
                    "class Sub(Base):\n"
                    "    def run(self):\n"
                    '        return (self.mub_root / "math", self.mub_root / "n6_cover")\n'
                    "class Base:\n"
                    "    def __init__(self, root):\n"
                    '        self.mub_root = root / "code/rust/math/mub"\n'
                ),
                (
                    "def run(root):\n"
                    "    c = ParityChecker(root)\n"
                    '    return (c.mub_root / "math", c.mub_root / "n6_cover")\n'
                    "class ParityChecker:\n"
                    "    def __init__(self, root):\n"
                    '        self.mub_root = root / "code/rust/math/mub"\n'
                ),
            ):
                parity_py.write_text(valid_p, encoding="utf-8")
                self.assertTrue(harness._check_dual_home_parity_consumer(repo_root).valid, msg=valid_p)

            for bad_p in (
                (
                    "import os\n"
                    "class Parity:\n"
                    "    def run(self):\n"
                    "        for _dp, _, _ in os.walk(self.cover):\n"
                    "            pass\n"
                    "        return (self.math_dir, self.n6_dir)\n"
                    "    def setup(self, root):\n"
                    '        self.cover = root / "code/rust/math/mub"\n'
                    '        self.math_dir = root / "code/rust/math/mub/math"\n'
                    '        self.n6_dir = root / "code/rust/math/mub/n6_cover"\n'
                ),
                (
                    "class DeadHolder:\n"
                    "    def dead(self):\n"
                    '        self.m = ROOT / "code/rust/math/mub/math"\n'
                    '        self.n = ROOT / "code/rust/math/mub/n6_cover"\n'
                    "def helper(x):\n"
                    "    return (x.m, x.n)\n"
                ),
            ):
                parity_py.write_text(bad_p, encoding="utf-8")
                self.assertFalse(harness._check_dual_home_parity_consumer(repo_root).valid, msg=bad_p)

            adapter_py = repo_root / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
            adapter_py.write_text(
                "class SubprocessRustGateAdapter:\n"
                "    def __init__(self, repo_root):\n"
                '        self._rust_root = repo_root / "code" / "rust"\n'
                "def build_cmd(repo_root):\n"
                "    adapter = SubprocessRustGateAdapter(repo_root)\n"
                '    mf = adapter._rust_root / "Cargo.toml"\n'
                '    return ["cargo", "--manifest-path", str(mf), "-p", "checks_g03", "--bin", "dag_v2_gate"]\n',
                encoding="utf-8",
            )
            self.assertTrue(harness._check_rust_gate_adapter_consumer(repo_root).valid)

            adapter_py.write_text(
                "class DeadAdapter:\n"
                "    def dead(self):\n"
                '        self.mf = "code/rust/Cargo.toml"\n'
                '        self.c = "checks_g03"\n'
                '        self.b = "dag_v2_gate"\n'
                "def helper(x):\n"
                "    return (x.mf, x.c, x.b)\n",
                encoding="utf-8",
            )
            self.assertFalse(harness._check_rust_gate_adapter_consumer(repo_root).valid)

        # 3. Group C: char literals in concat! and #[cfg(false)] / cfg_attr(..., cfg(false), path = ...)
        with tempfile.TemporaryDirectory(prefix="omega_self27_cfg_") as tmp:
            repo_root = fixtures.build_clean_target_repo(Path(tmp), generate_lockfile=False)
            rust_root = repo_root / "code/rust"
            (rust_root / "math/combinatorics/gen_1.rs").write_text("pub fn g1() -> i32 { 1 }\n", encoding="utf-8")
            (rust_root / "math/combinatorics/concat_r8.rs").write_text(
                "include!(concat!(\"gen_\", '1', \".rs\"));\n"
                "include!(concat!(\"gen_\", '\\x31', \".rs\"));\n"
                "include!(concat!(\"../number_theory/missing_\", '1', \".rs\"));\n",
                encoding="utf-8",
            )
            esc_c = [
                h for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("concat_r8.rs")
            ]
            self.assertEqual(
                [(h.line_no, h.category, h.symbol_or_token) for h in esc_c],
                [(3, "include_escape_missing_target", "../number_theory/missing_1.rs")],
            )

            phys_dir = rust_root / "sciences/physics/quantum_physics"
            (phys_dir / "cfg_false_r8.rs").write_text(
                '#[cfg(false)]\n#[path = "cfg_missing.rs"]\nmod m_cfg_false;\n'
                '#[path = "cfg_missing.rs"]\n#[cfg(false)]\nmod m_cfg_false_after;\n'
                '#[cfg_attr(all(), cfg(false), path = "cfg_missing.rs")]\nmod m_never;\n'
                '#[cfg(test)]\n#[path = "test_missing.rs"]\nmod m_cfg_test;\n',
                encoding="utf-8",
            )
            esc_cfg = [
                h for h in harness.find_path_and_include_escapes(rust_root)
                if h.file_rel.endswith("cfg_false_r8.rs")
            ]
            self.assertEqual(
                [(h.line_no, h.category, h.symbol_or_token) for h in esc_cfg],
                [(10, "path_escape_missing_target", "test_missing.rs")],
            )
