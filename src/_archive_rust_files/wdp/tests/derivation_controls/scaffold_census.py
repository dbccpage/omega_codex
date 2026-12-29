#!/usr/bin/env python3
"""Scaffold census pin for tests/derivation_controls (consolidation slice C).

AuthorityEffect: None. This checker reads source text only; it grants no
authority, edits nothing, and merges nothing.

Why Python, not a Rust test: the 153 control files are private modules of
`paper_derivation_controls` with zero `use crate::` references, and that
self-containment may be deliberate evidence hygiene. A Rust census test
would have to be wired into `mod.rs`/`lib.rs` (changing the thing being
pinned, and requiring the full crate, whose sibling crates are absent from
the mirror). This stdlib-only Python checker runs standalone against any
copy of the directory:

    python3 scaffold_census.py [DIR]     # default: mirror src/ tree, else this file's directory
    python3 scaffold_census.py --json [DIR]

Exit 0 = census matches the pin exactly (known-defect warnings may print).
Exit 1 = drift: any count, body hash, file inventory, module declaration,
or rational-arithmetic classification differs from the pin below.
Exit 2 = checker could not run (missing/unreadable/unparseable input);
malformed input fails closed, never silently skipped.

What is pinned (recomputed from the mirror, 2026-12-13):
  * file inventory: 154 .rs files (153 controls + mod.rs), 154 module
    declarations in mod.rs (153 local + 1 external ../test_finite_routing.rs),
    zero `crate::` references anywhere in the tree;
  * ControlReceipt: 47 definitions, ONE distinct derive+body hash;
  * Witness struct: 52 definitions, 26 distinct bodies (23 + 5 + 24x1);
    witness(): 55 definitions, 52 distinct bodies (3 pairs + 49x1);
  * gcd-family fns: 32 definitions, 20 distinct bodies, signature classes;
  * evaluate_*: 60 definitions; abstracted (fn name + string/numeric
    literals erased) template groups 29 + 6 + 5, plus 20 singletons;
  * bounded rationals Frac x6 / Rat x7 / Rational x3: struct+impl body
    hashes per file AND an overflow-discipline classification per file.
    The Frac unchecked-arithmetic defect is flagged as KNOWN-DEFECT on
    every run; "fixing" a copy makes this checker FAIL (classification
    mismatch) so the fix must be an explicit, reviewed re-pin, never a
    silent drift in either direction.

Body identity is whitespace-normalized source text (derive attribute
included for structs), hashed with SHA-256 (16 hex chars shown). String
and char literals, comments, and raw strings are masked before brace
matching so braces/semicolons inside them cannot truncate an item; the
hash itself is over the original text, literals included.

Updating the pin: edit EXPECTED_* below only as part of a reviewed change
that also updates the hardcoded headline assertions and SCAFFOLD_PLAN.md.
Regenerating hashes without reviewing the classification assertions would
bless drift; the classification checks exist to make that visible.
"""

import collections
import functools
import hashlib
import json
import re
import sys
from pathlib import Path

# --------------------------------------------------------------------------
# Pin: headline census (hardcoded; see module docstring for provenance)
# --------------------------------------------------------------------------

EXPECTED_FILE_COUNT = 154          # 153 controls + mod.rs
EXPECTED_MODULE_DECLS = 154        # 153 local + 1 external
EXPECTED_EXTERNAL_MODULE = ("../test_finite_routing.rs", "prod_kernel_routing")

# category -> (total definitions, distinct derive+body hashes, group sizes desc)
EXPECTED_HEADLINE = {
    "control_receipt": (47, 1, [47]),
    "witness_struct": (52, 26, [23, 5] + [1] * 24),
    "witness_fn": (55, 52, [2, 2, 2] + [1] * 49),
    "gcd_fn": (32, 20, [5, 3, 3, 3, 2, 2] + [1] * 14),
    "frac_struct": (6, 2, [5, 1]),
    "frac_impl": (6, 4, [3, 1, 1, 1]),
    "rat_struct": (7, 6, [2, 1, 1, 1, 1, 1]),
    "rat_impl": (7, 7, [1] * 7),
    "rational_struct": (3, 1, [3]),
    "rational_impl": (3, 3, [1, 1, 1]),
    "evaluate_fn": (60, 60, [1] * 60),
}

# evaluate_* abstracted-template groups (name + literals erased)
EXPECTED_EVALUATE_ABSTRACTED = (23, [29, 6, 5] + [1] * 20)

EXPECTED_GCD_SIGNATURES = {
    "fn gcd(mut a: i64, mut b: i64) -> i64": 8,
    "const fn gcd(mut a: u64, mut b: u64) -> u64": 5,
    "fn gcd(mut a: i128, mut b: i128) -> i128": 4,
    "fn gcd_i64(left: i64, right: i64) -> Result<i64, CycleEnergyError>": 3,
    "pub fn gcd(&self) -> i64": 2,
    "fn gcd_i128(mut a: i128, mut b: i128) -> i128": 2,
    "fn gcd(mut a: i64, mut b: i64) -> Result<i64, ConsecutiveCarrierWitnessError>": 1,
    "fn gcd_i64(mut a: i64, mut b: i64) -> Result<i64, HalfError>": 1,
    "fn gcd_i64(mut a: i64, mut b: i64) -> Result<i64, SavingError>": 1,
    "pub fn gcd(mut a: i128, mut b: i128) -> i128": 1,
    "fn gcd(mut a: Nat, mut b: Nat) -> Nat": 1,
    "const fn gcd(mut a: u128, mut b: u128) -> u128": 1,
    "fn gcd(mut a: i64, mut b: i64) -> Result<i64, HostBindRatioError>": 1,
    "fn gcd_i64(mut left: i64, mut right: i64) -> Result<i64, &'static str>": 1,
}

# Overflow-discipline classification per rational-bearing file.
# Labels are asserted against source markers in classify_rationals().
EXPECTED_RATIONAL_CLASS = {
    # Frac: unchecked cross-multiplication at field width. KNOWN DEFECT.
    "wdp_21_16_wdp.rs": "frac_i64_unchecked",
    "wdp_joint_continuum.rs": "frac_i64_unchecked",
    "wdp_o12_theta_above_1_128.rs": "frac_i64_unchecked",
    "wdp_o12_xlm_comparison.rs": "frac_i64_unchecked",
    "wdp_o8_critical_scaling.rs": "frac_i64_unchecked",
    "wdp_appw_uniform_volume.rs": "frac_i128_unchecked",
    # Rat: seven definitions, seven disciplines. Not one type.
    "wdp_appw_all_m_inertia.rs": "rat_big_rational_tuple",
    "wdp_appw_extinction_positivity.rs": "rat_nat_nonnegative_unreduced",
    "wdp_appw_gaussian_limits.rs": "rat_i64_i128_widen_range_assert",
    "wdp_appw_joint_spatial_reconstruction.rs": "rat_i64_ctor_checked_neg_only",
    "wdp_chs_o02.rs": "rat_i64_unchecked_add",
    "wdp_o12_real_time.rs": "rat_i64_ctor_neg_unchecked",
    "wdp_repair_policy.rs": "rat_i128_checked",
    # Rational: i64 fields, i128 intermediates, range-asserted narrowing.
    "plan_wdp_math_premises.rs": "rational_i64_i128_widen_range_assert",
    "wdp_appm_m4_remainder.rs": "rational_i64_i128_widen_range_assert",
    "wdp_o8_susceptibility.rs": "rational_i64_i128_widen_range_assert",
}

# BEGIN GENERATED PIN (per-file body hashes + file inventory)
EXPECTED_FILES = ('bridge_closure_ratio_lower.rs',
 'bridge_mub6_coverage.rs',
 'bridge_nc_identity.rs',
 'bridge_wsc_nonselection.rs',
 'ch19_o04.rs',
 'dec_wdp_repin.rs',
 'doc_five_4_general.rs',
 'doc_msl_g2.rs',
 'doc_msl_g3.rs',
 'doc_msl_g4.rs',
 'doc_msl_g5.rs',
 'doc_msl_spacetime_limit.rs',
 'gen_wdp_o02.rs',
 'gen_wdp_o03.rs',
 'gen_wdp_o04.rs',
 'gen_wdp_o05.rs',
 'mod.rs',
 'ms_po001_residual.rs',
 'ms_release.rs',
 'plan_7d_csq_character_classification.rs',
 'plan_7d_csq_pontryagin.rs',
 'plan_7d_day_3.rs',
 'plan_7d_day_4.rs',
 'plan_7d_day_5.rs',
 'plan_7d_day_6.rs',
 'plan_7d_day_7.rs',
 'plan_7d_next_2.rs',
 'plan_7d_next_3.rs',
 'plan_7d_pfp25_catalog.rs',
 'plan_7d_pfp50_catalog.rs',
 'plan_7d_preflight.rs',
 'plan_7d_sg_catalog.rs',
 'plan_odm_10_open.rs',
 'plan_odm_11.rs',
 'plan_odm_14_open.rs',
 'plan_odm_17_open.rs',
 'plan_odm_4.rs',
 'plan_odm_6.rs',
 'plan_odm_6_pr426.rs',
 'plan_odm_9_open.rs',
 'plan_odm_coda_prime.rs',
 'plan_odm_faithful_open.rs',
 'plan_odm_guarded_open.rs',
 'plan_odm_observer_open.rs',
 'plan_odm_pfp_interventions.rs',
 'plan_odm_progress_open.rs',
 'plan_odm_quotient_open.rs',
 'plan_odm_retention_open.rs',
 'plan_odm_reuse_open.rs',
 'plan_qp_1.rs',
 'plan_qp_10.rs',
 'plan_qp_2.rs',
 'plan_qp_3.rs',
 'plan_qp_4.rs',
 'plan_qp_5.rs',
 'plan_qp_6.rs',
 'plan_qp_7.rs',
 'plan_qp_8.rs',
 'plan_qp_9.rs',
 'plan_qp_c1.rs',
 'plan_qp_c2.rs',
 'plan_qp_c3.rs',
 'plan_qp_c4.rs',
 'plan_qp_c5.rs',
 'plan_qp_c6.rs',
 'plan_qp_c7.rs',
 'plan_qp_c8.rs',
 'plan_qp_c9.rs',
 'plan_wdp_editorial.rs',
 'plan_wdp_math_premises.rs',
 'plan_wdp_release_checks.rs',
 'plan_wdp_review_closeout.rs',
 'po001_native_transport.rs',
 'pregenesis_owe05_slice.rs',
 'prod_kernel.rs',
 'prod_kernel_kill.rs',
 'prod_kernel_next_1.rs',
 'prod_kernel_next_2.rs',
 'prod_kernel_stub_1.rs',
 'prod_p1.rs',
 'prod_p1_kill.rs',
 'prod_p1_next_1.rs',
 'prod_p1_next_2.rs',
 'prod_p2.rs',
 'prod_p2_kill.rs',
 'prod_p2_next_1.rs',
 'prod_p2_next_2.rs',
 'prod_p3.rs',
 'prod_p3_kill.rs',
 'prod_p3_next_1.rs',
 'prod_p3_next_2.rs',
 'prod_p4.rs',
 'prod_p4_kill.rs',
 'prod_p4_next_1.rs',
 'prod_p4_next_2.rs',
 'prod_p5.rs',
 'prod_p5_kill.rs',
 'prod_p5_next_1.rs',
 'prod_p5_next_2.rs',
 'rev_smrm_p1_loss.rs',
 'rev_smrm_p1_quotient.rs',
 'rev_smrm_p2_numeral.rs',
 'rev_smrm_p3_mine.rs',
 'rev_smrm_p4_future.rs',
 'sg_40.rs',
 'sg_48.rs',
 'wdp_21_16_fsp.rs',
 'wdp_21_16_majorana.rs',
 'wdp_21_16_mub6.rs',
 'wdp_21_16_wdp.rs',
 'wdp_21_8_lean_extension.rs',
 'wdp_appm_field_theory_route.rs',
 'wdp_appm_m4_remainder.rs',
 'wdp_appm_t1.rs',
 'wdp_appm_t2.rs',
 'wdp_appm_t3.rs',
 'wdp_appm_t4.rs',
 'wdp_appm_t5.rs',
 'wdp_appw_all_m_inertia.rs',
 'wdp_appw_extinction_positivity.rs',
 'wdp_appw_gaussian_limits.rs',
 'wdp_appw_joint_spatial_reconstruction.rs',
 'wdp_appw_native_repair_bindings.rs',
 'wdp_appw_uniform_volume.rs',
 'wdp_appx_cost_formalization.rs',
 'wdp_appx_joint_support.rs',
 'wdp_appx_report_domain.rs',
 'wdp_ch17_semiring_classification.rs',
 'wdp_ch23_next_test.rs',
 'wdp_chs_o01.rs',
 'wdp_chs_o02.rs',
 'wdp_chs_o03.rs',
 'wdp_dp1_02_residual.rs',
 'wdp_dp2_01_residual.rs',
 'wdp_dp4_02_residual.rs',
 'wdp_dp4_03.rs',
 'wdp_dp6_01_residual.rs',
 'wdp_dp7_03.rs',
 'wdp_dp8_01_residual.rs',
 'wdp_joint_continuum.rs',
 'wdp_o10_signed_measure_positivity.rs',
 'wdp_o12_lean_analytic.rs',
 'wdp_o12_real_time.rs',
 'wdp_o12_theta_above_1_128.rs',
 'wdp_o12_xlm_comparison.rs',
 'wdp_o8_critical_scaling.rs',
 'wdp_o8_susceptibility.rs',
 'wdp_p2a_residual.rs',
 'wdp_repair_policy.rs',
 'wf_research_bind_hosts.rs',
 'wf_research_bind_oeeis.rs',
 'wf_research_bind_prompts.rs',
 'wf_research_bind_runner.rs',
 'wf_research_bind_witness.rs')
EXPECTED_HASHES = {'control_receipt': {'ch19_o04.rs': ['65ee93567b9cdcd2'],
                     'dec_wdp_repin.rs': ['65ee93567b9cdcd2'],
                     'doc_five_4_general.rs': ['65ee93567b9cdcd2'],
                     'doc_msl_g2.rs': ['65ee93567b9cdcd2'],
                     'doc_msl_g3.rs': ['65ee93567b9cdcd2'],
                     'doc_msl_g4.rs': ['65ee93567b9cdcd2'],
                     'doc_msl_g5.rs': ['65ee93567b9cdcd2'],
                     'doc_msl_spacetime_limit.rs': ['65ee93567b9cdcd2'],
                     'gen_wdp_o02.rs': ['65ee93567b9cdcd2'],
                     'gen_wdp_o03.rs': ['65ee93567b9cdcd2'],
                     'gen_wdp_o04.rs': ['65ee93567b9cdcd2'],
                     'gen_wdp_o05.rs': ['65ee93567b9cdcd2'],
                     'ms_po001_residual.rs': ['65ee93567b9cdcd2'],
                     'ms_release.rs': ['65ee93567b9cdcd2'],
                     'plan_7d_csq_character_classification.rs': ['65ee93567b9cdcd2'],
                     'plan_7d_csq_pontryagin.rs': ['65ee93567b9cdcd2'],
                     'plan_7d_pfp25_catalog.rs': ['65ee93567b9cdcd2'],
                     'plan_7d_pfp50_catalog.rs': ['65ee93567b9cdcd2'],
                     'plan_7d_sg_catalog.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_10_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_11.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_14_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_17_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_4.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_6.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_6_pr426.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_9_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_coda_prime.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_faithful_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_guarded_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_observer_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_pfp_interventions.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_progress_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_quotient_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_retention_open.rs': ['65ee93567b9cdcd2'],
                     'plan_odm_reuse_open.rs': ['65ee93567b9cdcd2'],
                     'po001_native_transport.rs': ['65ee93567b9cdcd2'],
                     'wdp_21_8_lean_extension.rs': ['65ee93567b9cdcd2'],
                     'wdp_appm_field_theory_route.rs': ['65ee93567b9cdcd2'],
                     'wdp_appm_t5.rs': ['65ee93567b9cdcd2'],
                     'wdp_appw_native_repair_bindings.rs': ['65ee93567b9cdcd2'],
                     'wdp_appx_cost_formalization.rs': ['65ee93567b9cdcd2'],
                     'wdp_ch23_next_test.rs': ['65ee93567b9cdcd2'],
                     'wdp_chs_o03.rs': ['65ee93567b9cdcd2'],
                     'wdp_dp1_02_residual.rs': ['65ee93567b9cdcd2'],
                     'wdp_dp4_02_residual.rs': ['65ee93567b9cdcd2'],
                     'wdp_o12_lean_analytic.rs': ['65ee93567b9cdcd2']},
 'evaluate_fn': {'ch19_o04.rs': ['55b7f33520b10318'],
                 'dec_wdp_repin.rs': ['c4efbfd6a54835bb'],
                 'doc_five_4_general.rs': ['8b190ff3bef768e5'],
                 'doc_msl_g2.rs': ['727ad41b3870a4e2'],
                 'doc_msl_g3.rs': ['6754620bb16e5a87'],
                 'doc_msl_g4.rs': ['382387f85e074f5b'],
                 'doc_msl_g5.rs': ['5b7cf2373d7fb9e6'],
                 'doc_msl_spacetime_limit.rs': ['691f51bc5c51fae4'],
                 'gen_wdp_o02.rs': ['af479dbe9f3b98b3'],
                 'gen_wdp_o03.rs': ['54b6e8bb533a47d8'],
                 'gen_wdp_o04.rs': ['b2e983272d0fe5ba'],
                 'gen_wdp_o05.rs': ['4ad7ff405905cfa2'],
                 'ms_po001_residual.rs': ['b82a0f79aaaee18b'],
                 'ms_release.rs': ['0bfeda964d09ccbd'],
                 'plan_7d_csq_character_classification.rs': ['787f9baccb7cddd1'],
                 'plan_7d_csq_pontryagin.rs': ['dc0f8bece9e814e2'],
                 'plan_7d_pfp25_catalog.rs': ['58fdc46eb4808615'],
                 'plan_7d_pfp50_catalog.rs': ['ffbadb82968db410'],
                 'plan_7d_preflight.rs': ['974dd58ec5aa61e2'],
                 'plan_7d_sg_catalog.rs': ['3d52165f9d24ba85'],
                 'plan_odm_10_open.rs': ['76469e245d0c8f55'],
                 'plan_odm_11.rs': ['6e430f99dbb902d5'],
                 'plan_odm_14_open.rs': ['ab629c3bbfacdbf9'],
                 'plan_odm_17_open.rs': ['1d9cca869ee9603d'],
                 'plan_odm_4.rs': ['4102fce8daf3bfd6'],
                 'plan_odm_6.rs': ['095f1972d91cba47'],
                 'plan_odm_6_pr426.rs': ['6d5a9157f2a59dc2'],
                 'plan_odm_9_open.rs': ['047faf6653b1fb32'],
                 'plan_odm_coda_prime.rs': ['cad9eb0e69bd5d32'],
                 'plan_odm_faithful_open.rs': ['e2ba0ca6feb1a9bd'],
                 'plan_odm_guarded_open.rs': ['381b219c0df9cb05'],
                 'plan_odm_observer_open.rs': ['ee188d4fe7d17424'],
                 'plan_odm_pfp_interventions.rs': ['9b90eba414c36564'],
                 'plan_odm_progress_open.rs': ['0a3e355247284194'],
                 'plan_odm_quotient_open.rs': ['db33161d837d25e1'],
                 'plan_odm_retention_open.rs': ['d05229094e8a35f3'],
                 'plan_odm_reuse_open.rs': ['a3f91c32bd68bad6'],
                 'plan_wdp_editorial.rs': ['edc2989caba6ed10'],
                 'plan_wdp_review_closeout.rs': ['d2c9ef4e14bb23b7'],
                 'po001_native_transport.rs': ['590f1fde67685c90'],
                 'pregenesis_owe05_slice.rs': ['ae9ee851851d6631'],
                 'prod_kernel.rs': ['e002f855d2ae4544'],
                 'prod_kernel_kill.rs': ['74120db7ccdfa04c'],
                 'prod_p1_kill.rs': ['72eca2d24d5fb046'],
                 'prod_p2_kill.rs': ['7609808bfd5ee50d'],
                 'prod_p2_next_2.rs': ['be6ae66044bd3f73'],
                 'prod_p3_kill.rs': ['08dc895c3e199d84'],
                 'prod_p4_kill.rs': ['8cf96664673d1ec4'],
                 'prod_p5_kill.rs': ['020c6b863047b264'],
                 'wdp_21_8_lean_extension.rs': ['42763d387bd2fc27'],
                 'wdp_appm_field_theory_route.rs': ['fd1ceecc6eb22586'],
                 'wdp_appm_t5.rs': ['d4015072eec66945'],
                 'wdp_appw_native_repair_bindings.rs': ['9d03a105c8377023'],
                 'wdp_appx_cost_formalization.rs': ['b4fa26f874f3618b'],
                 'wdp_appx_report_domain.rs': ['d75c8580c50f39b6'],
                 'wdp_ch23_next_test.rs': ['c5f7da27356de8c0'],
                 'wdp_chs_o03.rs': ['761378a96a7118f5'],
                 'wdp_dp1_02_residual.rs': ['1c9286ddc5c676b9'],
                 'wdp_dp4_02_residual.rs': ['23f5bfde8e575104'],
                 'wdp_o12_lean_analytic.rs': ['ce9efee73804ce37']},
 'frac_impl': {'wdp_21_16_wdp.rs': ['fcbc091f79ed6f8e'],
               'wdp_appw_uniform_volume.rs': ['6b062e380a9269cc'],
               'wdp_joint_continuum.rs': ['fcbc091f79ed6f8e'],
               'wdp_o12_theta_above_1_128.rs': ['b47a179d77784432'],
               'wdp_o12_xlm_comparison.rs': ['fcbc091f79ed6f8e'],
               'wdp_o8_critical_scaling.rs': ['a30468b242746085']},
 'frac_struct': {'wdp_21_16_wdp.rs': ['fffc196ccc797a7e'],
                 'wdp_appw_uniform_volume.rs': ['bb6324bf675f69fc'],
                 'wdp_joint_continuum.rs': ['fffc196ccc797a7e'],
                 'wdp_o12_theta_above_1_128.rs': ['fffc196ccc797a7e'],
                 'wdp_o12_xlm_comparison.rs': ['fffc196ccc797a7e'],
                 'wdp_o8_critical_scaling.rs': ['fffc196ccc797a7e']},
 'gcd_fn': {'bridge_closure_ratio_lower.rs': ['e1219f02c2498453'],
            'plan_qp_10.rs': ['e1219f02c2498453', 'ffea00e2c2b73d8e'],
            'plan_qp_9.rs': ['6bfe38dd20960429'],
            'plan_qp_c2.rs': ['e1219f02c2498453', 'ffea00e2c2b73d8e'],
            'plan_wdp_math_premises.rs': ['bda7757962bd5ecc'],
            'prod_p2_kill.rs': ['4067b978ca7c3f3c'],
            'prod_p3_kill.rs': ['1de8f4038e55956d'],
            'prod_p3_next_1.rs': ['0f878b49368b1225'],
            'wdp_21_16_fsp.rs': ['465e1b5d67592749'],
            'wdp_21_16_wdp.rs': ['00fe5dedb3abdff8'],
            'wdp_appm_m4_remainder.rs': ['0c746cccf35992cd'],
            'wdp_appm_t1.rs': ['465e1b5d67592749'],
            'wdp_appm_t2.rs': ['c91e81ed403fed72'],
            'wdp_appm_t3.rs': ['c91e81ed403fed72'],
            'wdp_appw_extinction_positivity.rs': ['11f50a978cff3e71'],
            'wdp_appw_gaussian_limits.rs': ['b498e19d33d5411f'],
            'wdp_appw_joint_spatial_reconstruction.rs': ['0029ac414511da74'],
            'wdp_appw_uniform_volume.rs': ['f296c1deabec4bd7'],
            'wdp_appx_joint_support.rs': ['465e1b5d67592749'],
            'wdp_chs_o02.rs': ['3aff4cfccb09b4f3'],
            'wdp_joint_continuum.rs': ['00fe5dedb3abdff8'],
            'wdp_o10_signed_measure_positivity.rs': ['a60c12a94dd6b142'],
            'wdp_o12_real_time.rs': ['c00c547e19e9ae89'],
            'wdp_o12_theta_above_1_128.rs': ['00fe5dedb3abdff8'],
            'wdp_o12_xlm_comparison.rs': ['00fe5dedb3abdff8'],
            'wdp_o8_critical_scaling.rs': ['00fe5dedb3abdff8'],
            'wdp_o8_susceptibility.rs': ['0c746cccf35992cd'],
            'wdp_repair_policy.rs': ['0c746cccf35992cd'],
            'wf_research_bind_hosts.rs': ['aee25bf7c569fe86'],
            'wf_research_bind_oeeis.rs': ['7cfa24fca66d2a43']},
 'rat_impl': {'wdp_appw_all_m_inertia.rs': ['778c08c4ce1a01c3'],
              'wdp_appw_extinction_positivity.rs': ['57ac78565598adc8'],
              'wdp_appw_gaussian_limits.rs': ['d6c6cd37a4985620'],
              'wdp_appw_joint_spatial_reconstruction.rs': ['81ff8b8196d301ce'],
              'wdp_chs_o02.rs': ['d00bc3b0fff31cca'],
              'wdp_o12_real_time.rs': ['329ec66de1da9a00'],
              'wdp_repair_policy.rs': ['65b37968106de88e']},
 'rat_struct': {'wdp_appw_all_m_inertia.rs': ['d5e42ee5118b785b'],
                'wdp_appw_extinction_positivity.rs': ['5c2dbd20575b90b5'],
                'wdp_appw_gaussian_limits.rs': ['28a7c80609b0c39c'],
                'wdp_appw_joint_spatial_reconstruction.rs': ['2c2d27db977c3f5f'],
                'wdp_chs_o02.rs': ['eb87fe17d01f4162'],
                'wdp_o12_real_time.rs': ['28a7c80609b0c39c'],
                'wdp_repair_policy.rs': ['0dd56ca8cd0d0121']},
 'rational_impl': {'plan_wdp_math_premises.rs': ['c23d6854d8be04a6'],
                   'wdp_appm_m4_remainder.rs': ['92415a74fcc8adae'],
                   'wdp_o8_susceptibility.rs': ['a9e0dd1eed900d0c']},
 'rational_struct': {'plan_wdp_math_premises.rs': ['2c327639d7189c03'],
                     'wdp_appm_m4_remainder.rs': ['2c327639d7189c03'],
                     'wdp_o8_susceptibility.rs': ['2c327639d7189c03']},
 'witness_fn': {'bridge_closure_ratio_lower.rs': ['db4653072adf5eb2'],
                'bridge_mub6_coverage.rs': ['5a75c14667fcf965'],
                'bridge_nc_identity.rs': ['b82166667623ca52'],
                'bridge_wsc_nonselection.rs': ['a2ebdce3bdeaf422'],
                'plan_qp_1.rs': ['638a0360251e8788'],
                'plan_qp_10.rs': ['5a75c14667fcf965'],
                'plan_qp_2.rs': ['c2f1cc695aed4bd3'],
                'plan_qp_3.rs': ['a63ef27bdbd10c31'],
                'plan_qp_4.rs': ['b6ccc90ae0903edc'],
                'plan_qp_5.rs': ['3c61108bde10006d'],
                'plan_qp_6.rs': ['de7758649f0a1637'],
                'plan_qp_7.rs': ['994ff5c99fef5bbe'],
                'plan_qp_8.rs': ['a2ebdce3bdeaf422'],
                'plan_qp_9.rs': ['2d42b06ec961102c'],
                'plan_qp_c1.rs': ['a113f3bce938337a'],
                'plan_qp_c2.rs': ['9e8443b1ee093a10'],
                'plan_qp_c3.rs': ['bafdcef6aa58d8aa'],
                'plan_qp_c4.rs': ['2eb068432fcd9ec1'],
                'plan_qp_c5.rs': ['48fba228757d02dd'],
                'plan_qp_c6.rs': ['de7758649f0a1637'],
                'plan_qp_c7.rs': ['3c9a30303f9d23cf'],
                'plan_qp_c8.rs': ['78f8f1552b80785a'],
                'plan_qp_c9.rs': ['025f2f5994869456'],
                'plan_wdp_math_premises.rs': ['e3edbcebe8c36377'],
                'wdp_21_16_fsp.rs': ['72c9b5489bb6761c'],
                'wdp_21_16_majorana.rs': ['495a8436747852b8'],
                'wdp_21_16_mub6.rs': ['a9fc2786f0feceae'],
                'wdp_21_16_wdp.rs': ['6a4c1f3844e794e9'],
                'wdp_appm_m4_remainder.rs': ['18f36b3428412aa4'],
                'wdp_appm_t1.rs': ['c3ef8ccaa02d0108'],
                'wdp_appm_t2.rs': ['f898b97b763ddd83'],
                'wdp_appm_t3.rs': ['8954819a03f65f48'],
                'wdp_appm_t4.rs': ['875d789274f0e590'],
                'wdp_appw_all_m_inertia.rs': ['0a448a5c893fbb87'],
                'wdp_appw_extinction_positivity.rs': ['ffc36321fc68d833'],
                'wdp_appw_gaussian_limits.rs': ['afd56ab0a69d327d'],
                'wdp_appw_joint_spatial_reconstruction.rs': ['8ad6ab5a5ed106f1'],
                'wdp_appw_uniform_volume.rs': ['fb1ec79a0879b5f9'],
                'wdp_appx_joint_support.rs': ['580b103f5ae41e82'],
                'wdp_ch17_semiring_classification.rs': ['be5cc96c03b86bb4'],
                'wdp_chs_o01.rs': ['85820f772873580c'],
                'wdp_chs_o02.rs': ['5ea16f98dd800125'],
                'wdp_joint_continuum.rs': ['b943abd9923cc261'],
                'wdp_o10_signed_measure_positivity.rs': ['cb7be716a3ad1049'],
                'wdp_o12_real_time.rs': ['ebb9d983905e1c09'],
                'wdp_o12_theta_above_1_128.rs': ['144bcb0e4404c83d'],
                'wdp_o12_xlm_comparison.rs': ['26a93773e7f2bde9'],
                'wdp_o8_critical_scaling.rs': ['ae9f7bc212cdd5dd'],
                'wdp_o8_susceptibility.rs': ['428163e461bd10b4'],
                'wdp_repair_policy.rs': ['79a6422d2387d159'],
                'wf_research_bind_hosts.rs': ['dac9b65ac33ec0bc'],
                'wf_research_bind_oeeis.rs': ['02528d51ec175f01'],
                'wf_research_bind_prompts.rs': ['0b66db27170b6292'],
                'wf_research_bind_runner.rs': ['0005059defaeeb30'],
                'wf_research_bind_witness.rs': ['a08fef98ac49c7b3']},
 'witness_struct': {'bridge_closure_ratio_lower.rs': ['6c5d98648f5c182d'],
                    'bridge_mub6_coverage.rs': ['6c5d98648f5c182d'],
                    'bridge_nc_identity.rs': ['6c5d98648f5c182d'],
                    'bridge_wsc_nonselection.rs': ['6c5d98648f5c182d'],
                    'plan_qp_1.rs': ['6c5d98648f5c182d'],
                    'plan_qp_10.rs': ['6c5d98648f5c182d'],
                    'plan_qp_2.rs': ['6c5d98648f5c182d'],
                    'plan_qp_3.rs': ['6c5d98648f5c182d'],
                    'plan_qp_4.rs': ['6c5d98648f5c182d'],
                    'plan_qp_5.rs': ['6c5d98648f5c182d'],
                    'plan_qp_6.rs': ['6c5d98648f5c182d'],
                    'plan_qp_7.rs': ['6c5d98648f5c182d'],
                    'plan_qp_8.rs': ['6c5d98648f5c182d'],
                    'plan_qp_9.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c1.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c2.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c3.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c4.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c5.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c6.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c7.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c8.rs': ['6c5d98648f5c182d'],
                    'plan_qp_c9.rs': ['6c5d98648f5c182d'],
                    'plan_wdp_math_premises.rs': ['cba4aefe62d26b74'],
                    'wdp_21_16_fsp.rs': ['5494aa17c97a2731'],
                    'wdp_21_16_majorana.rs': ['2f081853e07e2d04'],
                    'wdp_21_16_mub6.rs': ['4d71858a0d347814'],
                    'wdp_21_16_wdp.rs': ['e28b3983f62e660b'],
                    'wdp_appm_m4_remainder.rs': ['8ebf5251242c3cab'],
                    'wdp_appm_t1.rs': ['02ea572d4c72b238'],
                    'wdp_appm_t2.rs': ['f64cd157b9c438ce'],
                    'wdp_appm_t3.rs': ['64a972bf8da2d417'],
                    'wdp_appm_t4.rs': ['aa77e33927c59a0d'],
                    'wdp_appw_extinction_positivity.rs': ['39a6144cc4a7618c'],
                    'wdp_appw_gaussian_limits.rs': ['2937b4926e970c44'],
                    'wdp_appw_joint_spatial_reconstruction.rs': ['75dda3ccb306a976'],
                    'wdp_appw_uniform_volume.rs': ['0862aeec09e326e8'],
                    'wdp_appx_joint_support.rs': ['6677e9d0a6100b14'],
                    'wdp_ch17_semiring_classification.rs': ['be6628b268643aab'],
                    'wdp_joint_continuum.rs': ['9f57b178e97b08a8'],
                    'wdp_o10_signed_measure_positivity.rs': ['e6b602e1dab9ebfb'],
                    'wdp_o12_real_time.rs': ['bb299053083be8ba'],
                    'wdp_o12_theta_above_1_128.rs': ['754b38b337203750'],
                    'wdp_o12_xlm_comparison.rs': ['87d997c905e2eb10'],
                    'wdp_o8_critical_scaling.rs': ['3297d380960cc7e9'],
                    'wdp_o8_susceptibility.rs': ['63c975282dd0c023'],
                    'wdp_repair_policy.rs': ['41fa68aa58b428ba'],
                    'wf_research_bind_hosts.rs': ['77ce26a1607f2e27'],
                    'wf_research_bind_oeeis.rs': ['77ce26a1607f2e27'],
                    'wf_research_bind_prompts.rs': ['77ce26a1607f2e27'],
                    'wf_research_bind_runner.rs': ['77ce26a1607f2e27'],
                    'wf_research_bind_witness.rs': ['77ce26a1607f2e27']}}
# END GENERATED PIN

CATEGORIES = {
    "control_receipt": r"(?:#\[derive\([^\]]*\)\]\s*)?(?:pub\s+)?struct\s+ControlReceipt\b",
    "witness_struct": r"(?:#\[derive\([^\]]*\)\]\s*)?(?:pub\s+)?struct\s+Witness\b",
    "witness_fn": r"(?:pub\s+)?(?:const\s+)?fn\s+witness\s*\(",
    "gcd_fn": r"(?:pub\s+)?(?:const\s+)?fn\s+gcd\w*\s*\(",
    "frac_struct": r"(?:#\[derive\([^\]]*\)\]\s*)?(?:pub\s+)?struct\s+Frac\b",
    "frac_impl": r"impl\s+Frac\b",
    "rat_struct": r"(?:#\[derive\([^\]]*\)\]\s*)?(?:pub\s+)?struct\s+Rat\b",
    "rat_impl": r"impl\s+Rat\b",
    "rational_struct": r"(?:#\[derive\([^\]]*\)\]\s*)?(?:pub\s+)?struct\s+Rational\b",
    "rational_impl": r"impl\s+Rational\b",
    "evaluate_fn": r"(?:pub\s+)?fn\s+evaluate_\w+\s*\(",
}


# --------------------------------------------------------------------------
# Extraction
# --------------------------------------------------------------------------

class CensusError(Exception):
    """Input cannot be censused; fail closed (exit 2)."""


@functools.lru_cache(maxsize=512)
def mask(text):
    """Blank comments, strings, raw strings, char literals (length-preserving)."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            if depth:
                raise CensusError("unterminated block comment")
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif text[i] == "r" and re.match(r"r(#+)\"", text[i:]):
            m = re.match(r"r(#+)\"", text[i:])
            end = text.find('"' + m.group(1), i + m.end())
            if end < 0:
                raise CensusError("unterminated raw string")
            j = end + 1 + len(m.group(1))
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    break
                j += 1
            if j >= n:
                raise CensusError("unterminated string literal")
            j += 1
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif text[i] == "'" and re.match(r"'(\\.|[^'\\])'", text[i:]):
            j = i + len(re.match(r"'(\\.|[^'\\])'", text[i:]).group(0))
            for k in range(i, j):
                out[k] = " "
            i = j
        else:
            i += 1
    return "".join(out)


def extract(text, pattern, where):
    """All items matching pattern: to the matching `}` or terminating `;`.

    A `;`/`{` inside () or [] (e.g. `[Observation; 4]`) does not terminate
    the signature scan. Unbalanced input raises CensusError.
    """
    masked = mask(text)
    items = []
    for m in re.finditer(pattern, masked):
        paren = bracket = 0
        j, found = m.start(), None
        while j < len(masked):
            c = masked[j]
            if c == "(":
                paren += 1
            elif c == ")":
                paren -= 1
            elif c == "[":
                bracket += 1
            elif c == "]":
                bracket -= 1
            elif paren == 0 and bracket == 0 and c in "{;":
                found = c
                break
            j += 1
        if found is None:
            raise CensusError(f"{where}: unterminated item at offset {m.start()}")
        if found == ";":
            items.append(text[m.start():j + 1])
            continue
        depth = 0
        for k in range(j, len(masked)):
            if masked[k] == "{":
                depth += 1
            elif masked[k] == "}":
                depth -= 1
                if depth == 0:
                    items.append(text[m.start():k + 1])
                    break
        else:
            raise CensusError(f"{where}: unbalanced braces at offset {m.start()}")
    return items


def normalize(text):
    return re.sub(r"\s+", " ", text).strip()


def body_hash(text):
    return hashlib.sha256(normalize(text).encode()).hexdigest()[:16]


def abstract_evaluate(text):
    """Erase fn name, string contents, numeric literals: template identity."""
    s = mask(text)
    s = re.sub(r"fn evaluate_\w+", "fn evaluate_X", s)
    s = re.sub(r"\b\d[\d_]*(?:i64|u64|usize)?\b", "N", s)
    return normalize(s)


# --------------------------------------------------------------------------
# Census
# --------------------------------------------------------------------------

def census(root):
    if not root.is_dir():
        raise CensusError(f"not a directory: {root}")
    files = sorted(p.name for p in root.glob("*.rs"))
    if not files:
        raise CensusError(f"no .rs files in {root}")
    texts = {}
    for name in files:
        try:
            texts[name] = (root / name).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as e:
            raise CensusError(f"unreadable {name}: {e}")
    hashes = {}
    bodies = {}
    for category, pattern in CATEGORIES.items():
        per_file = {}
        per_body = {}
        for name in files:
            items = extract(texts[name], pattern, f"{name}:{category}")
            if items:
                per_file[name] = sorted(body_hash(b) for b in items)
                per_body[name] = items
        hashes[category] = per_file
        bodies[category] = per_body
    return files, texts, hashes, bodies


def headline(per_file):
    groups = collections.Counter(h for hs in per_file.values() for h in hs)
    return (sum(groups.values()), len(groups),
            sorted(groups.values(), reverse=True))


def classify_rationals(texts, bodies):
    """Assert each rational file's overflow discipline from source markers.

    Returns (failures, warnings). A classification mismatch is a failure
    even if hashes were regenerated: the discipline is pinned separately
    from the bytes so a fix (or a regression) cannot slip in as a re-pin.
    """
    failures, warnings = [], []

    def impl_of(category, name):
        items = bodies[category].get(name, [])
        return items[0] if items else ""

    def struct_of(category, name):
        items = bodies[category].get(name, [])
        return normalize(items[0]) if items else ""

    for name, label in sorted(EXPECTED_RATIONAL_CLASS.items()):
        if name not in texts:
            failures.append(f"rational: {name} missing (expected {label})")
            continue
        if label.startswith("frac_"):
            width = "i64" if label == "frac_i64_unchecked" else "i128"
            struct, impl = struct_of("frac_struct", name), impl_of("frac_impl", name)
            if f"num: {width}" not in struct or f"den: {width}" not in struct:
                failures.append(f"{name}: Frac fields are not {width} ({label})")
            if "self.num * other.den" not in impl and "self.num * other.num" not in impl:
                failures.append(f"{name}: Frac unchecked cross-multiplication not found ({label})")
            widened = width == "i64" and ("as i128" in impl or "i128::from" in impl)
            if "checked_" in impl or widened:
                failures.append(
                    f"{name}: Frac now uses checked/widened arithmetic; "
                    "the known defect may be fixed, but that is a reviewed "
                    "re-pin, not silent drift")
            warnings.append(
                f"KNOWN-DEFECT {name}: Frac {width} add/sub/mul/div do "
                f"unchecked {width} cross-multiplication (self.num * other.den "
                f"+ ...); overflow panics in debug/const and wraps in release "
                f"without overflow-checks. Pinned as-is, NOT fixed by slice C.")
        elif label == "rat_big_rational_tuple":
            if "struct Rat(BigRational);" not in struct_of("rat_struct", name):
                failures.append(f"{name}: Rat is not the BigRational tuple struct")
        elif label == "rat_nat_nonnegative_unreduced":
            if "num: Nat" not in struct_of("rat_struct", name):
                failures.append(f"{name}: Rat fields are not Nat")
            if "fn rmul" not in texts[name] or "fn radd" not in texts[name]:
                failures.append(f"{name}: free-fn rmul/radd not found")
            warnings.append(
                f"NOTE {name}: Rat is nonnegative Nat/Nat, arithmetic in free "
                "fns rmul/radd/rsub/rdiv, results unreduced; no sign, no "
                "overflow, not interchangeable with the i64 Rats.")
        elif label in ("rat_i64_i128_widen_range_assert",
                       "rational_i64_i128_widen_range_assert"):
            cat = "rat_impl" if label.startswith("rat_") else "rational_impl"
            impl = impl_of(cat, name)
            if "i128" not in impl:
                failures.append(f"{name}: no i128 intermediates ({label})")
            if "i64::MAX" not in texts[name] or "i64::MIN" not in texts[name]:
                failures.append(f"{name}: no i64 range assert on narrowing ({label})")
        elif label == "rat_i64_ctor_checked_neg_only":
            impl = impl_of("rat_impl", name)
            if "checked_neg" not in impl:
                failures.append(f"{name}: constructor checked_neg not found")
            if re.search(r"fn (add|sub|mul|div)\b", impl):
                failures.append(f"{name}: Rat gained arithmetic methods ({label})")
            warnings.append(
                f"NOTE {name}: Rat is constructor-only; numerator sign flip is "
                "checked_neg but `-den` and gcd abs() are unchecked at i64::MIN.")
        elif label == "rat_i64_unchecked_add":
            impl = impl_of("rat_impl", name)
            if "self.n * other.d" not in impl:
                failures.append(f"{name}: unchecked Rat add not found ({label})")
            if "checked_" in impl:
                failures.append(f"{name}: Rat add now checked; reviewed re-pin required")
            warnings.append(
                f"KNOWN-DEFECT {name}: Rat {{n: i64, d: i64}} add does unchecked "
                "i64 cross-multiplication (Ord alone widens to i128). Same "
                "defect class as Frac; pinned as-is, NOT fixed by slice C.")
        elif label == "rat_i64_ctor_neg_unchecked":
            impl = impl_of("rat_impl", name)
            if "num.abs()" not in impl or "-self.num" not in impl:
                failures.append(f"{name}: unchecked abs/neg markers not found ({label})")
            warnings.append(
                f"NOTE {name}: Rat constructor/neg use unchecked -num/-den/abs; "
                "i64::MIN panics in debug, wraps in release.")
        elif label == "rat_i128_checked":
            impl = impl_of("rat_impl", name)
            if impl.count("checked_mul") < 5:
                failures.append(f"{name}: checked_mul discipline not found ({label})")
        else:
            failures.append(f"{name}: unknown classification label {label}")
    # No rational-bearing file may escape classification.
    classified = set(EXPECTED_RATIONAL_CLASS)
    for category in ("frac_struct", "rat_struct", "rational_struct"):
        for name in bodies[category]:
            if name not in classified:
                failures.append(f"{name}: defines {category} but is unclassified")
    return failures, warnings


def check(root):
    files, texts, hashes, bodies = census(root)
    failures, notes = [], []

    if tuple(files) != tuple(EXPECTED_FILES):
        missing = sorted(set(EXPECTED_FILES) - set(files))
        extra = sorted(set(files) - set(EXPECTED_FILES))
        failures.append(
            f"file inventory: {len(files)} files (expected "
            f"{EXPECTED_FILE_COUNT}); missing={missing} extra={extra}")
    crate_refs = [n for n in files if "crate::" in texts[n]]
    if crate_refs:
        failures.append(f"self-containment broken: `crate::` in {crate_refs}")

    if "mod.rs" in texts:
        mod = texts["mod.rs"]
        decls = re.findall(r"(?m)^(?:pub\s+)?mod\s+(\w+);", mod)
        paths = re.findall(r'#\[path\s*=\s*"([^"]+)"\]\s*\n(?:pub\s+)?mod\s+(\w+);', mod)
        external = [(p, m) for p, m in paths if p.startswith("..")]
        if len(decls) != EXPECTED_MODULE_DECLS:
            failures.append(
                f"mod.rs: {len(decls)} module declarations "
                f"(expected {EXPECTED_MODULE_DECLS})")
        if external != [EXPECTED_EXTERNAL_MODULE]:
            failures.append(f"mod.rs: external modules {external} "
                            f"(expected {[EXPECTED_EXTERNAL_MODULE]})")
        local = {p for p, _ in paths if not p.startswith("..")}
        plain = {f"{m}.rs" for m in decls} - {f"{m}.rs" for _, m in paths}
        declared = local | plain
        on_disk = set(files) - {"mod.rs"}
        if declared != on_disk:
            failures.append(
                f"mod.rs: declared local modules != files on disk; "
                f"undeclared={sorted(on_disk - declared)} "
                f"missing={sorted(declared - on_disk)}")
    else:
        failures.append("mod.rs missing")

    for category in CATEGORIES:
        got = headline(hashes[category])
        want = EXPECTED_HEADLINE[category]
        if got != want:
            failures.append(f"{category}: census {got} != pinned {want}")
        if hashes[category] != EXPECTED_HASHES.get(category, {}):
            exp = EXPECTED_HASHES.get(category, {})
            for name in sorted(set(exp) | set(hashes[category])):
                if exp.get(name) != hashes[category].get(name):
                    failures.append(
                        f"{category}: {name} body hash "
                        f"{hashes[category].get(name)} != pinned {exp.get(name)}")
        notes.append(
            f"{category}: {got[0]} definitions, {got[1]} distinct bodies, "
            f"largest group x{got[2][0] if got[2] else 0}")

    abstracted = collections.Counter(
        hashlib.sha256(abstract_evaluate(b).encode()).hexdigest()[:16]
        for items in bodies["evaluate_fn"].values() for b in items)
    got_abs = (len(abstracted), sorted(abstracted.values(), reverse=True))
    if got_abs != EXPECTED_EVALUATE_ABSTRACTED:
        failures.append(f"evaluate_fn abstracted templates {got_abs} "
                        f"!= pinned {EXPECTED_EVALUATE_ABSTRACTED}")
    notes.append(f"evaluate_fn abstracted: {got_abs[0]} templates, "
                 f"groups {got_abs[1][:3]} + {len(got_abs[1]) - 3} singletons")

    sigs = collections.Counter(
        normalize(b[:b.find("{")])
        for items in bodies["gcd_fn"].values() for b in items)
    if dict(sigs) != EXPECTED_GCD_SIGNATURES:
        failures.append(f"gcd signatures {dict(sigs)} != pinned "
                        f"{EXPECTED_GCD_SIGNATURES}")

    rat_failures, warnings = classify_rationals(texts, bodies)
    failures.extend(rat_failures)
    return failures, notes, warnings


def default_root():
    here = Path(__file__).resolve()
    # stage/code/rust/wdp/tests/derivation_controls/<this file>
    #   -> <wdp_consolidation>/src/code/rust/wdp/tests/derivation_controls
    # A short path must fail closed, not raise IndexError.
    mirror = None
    if len(here.parents) > 6:
        mirror = (here.parents[6] / "src" / "code" / "rust" / "wdp"
                  / "tests" / "derivation_controls")
        if mirror.is_dir():
            return mirror
    cwd_candidate = Path.cwd() / "src" / "code" / "rust" / "wdp" / "tests" / "derivation_controls"
    if cwd_candidate.is_dir():
        return cwd_candidate
    # This repo commits the checker beside the .rs census. *.rs ignores
    # this file, so the pin is the same set an explicit DIR would read.
    own = here.parent
    if own.is_dir() and any(own.glob("*.rs")):
        return own
    tried = [str(cwd_candidate), str(own)]
    if mirror is not None:
        tried.insert(0, str(mirror))
    raise CensusError(
        "cannot locate derivation_controls; tried "
        + " and ".join(tried)
        + "; pass DIR explicitly")


def main(argv):
    args = [a for a in argv[1:] if a != "--json"]
    as_json = "--json" in argv[1:]
    if len(args) > 1:
        print(__doc__.splitlines()[0], file=sys.stderr)
        print("usage: scaffold_census.py [--json] [DIR]", file=sys.stderr)
        return 2
    try:
        root = Path(args[0]).resolve() if args else default_root()
        failures, notes, warnings = check(root)
    except CensusError as e:
        if as_json:
            print(json.dumps({"ok": False, "error": str(e)}))
        else:
            print(f"CENSUS ERROR: {e}", file=sys.stderr)
        return 2
    if as_json:
        print(json.dumps({"ok": not failures, "root": str(root),
                          "notes": notes, "warnings": warnings,
                          "failures": failures}, indent=2))
    else:
        print(f"scaffold census: {root}")
        for note in notes:
            print(f"  {note}")
        for warning in warnings:
            print(f"  {warning}")
        if failures:
            print(f"FAIL ({len(failures)}):")
            for failure in failures:
                print(f"  - {failure}")
        else:
            print("PASS: scaffold census matches pin exactly "
                  "(known-defect warnings above are pinned, not fixed)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
