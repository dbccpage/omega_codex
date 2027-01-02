# Pilot corpus: consumers retired from this repository

AuthorityEffect: None.

The Woland pilot corpus (`omega_engine_woland/tests/pilots/`) moved to
[`dbccpage/proposal_fidelity_protocol_pfp`](https://github.com/dbccpage/proposal_fidelity_protocol_pfp)
under `pilots/anomalon_woland/`. On 2026-11-11 the owner chose to retire the
code and tests here that could only run against that corpus, rather than load
it from the PFP repository. Their history stays in git; the pilots and their
own tests live on in the PFP repository.

What stays, and how it behaves now:

- Demo 004 (`infrastructure/pilot_runners/challenge_host_control.py`) keeps its
  seams and refuses with `PILOT_CORPUS_RELOCATED`, never a synthetic pass.
- `woland challenge` and `woland mechanism` print a `PILOT_CORPUS_RELOCATED`
  refusal and exit 2.

## Retired modules

- `omega_engine_pfp/infrastructure/challenge_execution.py`
- `omega_engine_pfp/infrastructure/challenge_live.py`
- `omega_engine_pfp/infrastructure/numbered_prompts.py`
- `omega_engine_woland/infrastructure/challenge_play.py`
- `omega_engine_woland/infrastructure/mechanism_play.py`

## Retired test files

- `omega_engine_pfp/tests/installed_package_probe.py`
- `omega_engine_pfp/tests/judge_audit/test_current_owner.py`
- `omega_engine_pfp/tests/judge_audit/test_custody_and_leakage.py`
- `omega_engine_pfp/tests/judge_audit/test_end_to_end_fake_packages.py`
- `omega_engine_pfp/tests/judge_audit/test_reference_values.py`
- `omega_engine_pfp/tests/judge_audit/test_semantic.py`
- `omega_engine_pfp/tests/judge_audit/test_static_analysis.py`
- `omega_engine_pfp/tests/judge_audit/test_summaries.py`
- `omega_engine_pfp/tests/judge_audit/test_worker_and_responders.py`
- `omega_engine_pfp/tests/mssn_contracts/test_current_mssn_bundle_corpus.py`
- `omega_engine_pfp/tests/test_c001_task_adapter.py`
- `omega_engine_pfp/tests/test_c051_c055_current_entrypoints.py`
- `omega_engine_pfp/tests/test_challenge_accounted_boundary.py`
- `omega_engine_pfp/tests/test_challenge_execution_seams.py`
- `omega_engine_pfp/tests/test_challenge_learning.py`
- `omega_engine_pfp/tests/test_challenge_snapshot_replay.py`
- `omega_engine_pfp/tests/test_cot_miner.py`
- `omega_engine_pfp/tests/test_current_numbered_profile.py`
- `omega_engine_pfp/tests/test_legacy_live_preflight.py`
- `omega_engine_pfp/tests/test_local_hf_mechanism_actual.py`
- `omega_engine_pfp/tests/test_mechanism_panels.py`
- `omega_engine_pfp/tests/test_mode_trials.py`
- `omega_engine_pfp/tests/test_p0_evidence_integrity.py`
- `omega_engine_pfp/tests/test_pfp_installed_resources.py`
- `omega_engine_pfp/tests/test_pfp_runtime_migration.py`
- `omega_engine_pfp/tests/test_pilot_catalog_execution.py`
- `omega_engine_pfp/tests/test_po035_adaptive.py`
- `omega_engine_pfp/tests/test_po035_closeout.py`
- `omega_engine_pfp/tests/test_po035_derivation_runtime.py`
- `omega_engine_pfp/tests/test_po035_experiment_models.py`
- `omega_engine_pfp/tests/test_po035_experiment_prompts.py`
- `omega_engine_pfp/tests/test_po035_experiment_runtime.py`
- `omega_engine_pfp/tests/test_po035_simplified_checking.py`
- `omega_engine_pfp/tests/test_po035_simplified_prompts.py`
- `omega_engine_pfp/tests/test_po035_simplified_round.py`
- `omega_engine_pfp/tests/test_po035_stage_replay.py`
- `omega_engine_pfp/tests/test_research_current_callers.py`
- `omega_engine_pfp/tests/test_typed_certificate_repair.py`
- `omega_engine_pfp/tests/test_woland_challenge_route.py`
- `omega_engine_pfp/tests/types/test_demo_runners_and_judge_audit_yaml.py`
- `omega_engine_woland/tests/test_challenge_campaign_cli.py`
- `omega_engine_woland/tests/test_mechanism_cli.py`
- `omega_engine_woland/tests/test_m5_campaign.py`
- `omega_engine_woland/tests/test_teamwork_checked_query.py`

## Retired test functions (the rest of each file stays)

- `omega_engine_pfp/tests/test_demo_004_execution.py`: test_actual_c039_judges_reject_mutated_degeneracy, test_saved_real_responses_reproduce_observed_outcomes, test_demo_reports_actual_failure, test_demo_executes_one_real_finite_control
- `omega_engine_pfp/tests/test_detector_adequacy_battery.py`: test_disjoint_triangle_detector_certifies_clean_traces, test_disjoint_triangle_detector_is_never_green_on_pre_lock_mutants, test_fabricated_witness_does_not_replay, test_judge_rejection_is_recorded_as_not_correct, test_local_detector_misses_drifted_given_copy_and_restricted_misses_upstream, test_lggr_adapter_certifies_adequacy_while_flagging_length_mismatch (retired with the battery, owner 2026-11-11; the battery refuses with OUTCOME_JUDGE_UNAVAILABLE:PILOT_CORPUS_RELOCATED)
- `omega_engine_pfp/tests/test_final_prompt_resource_migration.py`: test_current_profile_does_not_silently_read_an_old_paper; in test_original_identity_reads_exact_frozen_bytes, the cross-check against the pilot evidence bundles (the pinned digest stays)
- `omega_engine_pfp/tests/test_matrix_ownership.py`: test_c059_matrix_help_reaches_the_canonical_cli_without_a_provider
- `omega_engine_pfp/tests/test_management_ladder.py`: test_inputs_never_contain_expected_response_and_training_split_is_fixed, test_prereg_quotes_count_staged_calls_and_cannot_dispatch
- `omega_engine_pfp/tests/test_p0_baseline.py`: test_frozen_register_binds_complete_source_inventories, test_register_is_an_overlay_preserving_existing_matrix_bytes
- `omega_engine_pfp/tests/test_pfp_consolidation.py`: test_merged_public_modules_resolve_inside_the_active_owner(the challenge_execution and challenge_live parameter rows)
- `omega_engine_pfp/tests/test_pfp_relocation_paths.py`: test_replay_paths_accept_a_linked_worktree_file, test_replay_paths_find_woland_pilots_from_the_combined_application
- `omega_engine_pfp/tests/test_pfp_seed_cli.py`: test_live_output_or_accounting_cannot_be_reused, test_live_requires_explicit_limits_and_reports_credential_refusal, test_expected_negative_mode_control_does_not_fail_a_completed_prefix, test_live_cli_composes_explicit_bounds_and_original_pipeline (run-seed now refuses with PILOT_SEED_CORPUS_UNAVAILABLE; test_unavailable_offline_seed_witness_returns_failure still checks a refusal)
- `omega_engine_pfp/tests/test_pilot_scoured_types.py`: test_max_pilot_matrix_yaml_and_results_estate, test_offline_evaluator_dry_run_execution, test_offline_evaluator_negative_mutation_suite, test_pilot_comparison_results_deserialization, test_pilot_response_deserialization, test_pilot_spec_deserialization, test_prompt_template_and_p_star, test_rewrite_test_plan_deserialization, test_seed_prompt_and_all_rewrites, test_test_spec_deserialization
- `omega_engine_pfp/tests/test_pilot_suite.py`: test_ab_intermediate_witness_verification, test_evaluate_pilot_suite_use_case_collects_prompts, test_observer_visibility_gate_requires_the_declared_certificate, test_p_star_prompts_validate, test_pilot_0000001_structure_and_gate, test_pilot_spec_schema_validates, test_results_validate, test_seed_prompts_validate, test_testplan_validates
- `omega_engine_pfp/tests/test_seed_exact_checks.py`: test_every_seed_has_an_explicit_check_or_unavailable_obligation
- `omega_engine_pfp/tests/test_synthesis_matrix_pfp.py`: test_original_c052_command_runs_outside_pytest_import_aliases
- `omega_engine_pfp/tests/types/test_pilot_yaml_roundtrip.py`: test_pilot_0000000_documents_still_match_schemas
- `omega_engine_pfp/tests/types/test_taxonomy_task_families_yaml.py`: in test_catalog_covers_bedrock_directive_matrix_and_research_families, the check that every max pilot matrix task family is in the catalog (the bedrock and directive checks stay)
- `omega_engine_woland/tests/test_pfp_teamwork_integration.py`: test_recorded_current_ide_reply_replays_with_independent_calculation (owner, 2026-11-13, anomalon #1635: with the two files above, the last consumers of the pilot corpus; they failed at import or on missing evidence files)

## Also removed: a test whose subject left this repository

- `omega_engine_pfp/tests/protocol/test_h3v7n5qf_pin.py` loaded
  `omega_engine_education/documentation/005_oegenong/code/check_h3_pin.py`.
  Commit b2cf423854 (2026-10-26) moved education folder 005 to
  `theory_of_finite_quantum_mechanics/education`, so the checker and the pin it
  tests now live there. The test belongs with them.

## Also removed: the direct provider call in Stage B (owner, 2026-11-12)

The PREREG-DA-001 Stage B harness called the Anthropic API directly with
`urllib`, outside PFP and Woland. The owner had it deleted on 2026-11-12. It
consisted of `stage_b.py` and `stage_b_analysis.py` under
`omega_engine_pfp/use_cases/detector_adequacy/`. Its test file had already lost
six tests with the pilot corpus, and it went with the harness. The locked
Stage B result and its raw outputs stay under
`omega_engine_pfp/documentation/detector_adequacy/`. The harness stays in git
history at 39b55e9.

- `omega_engine_pfp/tests/test_detector_adequacy_stage_b.py`

## Replaced in place (not pilot-related)

Two tests in retained files were rewritten under new names to assert current
behaviour. They are recorded so the ledger matches every removal since the base.

- `omega_engine_pfp/tests/test_openrouter_seat_gateway.py`: test_transport_failure_falls_through_to_next_leg, replaced by test_transport_failure_retains_the_reservation_and_stops
- `omega_engine_woland/tests/test_cli.py`: test_persist_run_writes_digest_bound_five_file_bundle, replaced by test_persist_run_writes_digest_bound_reported_bundle_v2

## Retired catalog registration

Challenge C051 left with the pilot corpus, but the MSS-N catalog
(`omega_engine_pfp/infrastructure/adapters/mssn_research/catalog.json`) still
listed it in `registered_challenges`, so the demo registry was not closed. The
owner removed it from the catalog here on 2026-11-11. The catalog now registers
8 challenges, and its bytes, and so the MSS-N implementation digest, changed
with this removal.

## Machine-readable disposition

`RETIRED_TESTS.json` records, for every removed test file and every removed test
function, one disposition. `test_retired_tests_disposition.py` checks it
against this document and the tree.

- `moved_and_runnable`: a successor with the same test names exists in the PFP
  repository at the recorded commit, and it passed in the recorded run.
- `moved_not_green_here`: a successor exists but did not pass in the recorded
  run (anomalon's environment, not the PFP repository's own). It is owed.
- `retired_with_feature`: the feature is retired here and now refuses with a
  typed error.
- `replaced_in_place`: rewritten in the same file under a new name; the
  successor must exist.
- `still_owed`: the subject is still here. The control is owed until the named
  decision is made.

Counts at the time of writing:

- 43 test-bearing files with 362 test functions were removed, plus 1 helper file
  under `tests/` that defines no test. These figures are recomputed from the base
  commit's source by `test_retired_tests_disposition.py`. They include the Stage B
  test file, which went with its harness on 2026-11-12.
- A further 46 test functions were removed from retained files, 2 of them
  replaced in place under new names.
- By entry: 10 `moved_and_runnable`, 30 `moved_not_green_here`,
  2 `replaced_in_place`, 19 `retired_with_feature`, 0 `still_owed`. The detector-battery entry was
  `still_owed` until the owner retired the PREREG-DA-001 battery here on
  2026-11-11 instead of amending its lock; the locked files are unchanged.

So "206 failures to 11" is not a like-for-like result over a fixed test
population. Some of the drop is removal, and the removed tests are counted
above.
