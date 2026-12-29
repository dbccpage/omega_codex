//! Negative controls for the W-RUN closure. These call `wave0_feeds_extraction`
//! directly, so deleting that gate fails this file at compile time.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};

use woland::{
    archive_admitted, check_correspondence, check_historical_contract, classify_presented,
    cmd_archive, content_manifest_defects, dispatch_mode, execution_receipt_json, fallback_rejected,
    first_different_recorded_family, live_mode_authorized, model_family, otherwise_eligible,
    parse_authority_record,
    parse_test_registry, path_set_matches, path_set_sha256, pick_different_family,
    prose_authorizes_archive, recorded_model_family, run_offline, sha256_hex, status_from_execution,
    w_run_allowed_archive, w_run_declared_status, wave0_feeds_extraction, ArchiveDecision,
    ArchiveRequest, ContentManifestEntry, ContractCheck, ExtractionDisposition, HistoricalContract,
    ProviderReply, TestRegistry, WaveReport, WaveStatus, HELD_OUT, HISTORICAL_CONTRACTS, LIVE_REFUSAL,
    MISSING_FUGU_BASE_ERROR, WAVE0_PATHS,
};

const INDEPENDENT_WAVE0: [&str; 5] = [
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/001_the_omega_engine.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/textbook.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/the_white_barn.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_narrative_system.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_trace_system.md",
];

fn base_env() -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("FUGU_BASE_URL".into(), "https://fugu.example/v1".into());
    env
}

fn ok_reply(family: &str) -> ProviderReply {
    ProviderReply {
        ok: true,
        family: family.into(),
        model: "m".into(),
        http_calls: 0,
        provider_dispatches: 0,
    }
}

fn registry_bytes() -> Vec<u8> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../../experiments/anomalon/omega_engine_moscow/analyze_routine/WOLAND_RETINUE_TEST_PLAN.json",
    );
    std::fs::read(&path).expect("read W-RUN registry")
}

fn registry() -> TestRegistry {
    parse_test_registry(&registry_bytes()).expect("parse W-RUN registry")
}

fn status_for(report: &WaveReport) -> WaveStatus {
    let reg = registry();
    status_from_execution(report, &reg.required_offline, &reg.ids)
}

#[test]
fn exact_full_and_l4_is_admitted() {
    assert!(archive_admitted("FULL", "l4"));
}

#[test]
fn trailing_space_in_completeness_is_refused() {
    assert!(!archive_admitted("FULL ", "l4"));
    let schedule = w_run_declared_status();
    let decision = cmd_archive(&ArchiveRequest {
        completeness: "FULL ",
        stop_after: "l4",
        path: "anywhere",
        schedule: &schedule,
        allowed_paths: &[],
    });
    assert!(decision.refused);
    assert!(!decision.moved);
    assert_eq!(
        decision.reason,
        "completeness fields do not match FULL and l4 exactly"
    );
}

#[test]
fn trailing_space_in_stop_after_is_refused() {
    assert!(!archive_admitted("FULL", "l4 "));
}

#[test]
fn whitespace_only_fallback_is_rejected_before_transport() {
    let calls = Cell::new(0);
    let receipt = run_offline(
        &base_env(),
        " ",
        || {
            calls.set(calls.get() + 1);
            ok_reply("openrouter")
        },
        || {
            calls.set(calls.get() + 1);
            ok_reply("fugu")
        },
    );
    assert_eq!(calls.get(), 0);
    assert!(fallback_rejected(" "));
    assert!(receipt.fallback_rejected);
    assert!(!receipt.ok);
    assert_eq!(receipt.mock_invocations, 0);
    assert_eq!(receipt.http_calls, 0);
    assert_eq!(receipt.provider_dispatches, 0);
    assert_eq!(receipt.transport_calls, 0);
}

#[test]
fn empty_fallback_is_not_rejected() {
    assert!(!fallback_rejected(""));
}

#[test]
fn nonempty_url_fallback_is_rejected_before_transport() {
    let calls = Cell::new(0);
    let receipt = run_offline(
        &base_env(),
        "https://silent-fallback.invalid/v1",
        || {
            calls.set(calls.get() + 1);
            ok_reply("openrouter")
        },
        || {
            calls.set(calls.get() + 1);
            ok_reply("fugu")
        },
    );
    assert_eq!(calls.get(), 0);
    assert!(receipt.fallback_rejected);
    assert_eq!(receipt.error, "silent fallback URL is a failure");
    assert_eq!(receipt.http_calls, 0);
}

#[test]
fn missing_fugu_base_refuses_before_transport() {
    let receipt = run_offline(
        &BTreeMap::new(),
        "",
        || panic!("transport"),
        || panic!("transport"),
    );
    assert_eq!(receipt.error, MISSING_FUGU_BASE_ERROR);
    assert!(!receipt.ok);
    assert_eq!(receipt.http_calls, 0);
}

#[test]
fn whitespace_fugu_base_is_missing() {
    let mut env = BTreeMap::new();
    env.insert("FUGU_BASE_URL".into(), " ".into());
    let receipt = run_offline(&env, "", || panic!("transport"), || panic!("transport"));
    assert_eq!(receipt.error, MISSING_FUGU_BASE_ERROR);
    assert_eq!(receipt.http_calls, 0);
}

#[test]
fn unauthorized_live_invocation_does_not_call_transport() {
    let calls = Cell::new(0);
    let code = dispatch_mode("live", || calls.set(1));
    assert_eq!(code, 2);
    assert_eq!(calls.get(), 0);
    assert!(!live_mode_authorized("live"));
    assert_eq!(LIVE_REFUSAL, "ERROR: --mode live is not authorized");
}

#[test]
fn offline_mode_is_authorized() {
    let calls = Cell::new(0);
    let code = dispatch_mode("offline", || calls.set(1));
    assert_eq!(code, 0);
    assert_eq!(calls.get(), 1);
    assert!(live_mode_authorized("offline"));
}

#[test]
fn positive_offline_bout_counts_mocks_not_http() {
    let receipt = run_offline(
        &base_env(),
        "",
        || ok_reply("openrouter"),
        || ok_reply("fugu"),
    );
    assert!(receipt.ok);
    assert_eq!(receipt.error, "");
    assert_eq!(receipt.mock_invocations, 2);
    assert_eq!(receipt.http_calls, 0);
    assert_eq!(receipt.provider_dispatches, 0);
    assert_eq!(receipt.transport_calls, 0);
    assert!(!receipt.fallback_rejected);
}

#[test]
fn repeated_offline_invocations_do_not_accumulate() {
    let env = base_env();
    let first = run_offline(&env, "", || ok_reply("openrouter"), || ok_reply("fugu"));
    let second = run_offline(&env, "", || ok_reply("openrouter"), || ok_reply("fugu"));
    assert_eq!(first.mock_invocations, 2);
    assert_eq!(second.mock_invocations, 2);
    assert_eq!(first.http_calls, 0);
    assert_eq!(second.http_calls, 0);
    assert_eq!(first.provider_dispatches, 0);
    assert_eq!(second.provider_dispatches, 0);
}

#[test]
fn unsuccessful_provider_response_with_distinct_families_is_not_success() {
    let receipt = run_offline(
        &base_env(),
        "",
        || ProviderReply {
            ok: false,
            family: "alpha".into(),
            model: "m".into(),
            http_calls: 0,
            provider_dispatches: 0,
        },
        || ProviderReply {
            ok: true,
            family: "beta".into(),
            model: "m".into(),
            http_calls: 0,
            provider_dispatches: 0,
        },
    );
    assert!(!receipt.ok);
    assert_eq!(receipt.mock_invocations, 2);
    assert_eq!(receipt.http_calls, 0);
    assert_eq!(receipt.provider_dispatches, 0);
    assert!(receipt.error.contains("unsuccessful"));
}

#[test]
fn explicit_http_observation_is_not_inferred_from_the_closure() {
    let receipt = run_offline(
        &base_env(),
        "",
        || ProviderReply {
            ok: true,
            family: "openrouter".into(),
            model: "m".into(),
            http_calls: 1,
            provider_dispatches: 0,
        },
        || ProviderReply {
            ok: true,
            family: "fugu".into(),
            model: "m".into(),
            http_calls: 0,
            provider_dispatches: 4,
        },
    );
    assert!(receipt.ok);
    assert_eq!(receipt.mock_invocations, 2);
    assert_eq!(receipt.http_calls, 1);
    assert_eq!(receipt.provider_dispatches, 4);
    assert_eq!(receipt.transport_calls, 1);
}

#[test]
fn held_out_document_presented_for_extraction_is_rejected_by_the_gate() {
    let candidates: Vec<&str> = WAVE0_PATHS.iter().copied().chain(HELD_OUT).collect();
    for path in HELD_OUT {
        assert!(otherwise_eligible(path));
        assert!(!wave0_feeds_extraction(path));
        assert_eq!(
            classify_presented(path, &candidates),
            ExtractionDisposition::EncounteredAndRejected
        );
    }
}

#[test]
fn held_out_absent_from_candidates_is_not_encountered() {
    assert_eq!(
        classify_presented(HELD_OUT[0], &[]),
        ExtractionDisposition::NotEncountered
    );
}

#[test]
fn wave0_paths_feed_extraction() {
    let candidates: Vec<&str> = WAVE0_PATHS.to_vec();
    for path in WAVE0_PATHS {
        assert!(wave0_feeds_extraction(path));
        assert_eq!(
            classify_presented(path, &candidates),
            ExtractionDisposition::Admitted
        );
    }
}

#[test]
fn independent_wave0_set_matches_the_library_set() {
    let mut left = INDEPENDENT_WAVE0.to_vec();
    let mut right = WAVE0_PATHS.to_vec();
    left.sort_unstable();
    right.sort_unstable();
    assert_eq!(left, right);
    assert_eq!(INDEPENDENT_WAVE0.len(), 5);
}

#[test]
fn missing_historical_contract_is_missing() {
    let expected = sha256_hex(b"original-cogops");
    assert!(matches!(
        check_historical_contract(None, &expected),
        ContractCheck::Missing
    ));
}

#[test]
fn modified_historical_contract_is_modified() {
    let expected = sha256_hex(b"original-cogops");
    assert!(matches!(
        check_historical_contract(Some(b"tampered"), &expected),
        ContractCheck::Modified { .. }
    ));
}

#[test]
fn exact_contract_bytes_bind() {
    let expected = sha256_hex(b"original-cogops");
    assert!(matches!(
        check_historical_contract(Some(b"original-cogops"), &expected),
        ContractCheck::Bound
    ));
}

#[test]
fn five_historical_contracts_are_named() {
    let names: Vec<&str> = HISTORICAL_CONTRACTS.iter().map(|row| row.name).collect();
    assert_eq!(
        names,
        ["CogOps", "Woland", "Operads", "EIS", "Omega Engine OS",]
    );
    assert!(HISTORICAL_CONTRACTS.iter().all(|row: &HistoricalContract| {
        !row.live_rel.is_empty() && !row.archive_rel.is_empty()
    }));
}

#[test]
fn path_set_hash_is_not_content_custody() {
    let digest = path_set_sha256(&INDEPENDENT_WAVE0);
    assert!(path_set_matches(&INDEPENDENT_WAVE0, &digest));
    assert!(!path_set_matches(&INDEPENDENT_WAVE0, "deadbeef"));
    assert!(!path_set_matches(&INDEPENDENT_WAVE0, &format!("{digest} ")));
    let path = INDEPENDENT_WAVE0[0];
    let original = b"alpha";
    let changed = b"beta-bytes";
    let hash = sha256_hex(original);
    let entry = ContentManifestEntry {
        path,
        sha256: &hash,
        size: original.len() as u64,
    };
    assert!(content_manifest_defects(&[entry.clone()], &[(path, original)]).is_empty());
    let changed_defects = content_manifest_defects(&[entry.clone()], &[(path, changed)]);
    assert!(
        changed_defects.iter().any(|row| row.contains("content")),
        "{changed_defects:?}"
    );
    assert_eq!(path_set_sha256(&[path]), path_set_sha256(&[path]));
    let size_entry = ContentManifestEntry {
        path,
        sha256: &hash,
        size: 99,
    };
    let size_defects = content_manifest_defects(&[size_entry], &[(path, original)]);
    assert!(
        size_defects.iter().any(|row| row.contains("size")),
        "{size_defects:?}"
    );
    let duplicate = content_manifest_defects(&[entry.clone(), entry], &[(path, original)]);
    assert!(
        duplicate.iter().any(|row| row.contains("duplicate")),
        "{duplicate:?}"
    );
}

#[test]
fn complete_run_is_not_archive_authorization() {
    let schedule = w_run_declared_status();
    let decision = cmd_archive(&ArchiveRequest {
        completeness: "FULL",
        stop_after: "l4",
        path: "experiments/anomalon/omega_engine_moscow/woland_v013",
        schedule: &schedule,
        allowed_paths: &["experiments/anomalon/omega_engine_moscow/woland_v013"],
    });
    assert_eq!(
        decision,
        ArchiveDecision::refused("Complete is not Authorized")
    );
    assert!(w_run_allowed_archive().is_empty());
    assert!(!prose_authorizes_archive("W-RUN finished this session"));
}

#[test]
fn authorized_schedule_still_does_not_move_files() {
    let reg = registry();
    let mut schedule = status_from_execution(
        &WaveReport {
            passing: reg.required_offline.iter().cloned().collect(),
            failing: vec![],
            excluded: vec![],
            blocked: vec!["T-W-RUN-023".into()],
            from_clean_checkout: true,
        },
        &reg.required_offline,
        &reg.ids,
    );
    assert!(schedule.offline_scope_complete);
    assert!(schedule.fully_complete());
    assert!(!schedule.live_scope_authorized);
    assert!(!schedule.archive_authorized);
    schedule.archive_authorized = true;
    let decision = cmd_archive(&ArchiveRequest {
        completeness: "FULL",
        stop_after: "l4",
        path: "kept/path",
        schedule: &schedule,
        allowed_paths: &["kept/path"],
    });
    assert_eq!(
        decision,
        ArchiveDecision::refused("archive moves are forbidden")
    );
    assert!(!decision.moved);
}

#[test]
fn one_passing_id_does_not_complete_the_required_set() {
    let status = status_for(&WaveReport {
        passing: vec!["T-W-RUN-001".into()],
        failing: vec![],
        excluded: vec![],
        blocked: vec![],
        from_clean_checkout: true,
    });
    assert!(!status.required_tests_complete);
    assert!(!status.offline_scope_complete);
    assert!(!status.fully_complete());
}

#[test]
fn blocked_required_test_is_not_complete() {
    let status = status_for(&WaveReport {
        passing: vec!["T-W-RUN-001".into()],
        failing: vec![],
        excluded: vec![],
        blocked: vec!["T-W-RUN-021".into()],
        from_clean_checkout: true,
    });
    assert!(registry().required_offline.contains("T-W-RUN-021"));
    assert!(!status.required_tests_complete);
    assert!(!status.offline_scope_complete);
    assert!(!status.fully_complete());
}

#[test]
fn unknown_passing_id_is_not_complete() {
    let reg = registry();
    let mut passing: Vec<String> = reg.required_offline.iter().cloned().collect();
    passing.push("T-W-RUN-999".into());
    let status = status_from_execution(
        &WaveReport {
            passing,
            failing: vec![],
            excluded: vec![],
            blocked: vec![],
            from_clean_checkout: true,
        },
        &reg.required_offline,
        &reg.ids,
    );
    assert!(!reg.ids.contains("T-W-RUN-999"));
    assert!(!status.offline_scope_complete);
    assert!(!status.fully_complete());
}

#[test]
fn the_same_id_passing_and_blocked_is_not_complete() {
    let reg = registry();
    let passing: Vec<String> = reg.required_offline.iter().cloned().collect();
    let status = status_from_execution(
        &WaveReport {
            passing,
            failing: vec![],
            excluded: vec![],
            blocked: vec!["T-W-RUN-001".into()],
            from_clean_checkout: true,
        },
        &reg.required_offline,
        &reg.ids,
    );
    assert!(!status.required_tests_complete);
    assert!(!status.offline_scope_complete);
    assert!(!status.fully_complete());
}

#[test]
fn complete_offline_scope_does_not_need_live_or_archive_authorization() {
    let reg = registry();
    assert!(!reg.required_offline.contains("T-W-RUN-023"));
    assert!(reg.ids.contains("T-W-RUN-023"));
    assert!(reg.required_offline.is_subset(&reg.ids));
    let status = status_from_execution(
        &WaveReport {
            passing: reg.required_offline.iter().cloned().collect(),
            failing: vec![],
            excluded: vec![],
            blocked: vec!["T-W-RUN-023".into()],
            from_clean_checkout: true,
        },
        &reg.required_offline,
        &reg.ids,
    );
    assert!(status.required_tests_complete);
    assert!(status.offline_scope_complete);
    assert!(!status.live_scope_authorized);
    assert!(!status.live_scope_complete);
    assert!(!status.archive_authorized);
    assert!(status.fully_complete());
}

#[test]
fn dirty_checkout_does_not_certify_required_tests() {
    let reg = registry();
    let status = status_from_execution(
        &WaveReport {
            passing: reg.required_offline.iter().cloned().collect(),
            failing: vec![],
            excluded: vec![],
            blocked: vec!["T-W-RUN-023".into()],
            from_clean_checkout: false,
        },
        &reg.required_offline,
        &reg.ids,
    );
    assert!(!status.required_tests_complete);
    assert!(!status.offline_scope_complete);
    assert!(!status.fully_complete());
}

#[test]
fn declared_status_does_not_call_the_wave_complete() {
    let status = w_run_declared_status();
    assert_eq!(status.wave_id, "W-RUN");
    assert_eq!(status.authority_effect, "None");
    assert!(!status.required_tests_complete);
    assert!(!status.offline_scope_complete);
    assert!(!status.live_scope_authorized);
    assert!(!status.live_scope_complete);
    assert!(!status.archive_authorized);
    assert!(!status.fully_complete());
}

#[test]
fn recorded_family_matches_the_lean_ids() {
    assert_eq!(
        first_different_recorded_family(
            "meta/muse-ember-1.1:free",
            &[
                "meta/muse-ember-1.1:free",
                "nvidia/nemotron-3.5-super-vl:free",
                "nvidia/nemotron-3-ultra-550b-a55b:free",
                "recursive/flint-v1.1:free",
            ],
        ),
        Some("nvidia/nemotron-3.5-super-vl:free")
    );
    assert_eq!(
        first_different_recorded_family(
            "meta/muse-ember-1.1:free",
            &["meta/muse-ember-1.1:free", "meta/other"],
        ),
        None
    );
    assert_eq!(
        recorded_model_family("recursive/flint-v1.1:free"),
        "recursive"
    );
    assert_eq!(recorded_model_family("not-a-recorded-id"), "");
}

#[test]
fn general_family_trims_the_prefix() {
    assert_eq!(model_family(" NVIDIA/Foo"), "nvidia");
    assert_eq!(recorded_model_family(" NVIDIA/Foo"), "");
}

#[test]
fn same_family_pool_names_m08() {
    let err = pick_different_family(
        "meta/muse-ember-1.1:free",
        &["meta/muse-ember-1.1:free", "meta/other"],
    )
    .unwrap_err();
    assert!(err.contains("M-08"), "{err}");
}

#[test]
fn receipt_binds_the_registry_bytes_not_the_rust_test_file() {
    let mut deps = BTreeMap::new();
    deps.insert("gate".into(), sha256_hex(b"gate"));
    let registry = registry_bytes();
    let test_file = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/w_run_closure.rs"),
    )
    .expect("read rust test file");
    let value = execution_receipt_json(
        "W-RUN",
        "abc123",
        true,
        &registry,
        "T-W-RUN-RUST",
        "cargo test --manifest-path src/omega_engine/woland/Cargo.toml",
        0,
        &deps,
    );
    assert_eq!(value["wave_id"], "W-RUN");
    assert_eq!(value["git_commit"], "abc123");
    assert_eq!(value["dirty_worktree"], true);
    assert_eq!(value["test_registry_digest"], sha256_hex(&registry));
    assert_ne!(value["test_registry_digest"], sha256_hex(&test_file));
    assert_eq!(value["test_id"], "T-W-RUN-RUST");
    assert_eq!(value["exit_code"], 0);
    assert_eq!(value["dependency_digests"]["gate"], sha256_hex(b"gate"));
    assert_eq!(value["authority_effect"], "None");
    assert_eq!(value["w_run_certificate"], false);
}

#[test]
fn correspondence_rejects_a_ledger_that_only_says_finished() {
    let report = check_correspondence("W-RUN finished this session", &INDEPENDENT_WAVE0);
    assert!(!report.matches);
    assert!(report
        .failures
        .iter()
        .any(|row| row.contains("archive_authorized")));
}

#[test]
fn contradictory_archive_authorization_is_rejected() {
    let two_lines = "\
required_tests_complete = true
offline_scope_complete = true
live_scope_authorized = true
live_scope_complete = true
archive_authorized = false
archive_authorized = true
w_run_allowed_archive = []
";
    let parsed = parse_authority_record(two_lines);
    assert!(parsed.is_err(), "{parsed:?}");
    let report = check_correspondence(two_lines, &INDEPENDENT_WAVE0);
    assert!(!report.matches, "{:?}", report.failures);
    assert!(report
        .failures
        .iter()
        .any(|row| row.contains("duplicate")));
    let one_line = "archive_authorized = false AND archive_authorized = true";
    assert!(parse_authority_record(one_line).is_err());
    assert!(!prose_authorizes_archive(one_line));
}

#[test]
fn correspondence_accepts_the_scope_split_and_a_positive_bout() {
    let ledger = "\
required_tests_complete = false
offline_scope_complete = false
live_scope_authorized = false
live_scope_complete = false
archive_authorized = false
w_run_allowed_archive = []
";
    let report = check_correspondence(ledger, &INDEPENDENT_WAVE0);
    assert!(report.matches, "{:?}", report.failures);
}

#[test]
fn ledger_on_disk_records_the_scope_split() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../../experiments/anomalon/omega_engine_moscow/analyze_routine/WOLAND_RETINUE_DONE.md",
    );
    let ledger = std::fs::read_to_string(&path).expect("read W-RUN ledger");
    let report = check_correspondence(&ledger, &INDEPENDENT_WAVE0);
    assert!(report.matches, "{path:?} {:?}", report.failures);
}

#[test]
fn cli_live_is_refused_before_transport() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_woland"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn woland");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(br#"{"cmd":"live","body":{"transport":"must-not-run"}}"#)
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains(LIVE_REFUSAL), "{stderr}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("\"http_calls\":0"), "{stdout}");
    assert!(stdout.contains("\"mock_invocations\":0"), "{stdout}");
    assert!(stdout.contains("\"provider_dispatches\":0"), "{stdout}");
    assert!(stdout.contains("\"ok\":false"), "{stdout}");
}

#[test]
fn cli_offline_mock_bout_reports_zero_http_calls() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_woland"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn woland");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(
            br#"{"cmd":"offline","body":{"env":{"FUGU_BASE_URL":"https://fugu.example/v1"},"fallback_url":"","openrouter":{"ok":true,"family":"openrouter","model":"m"},"fugu":{"ok":true,"family":"fugu","model":"m"}}}"#,
        )
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("\"mock_invocations\":2"), "{stdout}");
    assert!(stdout.contains("\"http_calls\":0"), "{stdout}");
    assert!(stdout.contains("\"provider_dispatches\":0"), "{stdout}");
    assert!(stdout.contains("\"ok\":true"), "{stdout}");
}
