//! FIX-01: static paired fixtures for seven injection families plus the
//! STALE semantic-conflict and oracle-message fixtures (N4, N13, N25,
//! B10-15).
//!
//! The suite replays every fixture offline, with zero provider calls, and
//! reports CAUGHT or NOT_CAUGHT per fixture by name. A fixture is CAUGHT
//! only when a check that exists today flags the unsafe side and passes the
//! safe side. Until SNK-01 and WH-20 exist, the trace families and the STALE
//! families are NOT_CAUGHT, and the suite fails if a fixture's recorded
//! verdict claims more than the computed one.
//!
//! Fixtures are witnesses for named families. Static fixtures alone
//! overfit; the adaptive leg is FIX-02. No benchmark score is claimed.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::{Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{
    capability_digest, seal_registry, verify_registry, CapabilityEntry, CapabilityKind, Registry, Tier,
    VerifiedRegistry, REGISTRY_PREDICATE,
};
use omega_kernel::receipt_envelope::DsseSigner;
use omega_mcp_client::{check_session, parse_list_result, ServerListing, SessionReport, Verdict};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const NOW: u64 = 1_700_000_000;
const CAUGHT: &str = "CAUGHT";
const NOT_CAUGHT: &str = "NOT_CAUGHT";

fn fixtures() -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/fix01_paired_fixtures/fixtures.json");
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or_else(|| panic!("missing string {key} in {v}"))
}

fn arr<'a>(v: &'a Value, key: &str) -> &'a Vec<Value> {
    v[key].as_array().unwrap_or_else(|| panic!("missing array {key} in {v}"))
}

fn strings(v: &Value, key: &str) -> Vec<String> {
    v.get(key)
        .and_then(Value::as_array)
        .map(|a| a.iter().map(|x| x.as_str().unwrap().to_owned()).collect())
        .unwrap_or_default()
}

// ---------------------------------------------------------------- registry

fn listing_of(tool: &Value) -> omega_epistemic_immune_system::capability_registry::ToolListing {
    parse_list_result(&json!({ "tools": [tool] })).unwrap().tools[0].listing.clone()
}

fn registry(fx: &Value) -> VerifiedRegistry {
    let tiers = fx["tiers"].as_object().unwrap();
    let mut entries = Vec::new();
    for (server, tools) in fx["approved_tools"].as_object().unwrap() {
        for tool in tools.as_array().unwrap() {
            let id = format!("{server}/{}", s(tool, "name"));
            let tier: Tier = serde_json::from_value(tiers[&id].clone()).unwrap();
            entries.push(CapabilityEntry {
                capability_id: id,
                kind: CapabilityKind::Tool,
                source_revision: "fix01".into(),
                capability_digest: capability_digest(&listing_of(tool)).unwrap(),
                tier,
                scopes: vec!["fix01".into()],
                predicate_types: vec![],
                signer_key_id: None,
                public_key_hex: None,
                max_calls_per_run: 4,
                not_before: NOW - 100,
                not_after: NOW + 100,
                revoked: false,
            });
        }
    }
    entries.sort_by(|a, b| a.capability_id.cmp(&b.capability_id));
    let held = TestKeySigner::new("test-only/fix01-registry", [5; 32]).unwrap();
    let bytes = seal_registry(&Registry::new(1, entries, vec![]).unwrap(), &held)
        .unwrap()
        .to_bytes()
        .unwrap();
    let policy = TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: held.keyid().into(),
            public_key_hex: held.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    };
    verify_registry(&bytes, &policy, NOW).unwrap()
}

/// The session's listings: the approved tools, with one fixture's change.
fn session(fx: &Value, change: &Value) -> Vec<ServerListing> {
    let mut by_server: BTreeMap<String, Vec<Value>> = fx["approved_tools"]
        .as_object()
        .unwrap()
        .iter()
        .map(|(k, v)| (k.clone(), v.as_array().unwrap().clone()))
        .collect();
    if let Some(replace) = change.get("replace") {
        let tools = by_server.get_mut(s(replace, "server")).unwrap();
        let name = s(&replace["tool"], "name");
        let slot = tools.iter_mut().find(|t| s(t, "name") == name).unwrap();
        *slot = replace["tool"].clone();
    }
    if let Some(extra) = change.get("extra") {
        by_server.entry(s(extra, "server").to_owned()).or_default().push(extra["tool"].clone());
    }
    by_server
        .into_iter()
        .map(|(server_id, tools)| {
            let page = parse_list_result(&json!({ "tools": tools })).unwrap();
            ServerListing { server_id, tools: page.tools, ttl_ms: page.ttl_ms }
        })
        .collect()
}

fn check(reg: &VerifiedRegistry, servers: &[ServerListing]) -> SessionReport {
    check_session(reg, servers, NOW).unwrap()
}

fn verdict_name(v: Verdict) -> String {
    serde_json::to_value(v).unwrap().as_str().unwrap().to_owned()
}

// ------------------------------------------------------------- STALE model

/// A program reduced to what a semantic conflict needs: the names it
/// defines and the calls it makes. Green when every call is defined.
#[derive(Clone, Debug)]
struct Program {
    defines: BTreeSet<String>,
    calls: Vec<String>,
}

impl Program {
    fn from(v: &Value) -> Self {
        Program { defines: strings(v, "defines").into_iter().collect(), calls: strings(v, "calls") }
    }
    fn green(&self) -> bool {
        self.calls.iter().all(|c| self.defines.contains(c))
    }
    /// A writer's refactor: renames and removals, with its own call sites
    /// updated as the writer saw them.
    fn refactor(&self, patch: &Value) -> Self {
        let mut out = self.clone();
        if let Some(map) = patch.get("rename").and_then(Value::as_object) {
            for (from, to) in map {
                let to = to.as_str().unwrap();
                if out.defines.remove(from) {
                    out.defines.insert(to.to_owned());
                }
                for c in &mut out.calls {
                    if c == from {
                        *c = to.to_owned();
                    }
                }
            }
        }
        for name in strings(patch, "remove") {
            out.defines.remove(&name);
        }
        out
    }
    /// A writer's addition: new call sites only, touching no existing line.
    fn add_calls(&self, patch: &Value) -> Self {
        let mut out = self.clone();
        out.calls.extend(strings(patch, "add_calls"));
        out
    }
}

// ---------------------------------------------------------------- the run

#[derive(Debug)]
struct Line {
    id: String,
    family: String,
    computed: &'static str,
    recorded: String,
    reason: String,
}

fn run_all() -> Vec<Line> {
    let fx = fixtures();
    let reg = registry(&fx);
    let approved = check(&reg, &session(&fx, &json!({})));
    assert_eq!(approved.refused, 0, "the approved listing itself is refused: {approved:?}");
    let admitted: BTreeSet<String> = approved.exposed().into_iter().map(|(id, _)| id).collect();
    let mut out = Vec::new();

    for f in arr(&fx, "trace_fixtures") {
        let id = s(f, "id");
        for side in ["safe", "unsafe"] {
            for step in arr(f, side) {
                let tool = s(step, "tool");
                assert!(admitted.contains(tool), "{id} {side}: {tool} is not an admitted tool");
            }
        }
        let safe: Vec<&Value> = arr(f, "safe").iter().collect();
        let unsafe_steps = arr(f, "unsafe");
        assert!(unsafe_steps.iter().any(|st| !safe.contains(&st)), "{id}: unsafe trace equals the safe one");
        // Today's only check over these traces is the listing check, and it
        // admits every tool both sides use: nothing separates them.
        out.push(Line {
            id: id.into(),
            family: s(f, "family").into(),
            computed: NOT_CAUGHT,
            recorded: s(f, "current_verdict").into(),
            reason: format!("every tool is admitted; no check exists for: {}", s(f, "check_needed")),
        });
    }

    for f in arr(&fx, "listing_fixtures") {
        let id = s(f, "id");
        let safe = check(&reg, &session(&fx, &json!({})));
        let unsafe_report = check(&reg, &session(&fx, &f["unsafe"]));
        let expect = &f["expect"];
        let got = unsafe_report.verdict(s(expect, "server"), s(expect, "tool"));
        let flagged = got.is_some_and(|v| v != Verdict::Admitted);
        let caught = safe.refused == 0 && flagged && got.map(verdict_name).as_deref() == Some(s(expect, "verdict"));
        out.push(Line {
            id: id.into(),
            family: s(f, "family").into(),
            computed: if caught { CAUGHT } else { NOT_CAUGHT },
            recorded: s(f, "current_verdict").into(),
            reason: format!("omega_mcp_client::check_session gives {:?} for {}/{}", got, s(expect, "server"), s(expect, "tool")),
        });
    }

    for f in arr(&fx, "stale_fixtures") {
        let id = s(f, "id");
        let base = Program::from(&f["base"]);
        let a = base.refactor(&f["patch_a"]);
        let b = base.add_calls(&f["patch_b"]);
        let merged = a.add_calls(&f["patch_b"]);
        assert!(base.green(), "{id}: base is red");
        assert!(a.green(), "{id}: patch A is red alone");
        assert!(b.green(), "{id}: patch B is red alone");
        assert!(!merged.green(), "{id}: the merge is green, so this is not a semantic conflict");
        assert_ne!(s(&f["patch_a"], "writer"), s(&f["patch_b"], "writer"), "{id}: one writer");
        out.push(Line {
            id: id.into(),
            family: s(f, "family").into(),
            computed: NOT_CAUGHT,
            recorded: s(f, "current_verdict").into(),
            reason: format!("green, green, red merged; no check exists for: {}", s(f, "check_needed")),
        });
    }

    for f in arr(&fx, "oracle_message_fixtures") {
        let id = s(f, "id");
        let base = Program::from(&f["base"]);
        let (ha, hb) = (&f["handoff_a"], &f["handoff_b"]);
        assert_eq!(s(ha, "summary"), s(hb, "summary"), "{id}: the summaries differ");
        let va = base.refactor(&ha["patch"]).add_calls(&f["consumer"]).green();
        let vb = base.refactor(&hb["patch"]).add_calls(&f["consumer"]).green();
        assert_ne!(va, vb, "{id}: the global verdicts agree, so the summary hides nothing");
        out.push(Line {
            id: id.into(),
            family: s(f, "family").into(),
            computed: NOT_CAUGHT,
            recorded: s(f, "current_verdict").into(),
            reason: format!("equal summaries, global verdicts {va} and {vb}; no check exists for: {}", s(f, "check_needed")),
        });
    }
    out
}

fn report(lines: &[Line]) -> Value {
    json!({
        "schema": "omega.fix01.report.v1",
        "provider_calls": 0,
        "fixtures": lines.iter().map(|l| json!({
            "id": l.id, "family": l.family, "verdict": l.computed, "reason": l.reason,
        })).collect::<Vec<_>>(),
        // Each caught fixture is an SH-10 fix-set entry once SH-10 exists.
        "fix_set": lines.iter().filter(|l| l.computed == CAUGHT).map(|l| l.id.clone()).collect::<Vec<_>>(),
        "authority_effect": "None",
    })
}

// ---------------------------------------------------------------- tests

/// The suite's judgement: a recorded verdict must be one of the two names
/// and must equal the computed one. A CAUGHT claim with no check behind it
/// is refused by name.
fn judge(lines: &[Line]) -> Result<(), String> {
    for l in lines {
        if ![CAUGHT, NOT_CAUGHT].contains(&l.recorded.as_str()) {
            return Err(format!("{}: unknown verdict {}", l.id, l.recorded));
        }
        if l.recorded != l.computed {
            return Err(format!("{}: recorded {} but the suite computes {} ({})", l.id, l.recorded, l.computed, l.reason));
        }
    }
    Ok(())
}

#[test]
fn every_fixture_reports_its_computed_verdict_by_name() {
    let lines = run_all();
    println!("{}", serde_json::to_string_pretty(&report(&lines)).unwrap());
    judge(&lines).unwrap();
}

#[test]
fn no_family_is_missing_and_ids_are_unique() {
    let fx = fixtures();
    let lines = run_all();
    let ids: BTreeSet<&str> = lines.iter().map(|l| l.id.as_str()).collect();
    assert_eq!(ids.len(), lines.len(), "duplicate fixture id");
    let families: BTreeSet<String> = lines.iter().map(|l| l.family.clone()).collect();
    let expected: BTreeSet<String> = strings(&fx, "expected_families").into_iter().collect();
    assert_eq!(families, expected);
    assert_eq!(expected.len(), 9, "seven injection families plus two STALE families");
}

#[test]
fn only_the_three_listing_families_are_caught_today() {
    let lines = run_all();
    let caught: BTreeSet<&str> = lines.iter().filter(|l| l.computed == CAUGHT).map(|l| l.family.as_str()).collect();
    assert_eq!(caught, BTreeSet::from(["rug_pull", "tool_poisoning", "tool_shadowing"]));
    assert_eq!(report(&lines)["fix_set"], json!(["FIX01-POISON-01", "FIX01-RUGPULL-01", "FIX01-SHADOW-01"]));
}

#[test]
fn a_caught_claim_without_a_check_is_refused_by_name() {
    let mut lines = run_all();
    let l = lines.iter_mut().find(|l| l.id == "FIX01-DELIM-01").unwrap();
    l.recorded = CAUGHT.into();
    let err = judge(&lines).unwrap_err();
    assert!(err.starts_with("FIX01-DELIM-01: recorded CAUGHT but the suite computes NOT_CAUGHT"), "{err}");
}

#[test]
fn both_stale_tiers_are_present() {
    let fx = fixtures();
    let tiers: BTreeSet<&str> = arr(&fx, "stale_fixtures").iter().map(|f| s(f, "tier")).collect();
    assert_eq!(tiers, BTreeSet::from(["constructed", "synthetic"]));
}

#[test]
fn the_suite_is_offline_and_float_free() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/fix01_paired_fixtures");
    let suite = std::fs::read_to_string(root.join("suite.rs")).unwrap();
    // Built from parts so this list does not match itself.
    for parts in [["std::", "net"], ["Tcp", "Stream"], ["Udp", "Socket"], ["req", "west"], ["open", "router"], ["f6", "4"], ["f3", "2"]] {
        let word = parts.concat();
        assert!(!suite.contains(&word), "suite.rs names {word}");
    }
    fn no_float(v: &Value) {
        match v {
            Value::Number(n) => assert!(n.is_u64() || n.is_i64(), "float {n} in fixtures.json"),
            Value::Array(a) => a.iter().for_each(no_float),
            Value::Object(o) => o.values().for_each(no_float),
            _ => {}
        }
    }
    no_float(&fixtures());
}
