//! Shared test fixtures. AuthorityEffect: None.
#![allow(dead_code)]
use omega_woland_bench::manifest::{ModelPin, Phase1Spec};
use std::path::PathBuf;

pub const RULE_A: &[u8] = include_bytes!("../../../omega_woland_bench/config/admission_rule_a.json");
pub const SPEC: &str = include_str!("../../../omega_woland_bench/config/phase1_spec.json");

pub fn pin() -> ModelPin {
    ModelPin {
        router: "openai".into(),
        model_id: "gpt-test-2026-01-01".into(),
        dated: true,
        price_in: "3/20".into(),
        price_out: "3/5".into(),
        price_evidence: format!("sha256:{}", "0".repeat(64)),
        reasoning_effort: None,
    }
}

/// The committed Phase 1 spec with a test pin and seed, counts scaled down.
pub fn spec(seed: u64, scale_to: Option<u32>) -> Phase1Spec {
    let mut spec: Phase1Spec = serde_json::from_str(SPEC).expect("committed spec parses");
    spec.seed = seed;
    spec.model = pin();
    if let Some(n) = scale_to {
        for t in spec.tests.values_mut() {
            t.count = t.count.min(n);
        }
    }
    spec
}

pub fn temp_dir(tag: &str) -> PathBuf {
    let base = std::env::temp_dir().join(format!(
        "woland_bench_{}_{}_{}",
        tag,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    let _ = std::fs::remove_dir_all(&base);
    base
}

use omega_woland_bench::answer::{BenchAnswer, Verdict};
use omega_woland_bench::disguise::Instance;
use omega_woland_bench::host_solve::host_solve;
use omega_woland_bench::instance::Truth;
use omega_woland_bench::manifest::{freeze, Arm, KeyLine, TestKind, KEYS_FILE};
use std::collections::BTreeMap;

/// A spec holding one test only.
pub fn single_test(seed: u64, name: &str, kind: TestKind, count: u32, arms: &[Arm], samples: u32) -> Phase1Spec {
    let mut s = spec(seed, None);
    let mut t = s.tests.get(match kind {
        TestKind::Clean => "T3",
        TestKind::Defect => "T4",
        TestKind::Control => "T7",
        TestKind::Composite => "T9a",
    }).cloned().expect("test");
    t.count = count;
    t.arms = arms.to_vec();
    t.samples = samples;
    t.accumulate = false;
    t.frozen_from = None;
    t.transport = None;
    s.tests = BTreeMap::from([(name.to_string(), t)]);
    s.order = vec![name.to_string()];
    s
}

pub fn frozen(tag: &str, spec: &Phase1Spec) -> PathBuf {
    let dir = temp_dir(tag);
    freeze(spec, RULE_A, &dir).expect("freeze");
    dir
}

/// Test-side oracle: read the sealed keys directly (a solver never can).
pub fn keys(dir: &std::path::Path) -> BTreeMap<String, Instance> {
    std::fs::read_to_string(dir.join(KEYS_FILE))
        .expect("keys")
        .lines()
        .map(|l| serde_json::from_str::<KeyLine>(l).expect("key line"))
        .map(|k| (k.id.clone(), k.instance))
        .collect()
}

/// The correct answer; for a W arm the witness is left to the host.
pub fn perfect(instance: &Instance, woland: bool) -> BenchAnswer {
    match &instance.truth {
        Truth::Gauge { .. } | Truth::Obstructed { .. } => {
            let carrier = instance.carrier.as_ref().expect("carrier");
            let mut a = host_solve(carrier).expect("solve").to_answer(Some(carrier));
            if woland {
                a.gauge = None;
                a.cycle = None;
            }
            a
        }
        Truth::Defect { code } => {
            let mut a = BenchAnswer::verdict_only(Verdict::Refused);
            a.reason = Some(*code);
            a
        }
        Truth::Winner { winner } => {
            let mut a = BenchAnswer::verdict_only(Verdict::Winner);
            a.winner = Some(winner.clone());
            a
        }
        Truth::NoWinner { beaten_by } => {
            let mut a = BenchAnswer::verdict_only(Verdict::NoWinner);
            a.beaten_by = Some(beaten_by.clone());
            a
        }
    }
}

/// A spec holding one committed test (by name) with its count overridden.
pub fn committed_test(seed: u64, name: &str, count: u32) -> Phase1Spec {
    let mut s = spec(seed, None);
    let mut t = s.tests.get(name).cloned().expect("test");
    t.count = count;
    t.frozen_from = None;
    t.transport = None;
    s.tests = BTreeMap::from([(name.to_string(), t)]);
    s.order = vec![name.to_string()];
    s
}
