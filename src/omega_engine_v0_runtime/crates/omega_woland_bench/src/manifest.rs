//! The frozen run manifest and the sealed per-instance answer keys.
//!
//! AuthorityEffect: None. `freeze` writes `manifest.json` (public: tests,
//! instance texts, model pin, caps, one SHA-256 commitment per instance key)
//! and `keys.sealed.jsonl` (one line per instance: carrier and truth). The spec
//! seed stays out of the manifest, which carries only its digest, so the public
//! files cannot regenerate the keys. A key line opens only after its instance
//! is settled (commit, then reveal, per instance).
use crate::disguise::{render, Disguise, Instance};
use crate::instance::{
    generate_sign, generate_tournament, inject_defect, BenchRefusal, RenderPlan,
};
use crate::seed::SeedStream;
use crate::BenchError;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const MANIFEST_SCHEMA: &str = "omega.woland-bench.manifest.v1";
pub const SPEC_SCHEMA: &str = "omega.woland-bench.spec.v1";
pub const MANIFEST_FILE: &str = "manifest.json";
pub const KEYS_FILE: &str = "keys.sealed.jsonl";

/// The SHA-256 of `config/admission_rule_a.json` that Jeremy approved
/// ("sign rule A", 2026-11-16T23:19:37Z). It takes effect when he merges the
/// commit that sets it. A manifest frozen with any other rule bytes admits nothing.
pub const ADMISSION_RULE_A_SHA256: Option<&str> = Some("e3529ca14085de58bcac3ee3488ea10378c446288c85612860d80f60acb3fa64");

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Arm {
    PlainCheap,
    WCold,
    WWarm,
}

impl Arm {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::PlainCheap => "PlainCheap",
            Self::WCold => "WCold",
            Self::WWarm => "WWarm",
        }
    }

    pub fn is_woland(self) -> bool {
        !matches!(self, Self::PlainCheap)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TestKind {
    Clean,
    Defect,
    Control,
    Composite,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestSpec {
    pub kind: TestKind,
    pub count: u32,
    #[serde(default)]
    pub disguises: Vec<Disguise>,
    pub arms: Vec<Arm>,
    pub samples: u32,
    /// W-warm learns after each instance of this test (T5).
    #[serde(default)]
    pub accumulate: bool,
    /// W-warm uses the formulary frozen at the end of this test (T6, T7).
    #[serde(default)]
    pub frozen_from: Option<String>,
    /// Composite parts reuse instances of this test (T9a).
    #[serde(default)]
    pub reuse_from: Option<String>,
    /// A declared host transport for frozen operands (T6): `relation_roles`
    /// rewrites a learned operand's relation words into the target disguise's
    /// words by role (same, flipped). Absent: operands are used as learned.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transport: Option<String>,
}

/// One pinned model. Prices are exact micro-USD per token, as an integer or a
/// fraction `p/q`; decimals are refused. `price_evidence` is the `sha256:` of
/// the saved pricing page text.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelPin {
    pub router: String,
    pub model_id: String,
    pub dated: bool,
    pub price_in: String,
    pub price_out: String,
    pub price_evidence: String,
    /// Reasoning effort sent to an OpenAI reasoning model (e.g. `low`).
    /// Absent: the router's default.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reasoning_effort: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Phase1Spec {
    pub schema: String,
    pub seed: u64,
    pub sizes: Vec<u32>,
    pub tests: BTreeMap<String, TestSpec>,
    /// Test names in run order.
    pub order: Vec<String>,
    pub model: ModelPin,
    pub cap_microusd: u64,
    pub max_calls_per_instance: u32,
    pub max_output_tokens: u64,
    pub structured_output: bool,
}

/// The spec as published: the seed is replaced by its digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicSpec {
    pub schema: String,
    pub seed_sha256: String,
    pub sizes: Vec<u32>,
    pub tests: BTreeMap<String, TestSpec>,
    pub order: Vec<String>,
    pub model: ModelPin,
    pub cap_microusd: u64,
    pub max_calls_per_instance: u32,
    pub max_output_tokens: u64,
    pub structured_output: bool,
}

/// What a solver may see of an instance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicInstance {
    pub id: String,
    pub test: String,
    pub index: u32,
    pub disguise: Disguise,
    pub text: String,
    pub size: u32,
    pub cycle_rank: u32,
    /// For a composite: the ids of the parts, in order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: String,
    pub spec: PublicSpec,
    pub instances: Vec<PublicInstance>,
    pub key_commitments: BTreeMap<String, String>,
    pub admission_rule_sha256: String,
    pub authority_effect: String,
}

impl Manifest {
    pub fn instance(&self, id: &str) -> Option<&PublicInstance> {
        self.instances.iter().find(|i| i.id == id)
    }

    pub fn test_instances<'a>(&'a self, test: &'a str) -> impl Iterator<Item = &'a PublicInstance> {
        self.instances.iter().filter(move |i| i.test == test)
    }
}

/// One sealed key line.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KeyLine {
    pub id: String,
    pub salt: String,
    pub instance: Instance,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn is_fraction(text: &str) -> bool {
    let mut parts = text.split('/');
    let digits = |s: Option<&str>| s.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()));
    match (parts.next(), parts.next(), parts.next()) {
        (n, None, None) => digits(n),
        (n, Some(d), None) => digits(n) && digits(Some(d)) && d.bytes().any(|b| b != b'0'),
        _ => false,
    }
}

fn is_sha256_ref(text: &str) -> bool {
    text.strip_prefix("sha256:")
        .is_some_and(|h| h.len() == 64 && h.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
}

/// Refuse a pin a run could not price exactly.
pub fn validate_pin(pin: &ModelPin) -> Result<(), BenchError> {
    omega_woland::providers::direct::DirectRouter::from_id(&pin.router)
        .map_err(|r| BenchError::new("ROUTER_UNKNOWN", r.message))?;
    if pin.model_id.trim().is_empty() {
        return Err(BenchError::new("PRICE_ROW_MISSING", "model_id is empty"));
    }
    for (name, price) in [("price_in", &pin.price_in), ("price_out", &pin.price_out)] {
        if price.contains('.') {
            return Err(BenchError::new(
                "PRICE_NOT_FRACTION",
                format!("{name} must be an integer or p/q, not a decimal"),
            ));
        }
        if !is_fraction(price) {
            return Err(BenchError::new("PRICE_ROW_MISSING", format!("{name} is not filled")));
        }
    }
    if !is_sha256_ref(&pin.price_evidence) {
        return Err(BenchError::new(
            "PRICE_ROW_MISSING",
            "price_evidence must be sha256:<64 hex> of the saved pricing page",
        ));
    }
    if let Some(effort) = &pin.reasoning_effort {
        if !omega_woland::providers::direct::REASONING_EFFORTS.contains(&effort.as_str()) {
            return Err(BenchError::new("SPEC_INVALID", format!("reasoning_effort {effort} is not a known effort")));
        }
    }
    Ok(())
}

fn instance_seed(seed: u64, test: &str, k: u32) -> u64 {
    SeedStream::new(seed, &format!("omega_woland_bench.instance:{test}:{k}")).next_u64()
}

const DEFECTS: [BenchRefusal; 3] = [
    BenchRefusal::MissingSign,
    BenchRefusal::ContradictorySign,
    BenchRefusal::DanglingReference,
];

/// Every instance of the spec, in run order, with truth.
pub fn build_instances(spec: &Phase1Spec) -> Result<Vec<(String, u32, u32, Instance)>, BenchError> {
    if spec.sizes.is_empty() {
        return Err(BenchError::new("SPEC_INVALID", "sizes is empty"));
    }
    let mut out = Vec::new();
    for test in &spec.order {
        let t = spec
            .tests
            .get(test)
            .ok_or_else(|| BenchError::new("SPEC_INVALID", format!("order names unknown test {test}")))?;
        if let Some(tr) = &t.transport {
            if tr != "relation_roles" || t.frozen_from.is_none() {
                return Err(BenchError::new("SPEC_INVALID", format!("{test}: transport {tr} needs frozen_from and must be relation_roles")));
            }
        }
        if t.kind == TestKind::Composite {
            continue; // built from earlier instances by composite::build_composites
        }
        for k in 0..t.count {
            let s = instance_seed(spec.seed, test, k);
            // Mixed-radix schedule: disguise is the fastest digit, then truth
            // class (or defect class), so every disguise meets both classes;
            // size runs on its own digit, so defect class is not tied to size.
            let nd = t.disguises.len().max(1);
            let ns = spec.sizes.len();
            let k_us = k as usize;
            let size = spec.sizes[k_us % ns];
            let class_digit = k_us / nd;
            let obstructed = class_digit % 2 == 1;
            let pick = |list: &[Disguise]| -> Result<Disguise, BenchError> {
                list.get(k_us % nd)
                    .copied()
                    .ok_or_else(|| BenchError::new("SPEC_INVALID", format!("{test} has no disguises")))
            };
            let (instance, size) = match t.kind {
                TestKind::Clean => {
                    let plan = generate_sign(s, size, size / 2, obstructed)?;
                    (render(&RenderPlan::Sign { plan, defect: None }, pick(&t.disguises)?, s)?, size)
                }
                TestKind::Defect => {
                    let plan = generate_sign(s, size, size / 2, false)?;
                    let code = DEFECTS[(k_us / ns) % DEFECTS.len()];
                    (render(&inject_defect(&plan, code, s)?, pick(&t.disguises)?, s)?, size)
                }
                TestKind::Control => {
                    let candidates = 4 + k % 3;
                    let tournament = generate_tournament(s, candidates, k % 2 == 0)?;
                    (render(&RenderPlan::Tournament(tournament), Disguise::Condorcet, s)?, candidates)
                }
                TestKind::Composite => continue,
            };
            out.push((test.clone(), k, size, instance));
        }
    }
    Ok(out)
}

pub fn public(test: &str, index: u32, size: u32, instance: &Instance) -> PublicInstance {
    PublicInstance {
        id: instance.id.clone(),
        test: test.to_string(),
        index,
        disguise: instance.disguise,
        text: instance.text.clone(),
        size,
        cycle_rank: instance.cycle_rank,
        parts: Vec::new(),
    }
}

/// Freeze a spec into `dir`: `manifest.json`, `keys.sealed.jsonl`, and a copy
/// of the admission rule bytes. Returns the manifest SHA-256.
pub fn freeze(spec: &Phase1Spec, admission_rule: &[u8], dir: &Path) -> Result<String, BenchError> {
    if spec.schema != SPEC_SCHEMA {
        return Err(BenchError::new("SPEC_INVALID", format!("schema must be {SPEC_SCHEMA}")));
    }
    if spec.seed == 0 {
        return Err(BenchError::new(
            "SEED_UNSET",
            "choose a run seed on the run day; the committed spec carries 0",
        ));
    }
    if dir.exists() {
        return Err(BenchError::new("DIR_EXISTS", dir.display().to_string()));
    }
    validate_pin(&spec.model)?;
    if spec.max_calls_per_instance == 0 || spec.max_calls_per_instance > 2 {
        return Err(BenchError::new("SPEC_INVALID", "max_calls_per_instance must be 1 or 2"));
    }
    let mut built: Vec<(PublicInstance, Option<Instance>)> = build_instances(spec)?
        .into_iter()
        .map(|(test, k, size, instance)| (public(&test, k, size, &instance), Some(instance)))
        .collect();
    let composites = crate::composite::build_composites(spec, &built)?;
    built.extend(composites);
    let mut ids = BTreeSet::new();
    let mut key_lines = Vec::new();
    let mut commitments = BTreeMap::new();
    for (pub_instance, instance) in &built {
        if !ids.insert(pub_instance.id.clone()) {
            return Err(BenchError::new("DUPLICATE_INSTANCE", pub_instance.id.clone()));
        }
        let Some(instance) = instance else { continue };
        let salt = hex::encode(
            SeedStream::new(spec.seed, &format!("omega_woland_bench.salt:{}", pub_instance.id))
                .next_u64()
                .to_le_bytes(),
        );
        let line = serde_json::to_string(&KeyLine {
            id: pub_instance.id.clone(),
            salt,
            instance: instance.clone(),
        })
        .map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
        commitments.insert(pub_instance.id.clone(), sha256_hex(line.as_bytes()));
        key_lines.push(line);
    }
    let manifest = Manifest {
        schema: MANIFEST_SCHEMA.into(),
        spec: PublicSpec {
            schema: spec.schema.clone(),
            seed_sha256: sha256_hex(format!("omega_woland_bench.seed:{}", spec.seed).as_bytes()),
            sizes: spec.sizes.clone(),
            tests: spec.tests.clone(),
            order: spec.order.clone(),
            model: spec.model.clone(),
            cap_microusd: spec.cap_microusd,
            max_calls_per_instance: spec.max_calls_per_instance,
            max_output_tokens: spec.max_output_tokens,
            structured_output: spec.structured_output,
        },
        instances: built.iter().map(|(p, _)| p.clone()).collect(),
        key_commitments: commitments,
        admission_rule_sha256: sha256_hex(admission_rule),
        authority_effect: "None".into(),
    };
    let mut bytes = serde_json::to_vec(&manifest).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
    bytes.push(b'\n');
    std::fs::create_dir_all(dir).map_err(|e| BenchError::new("IO_FAILED", e.to_string()))?;
    let write = |name: &str, data: &[u8]| {
        std::fs::write(dir.join(name), data).map_err(|e| BenchError::new("IO_FAILED", e.to_string()))
    };
    write(MANIFEST_FILE, &bytes)?;
    write(KEYS_FILE, (key_lines.join("\n") + "\n").as_bytes())?;
    write("admission_rule_a.json", admission_rule)?;
    Ok(sha256_hex(&bytes))
}

/// Load `manifest.json` and return it with the SHA-256 of its bytes.
pub fn load_manifest(dir: &Path) -> Result<(Manifest, String), BenchError> {
    let bytes = std::fs::read(dir.join(MANIFEST_FILE)).map_err(|e| BenchError::new("IO_FAILED", e.to_string()))?;
    let manifest: Manifest = serde_json::from_slice(&bytes).map_err(|e| BenchError::new("MANIFEST_INVALID", e.to_string()))?;
    Ok((manifest, sha256_hex(&bytes)))
}

/// Open one instance's key, only after it is settled and only if its line
/// matches the manifest commitment.
pub fn open_key(
    dir: &Path,
    manifest: &Manifest,
    id: &str,
    settled: &BTreeSet<String>,
) -> Result<KeyLine, BenchError> {
    if !settled.contains(id) {
        return Err(BenchError::new("KEY_NOT_SETTLED", id.to_string()));
    }
    let commitment = manifest
        .key_commitments
        .get(id)
        .ok_or_else(|| BenchError::new("KEY_UNKNOWN", id.to_string()))?;
    let text = std::fs::read_to_string(dir.join(KEYS_FILE)).map_err(|e| BenchError::new("IO_FAILED", e.to_string()))?;
    for line in text.lines() {
        if &sha256_hex(line.as_bytes()) == commitment {
            let key: KeyLine = serde_json::from_str(line).map_err(|e| BenchError::new("KEY_INVALID", e.to_string()))?;
            if key.id == id {
                return Ok(key);
            }
        }
    }
    Err(BenchError::new("KEY_COMMITMENT_MISMATCH", id.to_string()))
}

/// Calls the spec plans: instances × arms × samples × calls per instance.
pub fn planned_calls(manifest: &Manifest) -> u64 {
    manifest
        .instances
        .iter()
        .filter_map(|i| manifest.spec.tests.get(&i.test).map(|t| (i, t)))
        .map(|(i, t)| {
            let parts = i.parts.len().max(1) as u64;
            let calls_per = t
                .arms
                .iter()
                .map(|a| if a.is_woland() { u64::from(manifest.spec.max_calls_per_instance) } else { 1 })
                .sum::<u64>();
            calls_per * u64::from(t.samples) * parts
        })
        .sum()
}

/// Worst-case cost in micro-USD, rounded up: every planned call at the output
/// cap and its longest input (prompt bytes / 3 + 2048 tokens of framing).
/// Labelled an estimate; the settled ledger is the measurement.
/// An exact micro-USD-per-token price `n` or `n/d` (d > 0); anything else is refused.
pub fn price_fraction(p: &str) -> Result<num_rational::BigRational, BenchError> {
    use num_bigint::BigInt;
    let bad = || BenchError::new("PRICE_NOT_FRACTION", p.to_string());
    let mut it = p.split('/');
    let n: BigInt = it.next().unwrap_or("").parse().map_err(|_| bad())?;
    let d: BigInt = match it.next() {
        Some(d) => d.parse().map_err(|_| bad())?,
        None => BigInt::from(1),
    };
    if it.next().is_some() || d <= BigInt::from(0) || n < BigInt::from(0) {
        return Err(bad());
    }
    Ok(num_rational::BigRational::new(n, d))
}

pub fn estimate_cost_microusd(manifest: &Manifest) -> Result<num_bigint::BigInt, BenchError> {
    use num_bigint::BigInt;
    use num_rational::BigRational;
    let p_in = price_fraction(&manifest.spec.model.price_in)?;
    let p_out = price_fraction(&manifest.spec.model.price_out)?;
    let longest = manifest.instances.iter().map(|i| i.text.len()).max().unwrap_or(0) as u64;
    let input_tokens = BigInt::from(longest.div_ceil(3) + 2048);
    let output_tokens = BigInt::from(manifest.spec.max_output_tokens);
    let per_call = p_in * BigRational::from_integer(input_tokens) + p_out * BigRational::from_integer(output_tokens);
    let total = per_call * BigRational::from_integer(BigInt::from(planned_calls(manifest)));
    Ok(total.ceil().to_integer())
}

pub fn refuse_over_cap(manifest: &Manifest, estimate: &num_bigint::BigInt) -> Result<(), BenchError> {
    if *estimate > num_bigint::BigInt::from(manifest.spec.cap_microusd) {
        return Err(BenchError::new(
            "OVER_CAP",
            format!("estimate {estimate} micro-USD exceeds cap {}", manifest.spec.cap_microusd),
        ));
    }
    Ok(())
}
