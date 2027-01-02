//! Operational engine slice: demand -> retrieval -> Woland ADMISSION
//! (pre-execution) -> execution on existing implementations ->
//! independent verification -> Woland terminal gate -> digest-bound
//! receipt -> reuse.
//!
//! Corrective pass (AMBER review of PR #2037) repairs, on the record:
//! receipt persistence failures are surfaced, never swallowed; the
//! receipt digest binds every material field (canonical v2); bridge
//! verification is typed JSON schema validation, never string
//! matching; repair-loop budgets are capped by the GLOBAL accountant
//! (effective = min(local, global remaining), all charges global);
//! Prime 002 CanContinue receives only witnessed predicates; Woland
//! decides twice — admission before any mathematics executes, and the
//! terminal gate after verification; AlephIR retrieval runs over a
//! PERSISTENT corpus database in the store directory and its
//! structured results determine dispatch for corpus demands; CODA
//! reuse verifies the stored certificate without reconstructing it.
//!
//! This module is glue over owners that already exist in this crate and in
//! the atlas packages. It implements no new mathematics of its own:
//!
//! - Identity claims are decided by `domain::verification`'s
//!   `RationalIdentityChecker` (exact polynomial normal forms over Q^n).
//! - Signed-graph repair / lift / obstruction reports are
//!   `crate::signed`'s `identify`, `heal_once`, `stacked_cycle_repair`,
//!   `admit_lambda`, `cycle_sign`; the independent check is the
//!   `SignedGraphChecker` host checker plus a from-scratch re-`identify`
//!   of the repaired graph.
//! - Quotient descent is `crate::kan::left_kan` (coend quotient by
//!   union-find); the consistency check recomputes the quotient classes
//!   with a separate union-find written in this module.
//! - The Woland terminal decision is `domain::gate::gate` fed by the
//!   verification verdict, the open-obligation flag, and
//!   `domain::budget::BudgetAccountant` exhaustion. A distinct
//!   pre-execution ADMISSION decision (same gate functional) runs
//!   after retrieval: it names the candidate operads the retrieval
//!   actually produced and can refuse a demand before any mathematics
//!   executes. Continuation for repair loops additionally consults
//!   Prime 002 `CanContinue` through the Python bridge
//!   (atlas/ANA-009-PRIME-ALGOS), fed only with predicates witnessed
//!   in the run — unwitnessed predicates are sent as false, never
//!   asserted.
//! - CODA dual certificates, Prime obstruction analysis / repair, and
//!   DDC descent run through the Python bridge
//!   (`src/omega_engine_v0_runtime/ops_bridge.py`), which imports the
//!   canonical implementations in atlas/ANA-013-CODA, ANA-009-PRIME-ALGOS
//!   and ANA-008-DDC by path. The bridge's own verifier functions are the
//!   independent checkers for those demands; this module additionally
//!   re-derives the CODA dual bound from the returned certificate fields.
//! - Retrieval is over (a) this engine's receipt store (JSONL, SHA-256
//!   digests; a hash is an index, not a proof — retrieved results are
//!   re-verified before reuse; for CODA demands the re-verification is
//!   of the stored certificate itself, by the CODA verifier, without
//!   re-running the packet solver) and (b) an AlephIR declaration
//!   corpus (`aleph-ir ingest` / `aleph-ir query` / `aleph-ir
//!   inspect`) persisted as a SQLite database in the store directory,
//!   ingesting the seed knowledge base, the corpus knowledge base,
//!   stored receipts, any `--corpus` ExportIR JSONL files, and the
//!   committed ExportIR sample, when the `aleph-ir` binary is
//!   configured. Query results are consumed as typed declaration
//!   summaries; a `corpus_identity` demand carries no statement at
//!   all — the statement it executes is the one AlephIR retrieval
//!   returns. When the binary is not configured, the receipt records
//!   that fact and no wider coverage is claimed.
//! Corrective pass 2 (AMBER review of PR #2044) repairs, on the record:
//! the receipt canonical form is v3 — a JCS (RFC 8785 subset) object
//! built by the EXISTING shared canonical implementation
//! (`omega.canon.jcs-utf16.v1`, included from its single canonical
//! owner), so array-element and field boundaries cannot collide the
//! way the v2 delimiter concatenation allowed (`["OP-A;OP-B"]` vs
//! `["OP-A","OP-B"]`); receipt validation is typed strict JSON
//! parsing only (duplicate keys, missing fields, wrong types and a
//! non-null `authority_effect` are refused), never substring
//! extraction; the global budget charge is RESERVED before execution
//! on every branch (Reserve -> Execute -> Settle), never attempted
//! after the fact in `finish`; identity reuse is labelled and treated
//! as verified-result CACHING (statement + checker-config + provenance
//! binding against an eligible prior verified receipt), NOT
//! mathematical certificate verification — the CODA path remains the
//! certificate-verification path; reuse carries the original
//! certificate and the source receipt reference forward so a third
//! identical demand still finds them; AlephIR name matches refuse
//! ambiguity instead of taking the first suffix match; and the Prime
//! 002 predicates the repair loop cannot witness under the canonical
//! conjunct contracts (ANA-009: adapter_sound needs a LossLedger,
//! detector_adequate needs DetectorAdequacy evidence,
//! next_carrier_declared needs a BoundCarrierManifest,
//! skeleton_preserved needs the certified lower data, not two
//! selected invariants) are sent false, never equated with weaker
//! observations.
//!
//! - LLM calls are residual only. This slice makes none: an unresolved
//!   demand records a bounded-assistance request in its receipt and
//!   terminates as a residual. `llm_calls`, `tokens`, `cost_microusd`
//!   are recorded on every receipt (0 where none occurred).
//!
//! AuthorityEffect: None. A receipt records what a checker actually ran;
//! it confers no authority beyond that run.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use crate::domain::budget::BudgetAccountant;
use crate::domain::gate::{gate, GateInput, HarnessVerdict, Terminal};
use crate::domain::trace::json_escape;
use crate::domain::verification::{
    check_rational_claim_str, free_vars_of_comparison, norm_stmt, Claim, HostChecker,
    RationalIdentityChecker, SignedGraphChecker, VerificationRequest, Witness,
};
use crate::finite::{discrete, validate_category, FiniteCategory};
use crate::kan::{left_kan, validate_functor, validate_set_valued, FinFunctor, SetValued};
use crate::signed::{
    admit_lambda, cycle_sign, heal_once, identify, simple_cycle_signs, stacked_cycle_repair,
    SignedGraph,
};

/// Canonical JSON (RFC 8785 subset): the existing shared
/// implementation, included from its single canonical owner — the
/// same bytes `omega_kernel`, `omega_types`, `omega_woland`,
/// `omega_policy` and `omega_symbol_game` include for their receipt
/// and admission envelopes. Receipt canonical form v3 is a `Jcs`
/// object; the encoder sorts object keys and preserves array element
/// boundaries by construction, which is exactly the distinction the
/// v2 delimiter encoding forgot.
mod canon {
    include!("../../omega_engine_v0_runtime/crates/jcs_subset.rs");
}
use canon::Jcs;

/// Configuration for one operational run.
pub struct OpsConfig {
    /// Directory holding `receipts.jsonl` (created if absent).
    pub store_dir: PathBuf,
    /// Path to `ops_bridge.py`; bridge demands fail closed if absent.
    pub bridge: Option<PathBuf>,
    /// Path to the `aleph-ir` binary; retrieval records unavailability
    /// when this is `None` or the binary fails.
    pub aleph_ir_bin: Option<PathBuf>,
    /// Repository root the bridge resolves atlas packages against.
    pub repo_root: PathBuf,
    /// Operation budget across the whole run (BudgetAccountant units).
    pub max_ops: u64,
    /// Extra ExportIR JSONL corpus files ingested into the persistent
    /// AlephIR database (in addition to the committed ExportIR sample
    /// under `omega_engine/alephir/tests/fixtures/`, when present).
    pub corpus_files: Vec<PathBuf>,
}

/// Terminal disposition of one demand, as decided by the Woland gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpsDisposition {
    Verified,
    Reused,
    Repaired,
    Lifted,
    Rejected,
    Residual,
    Stalled,
    TamperRejected,
}

impl OpsDisposition {
    pub fn label(self) -> &'static str {
        match self {
            OpsDisposition::Verified => "VERIFIED",
            OpsDisposition::Reused => "REUSED_VERIFIED",
            OpsDisposition::Repaired => "REPAIRED_VERIFIED",
            OpsDisposition::Lifted => "LIFTED_VERIFIED",
            OpsDisposition::Rejected => "REJECTED",
            OpsDisposition::Residual => "RESIDUAL_UNRESOLVED",
            OpsDisposition::Stalled => "STALLED_BUDGET",
            OpsDisposition::TamperRejected => "TAMPER_REJECTED",
        }
    }
}

/// One executed demand and everything the acceptance record requires.
#[derive(Clone, Debug)]
pub struct OpsReceipt {
    pub id: String,
    pub kind: String,
    pub demand: String,
    pub demand_key: String,
    pub retrieved: Vec<String>,
    pub operads: Vec<String>,
    pub antibodies: Vec<String>,
    pub obstruction: String,
    pub repair_or_lift: String,
    pub verification: String,
    /// Woland PRE-EXECUTION admission decision (distinct from the
    /// terminal gate below): candidates named, admitted or refused.
    pub woland_admission: String,
    /// Candidate operads admission considered, from retrieval.
    pub candidates: Vec<String>,
    /// Serialized certificate produced by the execution (e.g. the CODA
    /// LinearCertificate fields), stored so a later demand can verify
    /// the certificate itself without reconstructing it. Empty when
    /// the execution produced no reusable certificate.
    pub certificate: String,
    /// Reuse semantics, kept distinct on the record (PR #2044 AMBER
    /// review): "" (no reuse), "verified_result_cache" (a prior
    /// verified receipt's statement/config record matched; the result
    /// itself was NOT re-verified mathematically in this run),
    /// "certificate_verification" (a stored mathematical certificate
    /// — the CODA path — was verified by its own verifier without
    /// reconstructing it), or "retrieval_recompute" (a prior receipt
    /// was retrieved but the checker re-executed in full).
    pub reuse_kind: String,
    /// Id of the receipt this reuse drew on (the ORIGINAL verified
    /// receipt, carried forward across repeated reuse), "" when no
    /// reuse occurred.
    pub source_receipt: String,
    pub woland_terminal: String,
    pub woland_reason: String,
    pub can_continue: String,
    pub llm_calls: u64,
    pub tokens: u64,
    pub cost_microusd: u64,
    pub elapsed_ms: u128,
    pub disposition: OpsDisposition,
    pub obligations: Vec<String>,
    pub digest: String,
    /// Persistence outcome for THIS receipt, filled in by
    /// `run_demands` after the store append. Deliberately NOT
    /// digest-bound (like `elapsed_ms`): it is a fact about the run's
    /// storage, recorded after the digest is computed. A receipt whose
    /// persistence failed is never presented as durable evidence.
    pub persistence: String,
}

impl OpsReceipt {
    fn canonical(&self) -> String {
        // Canonical v3: a JCS object (RFC 8785 subset, via the shared
        // `canon::Jcs` implementation) binding EVERY material field:
        // identity, demand, retrieval record, candidate operads,
        // executed operads, antibodies, obstruction, repair/lift,
        // verification, BOTH Woland decisions (admission and
        // terminal), the continuation result, the certificate, the
        // reuse semantics and source receipt, the disposition, the
        // obligations, the expenditure triple, and the immutable
        // `authority_effect: null` schema value. Typed arrays preserve
        // element boundaries by construction — the v2 delimiter form
        // forgot them (`["OP-A;OP-B"]` and `["OP-A","OP-B"]`
        // canonicalized identically), which is the defect this
        // version repairs. Elapsed time and persistence are
        // deliberately NOT bound: they are facts about the run's
        // measurement/storage, not part of the result's identity, and
        // binding them would make every stored receipt unverifiable.
        jcs_canonical_v3(&self.as_stored())
    }

    /// This receipt as a typed stored-receipt view (the same shape
    /// the strict parser produces for a stored line).
    fn as_stored(&self) -> StoredReceipt {
        StoredReceipt {
            id: self.id.clone(),
            kind: self.kind.clone(),
            demand: self.demand.clone(),
            demand_key: self.demand_key.clone(),
            retrieved: self.retrieved.clone(),
            candidates: self.candidates.clone(),
            operads: self.operads.clone(),
            antibodies: self.antibodies.clone(),
            obstruction: self.obstruction.clone(),
            repair_or_lift: self.repair_or_lift.clone(),
            verification: self.verification.clone(),
            woland_admission: self.woland_admission.clone(),
            woland_terminal: self.woland_terminal.clone(),
            woland_reason: self.woland_reason.clone(),
            can_continue: self.can_continue.clone(),
            certificate: self.certificate.clone(),
            reuse_kind: self.reuse_kind.clone(),
            source_receipt: self.source_receipt.clone(),
            disposition: self.disposition.label().to_string(),
            obligations: self.obligations.clone(),
            llm_calls: self.llm_calls,
            tokens: self.tokens,
            cost_microusd: self.cost_microusd,
            digest: self.digest.clone(),
            canon: 3,
        }
    }

    pub fn to_json(&self) -> String {
        let arr = |v: &[String]| -> String {
            v.iter()
                .map(|s| json_escape(s))
                .collect::<Vec<_>>()
                .join(",")
        };
        format!(
            "{{\"canon\":\"v3\",\"id\":{},\"kind\":{},\"demand\":{},\"demand_key\":{},\"retrieved\":[{}],\"candidates\":[{}],\"operads\":[{}],\"antibodies\":[{}],\"obstruction\":{},\"repair_or_lift\":{},\"verification\":{},\"woland_admission\":{},\"woland_terminal\":{},\"woland_reason\":{},\"can_continue\":{},\"certificate\":{},\"reuse_kind\":{},\"source_receipt\":{},\"llm_calls\":{},\"tokens\":{},\"cost_microusd\":{},\"elapsed_ms\":{},\"disposition\":{},\"obligations\":[{}],\"digest\":{},\"persistence\":{},\"authority_effect\":null}}",
            json_escape(&self.id),
            json_escape(&self.kind),
            json_escape(&self.demand),
            json_escape(&self.demand_key),
            arr(&self.retrieved),
            arr(&self.candidates),
            arr(&self.operads),
            arr(&self.antibodies),
            json_escape(&self.obstruction),
            json_escape(&self.repair_or_lift),
            json_escape(&self.verification),
            json_escape(&self.woland_admission),
            json_escape(&self.woland_terminal),
            json_escape(&self.woland_reason),
            json_escape(&self.can_continue),
            json_escape(&self.certificate),
            json_escape(&self.reuse_kind),
            json_escape(&self.source_receipt),
            self.llm_calls,
            self.tokens,
            self.cost_microusd,
            self.elapsed_ms,
            json_escape(self.disposition.label()),
            arr(&self.obligations),
            json_escape(&self.digest),
            json_escape(&self.persistence),
        )
    }
}

/// Seed knowledge base: statements the engine can retrieve structurally.
/// Admission is by checker run, not by assertion: an entry is only used
/// after `RationalIdentityChecker` passes on it in this run.
const SEED_KNOWLEDGE: &[(&str, &str)] = &[
    ("seed_binomial_square", "(x+1)**2 == x**2 + 2*x + 1"),
    ("seed_binomial_cube", "(x+1)**3 == x**3 + 3*x**2 + 3*x + 1"),
    ("seed_diff_squares", "(x+y)*(x-y) == x**2 - y**2"),
    ("seed_square_sum_shift", "(x+2)**2 == x**2 + 4*x + 4"),
];

/// Corpus knowledge base: further rational identities the engine can
/// retrieve through the persistent AlephIR corpus and execute on the
/// RationalIdentityChecker. Same admission discipline as the seeds:
/// an entry is used only after the checker passes on it in this run.
/// These are engine knowledge-base declarations (module OpsCorpus),
/// NOT Lean-corpus declarations; the receipt and the run record say
/// so. A `corpus_identity` demand names one of these declarations
/// (or any other statement-carrying declaration the corpus holds)
/// and carries no statement of its own.
const CORPUS_KNOWLEDGE: &[(&str, &str)] = &[
    ("corpus_binomial_four", "(x+1)**4 == x**4 + 4*x**3 + 6*x**2 + 4*x + 1"),
    ("corpus_binomial_five", "(x+1)**5 == x**5 + 5*x**4 + 10*x**3 + 10*x**2 + 5*x + 1"),
    ("corpus_diff_cubes", "(x-y)*(x**2 + x*y + y**2) == x**3 - y**3"),
    ("corpus_sum_cubes", "(x+y)*(x**2 - x*y + y**2) == x**3 + y**3"),
    ("corpus_sq_sum", "(x+y)**2 == x**2 + 2*x*y + y**2"),
    ("corpus_sq_diff", "(x-y)**2 == x**2 - 2*x*y + y**2"),
    ("corpus_cube_sum_shift", "(x+2)**3 == x**3 + 6*x**2 + 12*x + 8"),
    ("corpus_triple_product", "(x+1)*(x+2) == x**2 + 3*x + 2"),
];

struct Store {
    lines: Vec<String>,
    by_key: BTreeMap<String, String>,
}

impl Store {
    /// Load the receipt store. Three cases are kept strictly apart:
    /// (a) no store file yet — a legitimately empty store; (b) a store
    /// file that cannot be read — an ERROR, never an empty store;
    /// (c) a store line whose digest does not verify — an ERROR
    /// naming the line: existing evidence is never silently dropped
    /// or treated as absent.
    fn load(dir: &PathBuf) -> Result<Store, String> {
        let path = dir.join("receipts.jsonl");
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(Store {
                    lines: Vec::new(),
                    by_key: BTreeMap::new(),
                })
            }
            Err(e) => {
                return Err(format!(
                    "receipt store unreadable at {}: {e} — refusing to treat existing evidence as an empty store",
                    path.display()
                ))
            }
        };
        let mut by_key = BTreeMap::new();
        let mut lines = Vec::new();
        for (idx, line) in text.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            // Typed strict parsing only: a line that does not parse
            // as a schema-valid receipt, or whose digest does not
            // recompute from its typed fields, is corruption — the
            // run refuses rather than treating evidence as absent.
            let sr = parse_receipt_line(line).map_err(|e| {
                format!("receipt store corrupt: line {} is not a valid receipt: {e}", idx + 1)
            })?;
            if !receipt_digest_ok(line, &sr.digest) {
                return Err(format!(
                    "receipt store corrupt: line {} fails digest verification — refusing to run against damaged evidence",
                    idx + 1
                ));
            }
            by_key.insert(sr.demand_key.clone(), line.to_string());
            lines.push(line.to_string());
        }
        Ok(Store { lines, by_key })
    }

    /// Append one receipt. The existing file is re-read (a read
    /// failure is an error, never an empty store), the new content is
    /// written to a sibling temp file and renamed over the store, so
    /// a failed append cannot truncate existing evidence. Any failure
    /// is returned to the caller, which surfaces it on the receipt
    /// itself and to the operator.
    fn append(&mut self, dir: &PathBuf, receipt: &OpsReceipt) -> Result<(), String> {
        std::fs::create_dir_all(dir).map_err(|e| format!("store mkdir: {e}"))?;
        let path = dir.join("receipts.jsonl");
        let mut text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(format!("store re-read before append failed: {e}")),
        };
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        let line = receipt.to_json();
        text.push_str(&line);
        text.push('\n');
        let tmp = dir.join("receipts.jsonl.tmp");
        std::fs::write(&tmp, &text).map_err(|e| format!("store temp write: {e}"))?;
        std::fs::rename(&tmp, &path).map_err(|e| format!("store rename: {e}"))?;
        self.lines.push(line.clone());
        self.by_key.insert(receipt.demand_key.clone(), line);
        Ok(())
    }
}

/// Typed view of a stored receipt line. Produced ONLY by
/// `parse_receipt_line` (strict typed JSON parsing + schema
/// validation); material receipt fields are never reconstructed by
/// substring extraction anywhere in this module.
#[derive(Clone)]
struct StoredReceipt {
    id: String,
    kind: String,
    demand: String,
    demand_key: String,
    retrieved: Vec<String>,
    candidates: Vec<String>,
    operads: Vec<String>,
    antibodies: Vec<String>,
    obstruction: String,
    repair_or_lift: String,
    verification: String,
    woland_admission: String,
    woland_terminal: String,
    woland_reason: String,
    can_continue: String,
    certificate: String,
    reuse_kind: String,
    source_receipt: String,
    disposition: String,
    obligations: Vec<String>,
    llm_calls: u64,
    tokens: u64,
    cost_microusd: u64,
    digest: String,
    /// Canonical form version: 3 (JCS object), 2 or 1 (historical
    /// delimiter forms, kept verifiable as historical evidence).
    canon: u8,
}

/// Canonical v3: the JCS encoding (RFC 8785 subset, shared
/// `canon::Jcs` implementation) of the receipt object. Object keys
/// are sorted by the encoder; arrays keep their element boundaries;
/// `authority_effect` is bound as the immutable schema value null.
fn jcs_canonical_v3(sr: &StoredReceipt) -> String {
    let s = |v: &str| Jcs::String(v.to_string());
    let arr = |v: &[String]| {
        Jcs::Array(v.iter().map(|x| Jcs::String(x.clone())).collect())
    };
    let int = |v: u64| Jcs::Integer(i64::try_from(v).unwrap_or(i64::MAX));
    let obj = Jcs::Object(vec![
        ("authority_effect".to_string(), Jcs::Null),
        ("can_continue".to_string(), s(&sr.can_continue)),
        ("canon".to_string(), s("ops-receipt-v3")),
        ("candidates".to_string(), arr(&sr.candidates)),
        ("certificate".to_string(), s(&sr.certificate)),
        ("cost_microusd".to_string(), int(sr.cost_microusd)),
        ("demand".to_string(), s(&sr.demand)),
        ("demand_key".to_string(), s(&sr.demand_key)),
        ("disposition".to_string(), s(&sr.disposition)),
        ("id".to_string(), s(&sr.id)),
        ("kind".to_string(), s(&sr.kind)),
        ("llm_calls".to_string(), int(sr.llm_calls)),
        ("obligations".to_string(), arr(&sr.obligations)),
        ("obstruction".to_string(), s(&sr.obstruction)),
        ("operads".to_string(), arr(&sr.operads)),
        ("antibodies".to_string(), arr(&sr.antibodies)),
        ("repair_or_lift".to_string(), s(&sr.repair_or_lift)),
        ("retrieved".to_string(), arr(&sr.retrieved)),
        ("reuse_kind".to_string(), s(&sr.reuse_kind)),
        ("source_receipt".to_string(), s(&sr.source_receipt)),
        ("tokens".to_string(), int(sr.tokens)),
        ("verification".to_string(), s(&sr.verification)),
        ("woland_admission".to_string(), s(&sr.woland_admission)),
        ("woland_reason".to_string(), s(&sr.woland_reason)),
        ("woland_terminal".to_string(), s(&sr.woland_terminal)),
    ]);
    let bytes = obj
        .canonical_bytes()
        .expect("receipt fields are within the JCS safe range");
    String::from_utf8(bytes).expect("JCS output is UTF-8")
}

/// Historical canonical forms, reproduced exactly so run-001/run-002
/// receipts remain verifiable as historical evidence. Their integrity
/// guarantee is WEAKER than v3: the delimiter concatenation cannot
/// distinguish `["OP-A;OP-B"]` from `["OP-A","OP-B"]`. That defect is
/// documented, not silently inherited: new receipts are v3 only.
fn legacy_canonical(sr: &StoredReceipt) -> String {
    if sr.canon == 2 {
        format!(
            "ops-receipt-v2|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            sr.id,
            sr.kind,
            sr.demand,
            sr.demand_key,
            sr.retrieved.join(";"),
            sr.candidates.join(";"),
            sr.operads.join(";"),
            sr.antibodies.join(";"),
            sr.obstruction,
            sr.repair_or_lift,
            sr.verification,
            sr.woland_admission,
            sr.woland_terminal,
            sr.woland_reason,
            sr.can_continue,
            sr.certificate,
            sr.disposition,
            sr.obligations.join(";"),
            format!("{}/{}/{}", sr.llm_calls, sr.tokens, sr.cost_microusd),
        )
    } else {
        format!(
            "ops-receipt-v1|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            sr.id,
            sr.kind,
            sr.demand,
            sr.demand_key,
            sr.retrieved.join(";"),
            sr.operads.join(";"),
            sr.obstruction,
            sr.repair_or_lift,
            sr.verification,
            sr.woland_terminal,
            sr.disposition,
            sr.obligations.join(";"),
        )
    }
}

fn stored_digest(sr: &StoredReceipt) -> String {
    if sr.canon == 3 {
        crate::sha256_hex(jcs_canonical_v3(sr).as_bytes())
    } else {
        crate::sha256_hex(legacy_canonical(sr).as_bytes())
    }
}

fn receipt_digest_ok(line: &str, digest: &str) -> bool {
    verify_receipt_line(line).map(|d| d == digest).unwrap_or(false)
}

const DISPOSITION_LABELS: &[&str] = &[
    "VERIFIED",
    "REUSED_VERIFIED",
    "REPAIRED_VERIFIED",
    "LIFTED_VERIFIED",
    "REJECTED",
    "RESIDUAL_UNRESOLVED",
    "STALLED_BUDGET",
    "TAMPER_REJECTED",
];

/// Dispositions that make a prior receipt eligible as reuse
/// evidence: the demand was actually verified (fresh, repaired,
/// lifted, or itself a verified reuse) in that earlier run.
fn is_success_disposition(label: &str) -> bool {
    matches!(
        label,
        "VERIFIED" | "REUSED_VERIFIED" | "REPAIRED_VERIFIED" | "LIFTED_VERIFIED"
    )
}

/// Strict JSON parsing for receipt lines: the general parser plus a
/// duplicate-key rejection pass (the general parser's `get` returns
/// the first occurrence, which would let a duplicated key smuggle a
/// second value past validation).
fn parse_receipt_json(text: &str) -> Result<Json, String> {
    let v = parse_json(text)?;
    fn check_dupes(j: &Json) -> Result<(), String> {
        match j {
            Json::Obj(pairs) => {
                let mut seen = std::collections::BTreeSet::new();
                for (k, val) in pairs {
                    if !seen.insert(k.clone()) {
                        return Err(format!("duplicate JSON key {k:?}"));
                    }
                    check_dupes(val)?;
                }
                Ok(())
            }
            Json::Arr(items) => items.iter().try_for_each(check_dupes),
            _ => Ok(()),
        }
    }
    check_dupes(&v)?;
    Ok(v)
}

/// Parse and schema-validate a stored receipt line, typed values
/// only. Required material fields must be present with the right
/// types; `authority_effect` must be the immutable schema value
/// null; the disposition must be a known label. Anything else is a
/// refusal, never a best-effort read.
fn parse_receipt_line(line: &str) -> Result<StoredReceipt, String> {
    let v = parse_receipt_json(line)?;
    if !matches!(v, Json::Obj(_)) {
        return Err("receipt line is not a JSON object".to_string());
    }
    match v.get("authority_effect") {
        Some(Json::Null) | None => {}
        Some(_) => {
            return Err(
                "authority_effect is not the immutable schema value null".to_string(),
            )
        }
    }
    let req_str = |k: &str| -> Result<String, String> {
        match v.get(k) {
            Some(Json::Str(s)) => Ok(s.clone()),
            Some(_) => Err(format!("receipt field {k:?} has the wrong type")),
            None => Err(format!("receipt field {k:?} is missing")),
        }
    };
    let opt_str = |k: &str| -> Result<String, String> {
        match v.get(k) {
            Some(Json::Str(s)) => Ok(s.clone()),
            Some(_) => Err(format!("receipt field {k:?} has the wrong type")),
            None => Ok(String::new()),
        }
    };
    let arr = |k: &str| -> Result<Vec<String>, String> {
        match v.get(k) {
            Some(Json::Arr(items)) => {
                let mut out = Vec::new();
                for it in items {
                    match it {
                        Json::Str(s) => out.push(s.clone()),
                        _ => {
                            return Err(format!(
                                "receipt field {k:?} has a non-string array element"
                            ))
                        }
                    }
                }
                Ok(out)
            }
            Some(_) => Err(format!("receipt field {k:?} has the wrong type")),
            None => Ok(Vec::new()),
        }
    };
    let num = |k: &str| -> Result<u64, String> {
        match v.get(k) {
            Some(Json::Num(n)) => n
                .parse::<u64>()
                .map_err(|_| format!("receipt field {k:?} is not a non-negative integer")),
            Some(_) => Err(format!("receipt field {k:?} has the wrong type")),
            None => Ok(0),
        }
    };
    let disposition = req_str("disposition")?;
    if !DISPOSITION_LABELS.contains(&disposition.as_str()) {
        return Err(format!("unknown disposition label {disposition:?}"));
    }
    let canon = match v.get("canon") {
        Some(Json::Str(s)) if s == "v3" => 3,
        Some(_) => return Err("receipt field \"canon\" has an unknown value".to_string()),
        None => {
            if v.get("woland_admission").is_some() {
                2
            } else {
                1
            }
        }
    };
    if canon == 3 {
        // v3 schema: every material field is required.
        for k in [
            "can_continue",
            "certificate",
            "reuse_kind",
            "source_receipt",
            "woland_admission",
            "woland_reason",
        ] {
            req_str(k)?;
        }
        for k in ["candidates", "antibodies"] {
            match v.get(k) {
                Some(Json::Arr(_)) => {}
                _ => return Err(format!("receipt field {k:?} is missing or mistyped")),
            }
        }
    }
    Ok(StoredReceipt {
        id: req_str("id")?,
        kind: req_str("kind")?,
        demand: req_str("demand")?,
        demand_key: req_str("demand_key")?,
        retrieved: arr("retrieved")?,
        candidates: arr("candidates")?,
        operads: arr("operads")?,
        antibodies: arr("antibodies")?,
        obstruction: req_str("obstruction")?,
        repair_or_lift: req_str("repair_or_lift")?,
        verification: req_str("verification")?,
        woland_admission: opt_str("woland_admission")?,
        woland_terminal: req_str("woland_terminal")?,
        woland_reason: opt_str("woland_reason")?,
        can_continue: opt_str("can_continue")?,
        certificate: opt_str("certificate")?,
        reuse_kind: opt_str("reuse_kind")?,
        source_receipt: opt_str("source_receipt")?,
        disposition,
        obligations: arr("obligations")?,
        llm_calls: num("llm_calls")?,
        tokens: num("tokens")?,
        cost_microusd: num("cost_microusd")?,
        digest: req_str("digest")?,
        canon,
    })
}

/// Recompute a stored receipt's digest from its typed fields.
/// Returns the recomputed digest; a tampered or malformed line
/// recomputes to a different value than the stored `digest` field,
/// or fails to parse at all.
pub fn verify_receipt_line(line: &str) -> Option<String> {
    let sr = parse_receipt_line(line).ok()?;
    Some(stored_digest(&sr))
}

/// The prior receipt for `key`, typed, when it is ELIGIBLE reuse
/// evidence: it parses, its digest verifies, and its disposition is
/// a successful verification disposition. A rejected, residual,
/// stalled or tamper-rejected receipt is never eligible, whatever
/// certificate-shaped field it carries.
fn eligible_prior(store: &Store, key: &str) -> Option<StoredReceipt> {
    let line = store.by_key.get(key)?;
    let sr = parse_receipt_line(line).ok()?;
    if !is_success_disposition(&sr.disposition) {
        return None;
    }
    if verify_receipt_line(line).as_deref() != Some(sr.digest.as_str()) {
        return None;
    }
    Some(sr)
}

/// Minimal strict JSON parser (this crate has no serde dependency).
/// It exists so verification decisions are made on TYPED values —
/// a boolean field that is actually a JSON `true` at the top level of
/// the response object — never on substring matching, which a nested
/// field, a mistyped value, or an unrelated string can fake.
#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }
}

fn parse_json(text: &str) -> Result<Json, String> {
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    let v = parse_value(bytes, &mut pos)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(format!("trailing input at byte {pos}"));
    }
    Ok(v)
}

fn skip_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && matches!(b[*pos], b' ' | b'\t' | b'\n' | b'\r') {
        *pos += 1;
    }
}

fn parse_value(b: &[u8], pos: &mut usize) -> Result<Json, String> {
    skip_ws(b, pos);
    if *pos >= b.len() {
        return Err("unexpected end of input".to_string());
    }
    match b[*pos] {
        b'{' => {
            *pos += 1;
            let mut pairs = Vec::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b'}' {
                *pos += 1;
                return Ok(Json::Obj(pairs));
            }
            loop {
                let key = match parse_value(b, pos)? {
                    Json::Str(s) => s,
                    _ => return Err("object key is not a string".to_string()),
                };
                skip_ws(b, pos);
                if *pos >= b.len() || b[*pos] != b':' {
                    return Err("expected ':' in object".to_string());
                }
                *pos += 1;
                let val = parse_value(b, pos)?;
                pairs.push((key, val));
                skip_ws(b, pos);
                match b.get(*pos) {
                    Some(b',') => *pos += 1,
                    Some(b'}') => {
                        *pos += 1;
                        return Ok(Json::Obj(pairs));
                    }
                    _ => return Err("expected ',' or '}' in object".to_string()),
                }
            }
        }
        b'[' => {
            *pos += 1;
            let mut items = Vec::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b']' {
                *pos += 1;
                return Ok(Json::Arr(items));
            }
            loop {
                items.push(parse_value(b, pos)?);
                skip_ws(b, pos);
                match b.get(*pos) {
                    Some(b',') => *pos += 1,
                    Some(b']') => {
                        *pos += 1;
                        return Ok(Json::Arr(items));
                    }
                    _ => return Err("expected ',' or ']' in array".to_string()),
                }
            }
        }
        b'"' => Ok(Json::Str(parse_json_string(b, pos)?)),
        b't' => {
            if b[*pos..].starts_with(b"true") {
                *pos += 4;
                Ok(Json::Bool(true))
            } else {
                Err("invalid literal".to_string())
            }
        }
        b'f' => {
            if b[*pos..].starts_with(b"false") {
                *pos += 5;
                Ok(Json::Bool(false))
            } else {
                Err("invalid literal".to_string())
            }
        }
        b'n' => {
            if b[*pos..].starts_with(b"null") {
                *pos += 4;
                Ok(Json::Null)
            } else {
                Err("invalid literal".to_string())
            }
        }
        b'-' | b'0'..=b'9' => {
            let start = *pos;
            while *pos < b.len()
                && matches!(b[*pos], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
            {
                *pos += 1;
            }
            Ok(Json::Num(b[start..*pos].iter().map(|c| *c as char).collect()))
        }
        other => Err(format!("unexpected byte {other} at {pos}", pos = *pos)),
    }
}

fn parse_json_string(b: &[u8], pos: &mut usize) -> Result<String, String> {
    // b[*pos] == '"'
    *pos += 1;
    let mut out = String::new();
    loop {
        if *pos >= b.len() {
            return Err("unterminated string".to_string());
        }
        match b[*pos] {
            b'"' => {
                *pos += 1;
                return Ok(out);
            }
            b'\\' => {
                *pos += 1;
                match b.get(*pos) {
                    Some(b'n') => out.push('\n'),
                    Some(b't') => out.push('\t'),
                    Some(b'r') => out.push('\r'),
                    Some(b'b') => out.push('\u{0008}'),
                    Some(b'f') => out.push('\u{000C}'),
                    Some(b'/') => out.push('/'),
                    Some(b'\\') => out.push('\\'),
                    Some(b'"') => out.push('"'),
                    Some(b'u') => {
                        let hex = b
                            .get(*pos + 1..*pos + 5)
                            .ok_or("short \\u escape")?;
                        let hex = std::str::from_utf8(hex).map_err(|_| "bad \\u escape")?;
                        let cp = u32::from_str_radix(hex, 16).map_err(|_| "bad \\u escape")?;
                        out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                        *pos += 4;
                    }
                    _ => return Err("bad escape".to_string()),
                }
                *pos += 1;
            }
            _ => {
                // Copy one UTF-8 encoded char verbatim.
                let s = std::str::from_utf8(&b[*pos..]).map_err(|_| "invalid utf-8")?;
                let ch = s.chars().next().ok_or("empty char")?;
                out.push(ch);
                *pos += ch.len_utf8();
            }
        }
    }
}

/// Typed bridge verification: the response must parse as a JSON
/// object whose TOP-LEVEL `verified` field is the boolean `true`.
/// A `verified` that is nested, a string, a number, or merely
/// mentioned inside another field's text does NOT verify.
fn bridge_verified(out: &str) -> Result<(bool, Json), String> {
    let parsed = parse_json(out).map_err(|e| format!("bridge response is not valid JSON: {e}"))?;
    if !matches!(parsed, Json::Obj(_)) {
        return Err("bridge response is not a JSON object".to_string());
    }
    match parsed.get("verified") {
        Some(Json::Bool(b)) => Ok((*b, parsed)),
        Some(_) => Err("bridge response field 'verified' has the wrong type (expected boolean)".to_string()),
        None => Err("bridge response has no 'verified' field".to_string()),
    }
}

fn demand_key(demand_line: &str) -> String {
    crate::sha256_hex(demand_line.as_bytes())
}

struct Demand {
    id: String,
    kind: String,
    fields: BTreeMap<String, String>,
    canonical: String,
}

fn parse_demands(text: &str) -> Vec<Demand> {
    let mut out = Vec::new();
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split('|').map(|p| p.trim()).collect();
        if parts.len() < 2 {
            continue;
        }
        let mut fields = BTreeMap::new();
        for p in &parts[2..] {
            if let Some((k, v)) = p.split_once('=') {
                fields.insert(k.trim().to_string(), v.trim().to_string());
            }
        }
        out.push(Demand {
            id: parts[0].to_string(),
            kind: parts[1].to_string(),
            fields,
            canonical: line.to_string(),
        });
    }
    out
}

fn parse_graph(spec: &str) -> Result<(usize, Vec<(usize, usize, u8)>, Vec<usize>), String> {
    // spec: n ; u,v,s ; u,v,s ...   protected given separately
    let mut it = spec.split(';');
    let n: usize = it
        .next()
        .ok_or("graph spec missing n")?
        .trim()
        .parse()
        .map_err(|_| "graph n parse".to_string())?;
    let mut edges = Vec::new();
    for chunk in it {
        let chunk = chunk.trim();
        if chunk.is_empty() {
            continue;
        }
        let nums: Vec<&str> = chunk.split(',').collect();
        if nums.len() != 3 {
            return Err(format!("bad edge {chunk}"));
        }
        let u: usize = nums[0].trim().parse().map_err(|_| "edge u".to_string())?;
        let v: usize = nums[1].trim().parse().map_err(|_| "edge v".to_string())?;
        let s: u8 = nums[2].trim().parse().map_err(|_| "edge s".to_string())?;
        edges.push((u, v, s));
    }
    Ok((n, edges, Vec::new()))
}

fn parse_usize_list(spec: &str) -> Vec<usize> {
    spec.split(',')
        .filter_map(|p| p.trim().parse::<usize>().ok())
        .collect()
}

/// Run the Python bridge once. Returns (stdout, ok).
fn bridge_call(cfg: &OpsConfig, op: &str, payload: &str) -> Result<String, String> {
    let bridge = cfg
        .bridge
        .as_ref()
        .ok_or_else(|| "no bridge configured".to_string())?;
    let out = Command::new("python3")
        .arg(bridge)
        .arg(op)
        .arg(payload)
        .env("OPS_REPO_ROOT", &cfg.repo_root)
        .output()
        .map_err(|e| format!("bridge spawn: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if out.status.success() {
        Ok(stdout)
    } else {
        Err(format!(
            "bridge {op} exit {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// One AlephIR declaration summary, consumed as typed data (never as
/// recorded text): name/module/kind/head constant from the query
/// envelope's payload.
#[derive(Clone, Debug)]
struct DeclHit {
    name: String,
    module: String,
    kind: String,
}

/// State of the persistent AlephIR corpus for one run.
struct CorpusInfo {
    /// Human-readable ingest record, written into receipts.
    record: String,
    /// Whether the aleph-ir binary and its database are usable.
    available: bool,
    /// Path of the persistent database (inside the store directory).
    db: PathBuf,
}

/// Build (once per run) the PERSISTENT AlephIR corpus database in
/// `<store>/alephir/corpus.db`. The database survives across runs;
/// ingest is resumable, so re-ingesting the same records counts them
/// as duplicates rather than rebuilding anything. Corpus sources, all
/// existing repo data: the seed knowledge base, the corpus knowledge
/// base, stored receipts, the committed ExportIR sample
/// (`omega_engine/alephir/tests/fixtures/dag_parity_sample.jsonl`),
/// and any `--corpus` ExportIR JSONL files. The full fm/lean
/// declaration corpus is NOT in this database: producing it requires
/// the oleans exporter machinery (`corpus_export.py`), which does not
/// run in this environment; that ingest remains a named residual.
fn alephir_ensure_corpus(cfg: &OpsConfig, store: &Store) -> CorpusInfo {
    let dir = cfg.store_dir.join("alephir");
    let db = dir.join("corpus.db");
    let unavailable = |record: String| CorpusInfo {
        record,
        available: false,
        db: db.clone(),
    };
    let Some(bin) = &cfg.aleph_ir_bin else {
        return unavailable(
            "alephir: not configured (no aleph-ir binary); retrieval = receipt store + seed/corpus knowledge bases only".to_string(),
        );
    };
    if std::fs::create_dir_all(&dir).is_err() {
        return unavailable("alephir: store dir unavailable".to_string());
    }
    let mut corpus = String::new();
    let mut n_generated = 0usize;
    for (module, table) in [
        ("OpsEngine", SEED_KNOWLEDGE),
        ("OpsCorpus", CORPUS_KNOWLEDGE),
    ] {
        for (name, stmt) in table {
            corpus.push_str(&format!(
                "{{\"module\":\"{module}\",\"name\":\"{module}.{name}\",\"kind\":\"theorem\",\"level_params\":[],\"type_tree\":[\"c\",[null,\"{}\"],[]],\"body_tree\":null}}\n",
                stmt.replace('"', "'")
            ));
            n_generated += 1;
        }
    }
    for line in &store.lines {
        if let Ok(sr) = parse_receipt_line(line) {
            let (id, demand) = (sr.id, sr.demand);
            corpus.push_str(&format!(
                "{{\"module\":\"OpsEngine.Receipts\",\"name\":\"OpsEngine.Receipts.{id}\",\"kind\":\"theorem\",\"level_params\":[],\"type_tree\":[\"c\",[null,\"{}\"],[]],\"body_tree\":null}}\n",
                demand.replace('"', "'").replace('|', "/")
            ));
            n_generated += 1;
        }
    }
    let corpus_path = dir.join("corpus.jsonl");
    if std::fs::write(&corpus_path, &corpus).is_err() {
        return unavailable("alephir: corpus write failed".to_string());
    }
    // Ingest inputs: the generated records plus every ExportIR file.
    let mut inputs: Vec<PathBuf> = vec![corpus_path];
    let sample = cfg
        .repo_root
        .join("omega_engine/alephir/tests/fixtures/dag_parity_sample.jsonl");
    if sample.exists() {
        inputs.push(sample);
    }
    for f in &cfg.corpus_files {
        inputs.push(f.clone());
    }
    let mut reports: Vec<String> = Vec::new();
    let mut total_seen = 0usize;
    for input in &inputs {
        let out = Command::new(bin)
            .args([
                "ingest",
                "--db",
                &db.to_string_lossy(),
                "--input",
                &input.to_string_lossy(),
                "--compiler",
                "ops-engine",
                "--package",
                "OpsEngine",
            ])
            .output();
        match out {
            Ok(o) if o.status.success() => {
                let text = String::from_utf8_lossy(&o.stdout).trim().to_string();
                match parse_json(&text)
                    .ok()
                    .and_then(|j| alephir_ingest_counts(&j))
                {
                    Some((seen, inserted, dup)) => {
                        total_seen += seen;
                        reports.push(format!(
                            "{}: seen {seen}, inserted {inserted}, duplicate {dup}",
                            input.file_name().unwrap_or_default().to_string_lossy()
                        ));
                    }
                    None => reports.push(format!(
                        "{}: ingest ok but report unparsable",
                        input.file_name().unwrap_or_default().to_string_lossy()
                    )),
                }
            }
            Ok(o) => {
                return unavailable(format!(
                    "alephir: ingest of {} failed exit {:?}: {}",
                    input.display(),
                    o.status.code(),
                    String::from_utf8_lossy(&o.stderr).trim()
                ))
            }
            Err(e) => return unavailable(format!("alephir: spawn failed: {e}")),
        }
    }
    CorpusInfo {
        record: format!(
            "alephir persistent corpus at {} (ingest: {}); generated records {n_generated}, total declarations seen this run {total_seen}",
            db.display(),
            reports.join("; ")
        ),
        available: true,
        db,
    }
}

/// (seen, inserted, duplicate) from a typed ingest envelope.
fn alephir_ingest_counts(j: &Json) -> Option<(usize, usize, usize)> {
    let payload = j.get("payload")?;
    let num = |k: &str| -> Option<usize> {
        match payload.get(k) {
            Some(Json::Num(n)) => n.parse().ok(),
            _ => None,
        }
    };
    Some((
        num("declarations_seen")?,
        num("declarations_inserted")?,
        num("declarations_duplicate")?,
    ))
}

/// Structured AlephIR query. `by_name` selects `--name` (exact)
/// instead of `--contains`. Returns typed declaration summaries.
fn alephir_query(cfg: &OpsConfig, corpus: &CorpusInfo, needle: &str, by_name: bool) -> Result<Vec<DeclHit>, String> {
    if !corpus.available {
        return Err("alephir unavailable".to_string());
    }
    let bin = cfg.aleph_ir_bin.as_ref().expect("available implies binary");
    let flag = if by_name { "--name" } else { "--contains" };
    let out = Command::new(bin)
        .args([
            "query",
            "--db",
            &corpus.db.to_string_lossy(),
            flag,
            needle,
            "--limit",
            "10",
        ])
        .output()
        .map_err(|e| format!("alephir query spawn: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "alephir query exit {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let parsed = parse_json(&text).map_err(|e| format!("alephir query response unparsable: {e}"))?;
    if parsed.get("outcome").and_then(|o| o.as_str()) != Some("accepted") {
        return Err(format!(
            "alephir query not accepted: {}",
            parsed
                .get("outcome")
                .map(|o| format!("{o:?}"))
                .unwrap_or_else(|| "no outcome field".to_string())
        ));
    }
    let payload = parsed
        .get("payload")
        .and_then(|p| p.as_arr())
        .ok_or("alephir query payload is not an array")?;
    let mut hits = Vec::new();
    for item in payload {
        let name = item.get("name").and_then(|v| v.as_str()).unwrap_or_default().to_string();
        let module = item.get("module").and_then(|v| v.as_str()).unwrap_or_default().to_string();
        let kind = item.get("kind").and_then(|v| v.as_str()).unwrap_or_default().to_string();
        if !name.is_empty() {
            hits.push(DeclHit { name, module, kind });
        }
    }
    Ok(hits)
}

/// Inspect one declaration and extract the statement constant carried
/// in its type tree (the OpsEngine/OpsCorpus record shape). Returns
/// None when the declaration carries no rational-identity statement.
fn alephir_inspect_statement(cfg: &OpsConfig, corpus: &CorpusInfo, hit: &DeclHit) -> Option<String> {
    if !corpus.available {
        return None;
    }
    let bin = cfg.aleph_ir_bin.as_ref()?;
    let out = Command::new(bin)
        .args([
            "inspect",
            "--db",
            &corpus.db.to_string_lossy(),
            "--name",
            &hit.name,
            "--module",
            &hit.module,
        ])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let parsed = parse_json(&text).ok()?;
    let tree = parsed.get("payload")?.get("type_tree")?;
    find_statement_constant(tree)
}

/// Walk a type tree looking for a string constant that is a rational
/// identity statement (contains " == ").
fn find_statement_constant(j: &Json) -> Option<String> {
    match j {
        Json::Str(s) if s.contains(" == ") => Some(s.clone()),
        Json::Arr(items) => items.iter().find_map(find_statement_constant),
        Json::Obj(pairs) => pairs.iter().find_map(|(_, v)| find_statement_constant(v)),
        _ => None,
    }
}

/// Serialize a parsed JSON value compactly (used to store the CODA
/// certificate object on the receipt).
fn json_to_compact(j: &Json) -> String {
    match j {
        Json::Null => "null".to_string(),
        Json::Bool(b) => b.to_string(),
        Json::Num(n) => n.clone(),
        Json::Str(s) => json_escape(s),
        Json::Arr(items) => format!(
            "[{}]",
            items.iter().map(json_to_compact).collect::<Vec<_>>().join(",")
        ),
        Json::Obj(pairs) => format!(
            "{{{}}}",
            pairs
                .iter()
                .map(|(k, v)| format!("{}:{}", json_escape(k), json_to_compact(v)))
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

fn identity_check(id: &str, stmt: &str) -> (bool, String) {
    let req = VerificationRequest::new(
        id,
        Claim::RationalIdentity {
            statement: stmt.to_string(),
        },
        Some(Witness::RationalIdentity {
            statement: stmt.to_string(),
        }),
        "rational_identity",
        "3",
        RationalIdentityChecker.config_hash(),
    );
    let res = RationalIdentityChecker.check(&req);
    let verdict = format!("{:?}", res.verdict);
    (res.verdict == HarnessVerdict::Pass, verdict)
}

/// Execute every demand in `demands_text`, appending receipts to the
/// store. Returns the receipts in order.
///
/// A store that cannot be loaded (unreadable, or a line failing
/// digest verification) aborts the run with an error BEFORE any
/// demand executes — damaged evidence is never treated as an empty
/// store. A per-receipt append failure does not abort the run, but
/// it is surfaced on that receipt's (digest-unbound) `persistence`
/// field and the caller is expected to fail the command: a verified
/// result whose receipt could not be persisted is not durable
/// evidence and must never be reported as such.
pub fn run_demands(cfg: &OpsConfig, demands_text: &str) -> Result<Vec<OpsReceipt>, String> {
    let mut store = Store::load(&cfg.store_dir)?;
    let corpus = alephir_ensure_corpus(cfg, &store);
    let mut accountant = BudgetAccountant::new(cfg.max_ops, cfg.max_ops, cfg.max_ops);
    let demands = parse_demands(demands_text);
    let mut receipts = Vec::new();
    for demand in &demands {
        let started = Instant::now();
        let mut receipt = execute_one(cfg, &mut store, &mut accountant, &corpus, demand, started);
        match store.append(&cfg.store_dir, &receipt) {
            Ok(()) => receipt.persistence = "persisted".to_string(),
            Err(e) => {
                receipt.persistence = format!("FAILED: {e}");
            }
        }
        receipts.push(receipt);
    }
    Ok(receipts)
}

fn base_receipt(demand: &Demand) -> OpsReceipt {
    // The reuse key is over (kind, fields) only — not the demand id —
    // so a later demand with a different id but the same mathematical
    // content retrieves the earlier verified receipt (OE-010 shape).
    let field_part = demand
        .fields
        .iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join("|");
    OpsReceipt {
        id: demand.id.clone(),
        kind: demand.kind.clone(),
        demand: demand.canonical.clone(),
        demand_key: demand_key(&format!("{}|{}", demand.kind, field_part)),
        retrieved: Vec::new(),
        woland_admission: String::new(),
        candidates: Vec::new(),
        certificate: String::new(),
        reuse_kind: String::new(),
        source_receipt: String::new(),
        operads: Vec::new(),
        antibodies: Vec::new(),
        obstruction: String::new(),
        repair_or_lift: String::new(),
        verification: String::new(),
        woland_terminal: String::new(),
        woland_reason: String::new(),
        can_continue: "not consulted".to_string(),
        llm_calls: 0,
        tokens: 0,
        cost_microusd: 0,
        elapsed_ms: 0,
        disposition: OpsDisposition::Residual,
        obligations: Vec::new(),
        digest: String::new(),
        persistence: "persisted".to_string(),
    }
}

fn finish(
    cfg: &OpsConfig,
    store: &Store,
    accountant: &mut BudgetAccountant,
    mut r: OpsReceipt,
    verdict: HarnessVerdict,
    open_obligation: bool,
    started: Instant,
) -> OpsReceipt {
    // No budget charge here: the demand's global charge was reserved
    // by `execute_one` BEFORE execution (Reserve -> Execute ->
    // Settle). Charging after the fact — and discarding the failure,
    // as the pre-corrective code did — would let an exhausted budget
    // be silently overrun.
    let out = gate(GateInput {
        harness_verdict: verdict,
        effective_reject: false,
        open_obligation,
        // The accountant may be exhausted BECAUSE this demand's own
        // upfront reservation consumed the final unit; that must not
        // convert a completed verification into a stall. Exhaustion
        // blocks the NEXT demand (at its reservation), and stalls
        // only demands that did not themselves pass.
        budget_exhausted: accountant.exhausted() && verdict != HarnessVerdict::Pass,
        stalled: false,
    });
    r.woland_terminal = format!("{:?}", out.terminal);
    r.woland_reason = out.reason.to_string();
    if out.terminal == Terminal::Stalled && r.disposition != OpsDisposition::TamperRejected {
        r.disposition = OpsDisposition::Stalled;
    }
    let _ = cfg;
    let _ = store;
    r.elapsed_ms = started.elapsed().as_millis();
    r.digest = crate::sha256_hex(r.canonical().as_bytes());
    r
}

/// Woland's PRE-EXECUTION admission decision. Inputs are only what
/// retrieval actually produced in this run: the store hit, the
/// AlephIR hits, the demand's own parseable shape, and the global
/// budget state. The output names the candidate operads and can
/// refuse the demand before any mathematics executes. The terminal
/// gate in `finish` remains the post-execution decision; this is a
/// distinct, earlier one, and both are recorded on the receipt.
/// Outcome of resolving a demanded declaration name against the
/// AlephIR hits: exactly one declaration, none, or an ambiguity that
/// must be refused rather than silently resolved to the first
/// suffix match.
enum HitPick {
    One(DeclHit),
    None,
    Ambiguous(Vec<String>),
}

fn pick_hit(hits: Vec<DeclHit>, name: &str) -> HitPick {
    // Resolution tiers, strictest first: full-name equality, then
    // dotted-suffix equality (module.name), then bare suffix. At
    // every tier, more than one candidate is an ambiguity refusal —
    // never a silent first match.
    let tiers: [Vec<&DeclHit>; 3] = [
        hits.iter().filter(|h| h.name == name).collect(),
        hits.iter()
            .filter(|h| h.name.ends_with(&format!(".{name}")))
            .collect(),
        hits.iter().filter(|h| h.name.ends_with(name)).collect(),
    ];
    for tier in &tiers {
        match tier.len() {
            0 => continue,
            1 => return HitPick::One((*tier[0]).clone()),
            _ => {
                return HitPick::Ambiguous(
                    tier.iter().map(|h| h.name.clone()).collect(),
                )
            }
        }
    }
    HitPick::None
}

struct Admission {
    admitted: bool,
    candidates: Vec<String>,
    obstruction: String,
    text: String,
}

fn admission(
    cfg: &OpsConfig,
    demand: &Demand,
    corpus_stmt: &Option<(DeclHit, String)>,
    corpus_ambiguous: Option<&str>,
    budget_reserved: bool,
    accountant: &BudgetAccountant,
) -> Admission {
    let mut candidates: Vec<String> = Vec::new();
    let mut obstruction = String::new();
    match demand.kind.as_str() {
        "identity" => {
            let stmt = demand.fields.get("stmt").cloned().unwrap_or_default();
            if !stmt.contains(" == ") {
                obstruction = format!(
                    "malformed identity demand: statement {stmt:?} has no ' == ' — no checker can be admitted for it"
                );
            } else {
                for (table, label) in [
                    (SEED_KNOWLEDGE, "seed knowledge base"),
                    (CORPUS_KNOWLEDGE, "corpus knowledge base"),
                ] {
                    if let Some((name, _)) = table
                        .iter()
                        .find(|(_, known)| norm_stmt(known) == norm_stmt(&stmt))
                    {
                        candidates.push(format!(
                            "RationalIdentityChecker via {label} record {name}"
                        ));
                    }
                }
                candidates.push(
                    "RationalIdentityChecker (domain::verification)".to_string(),
                );
            }
        }
        "corpus_identity" => match corpus_ambiguous {
            Some(text) => {
                obstruction = text.to_string();
            }
            None => match corpus_stmt {
            Some((hit, _)) => {
                candidates.push(format!(
                    "RationalIdentityChecker via AlephIR declaration {} ({})",
                    hit.name, hit.module
                ));
            }
            None => {
                obstruction = if cfg.aleph_ir_bin.is_none() {
                    "corpus demand but no aleph-ir binary configured: nothing can be retrieved, so nothing can be admitted".to_string()
                } else {
                    format!(
                        "no statement-carrying AlephIR declaration retrieved for name {:?}",
                        demand.fields.get("name").cloned().unwrap_or_default()
                    )
                };
            }
            },
        },
        "coda_packet" | "prime_analyze" | "prime_repair" | "ddc_descent" => {
            let payload = demand.fields.get("payload").cloned().unwrap_or_default();
            match parse_json(&payload) {
                Ok(Json::Obj(_)) => {
                    candidates.push(match demand.kind.as_str() {
                        "coda_packet" => "CODA coordinate_packet + verify_coordinate_certificate (bridge, ANA-013)".to_string(),
                        "prime_analyze" => "Prime ObstructionCalculus.analyze_1cochain (bridge, ANA-009)".to_string(),
                        "prime_repair" => "Prime ObstructionCalculus.repair_to_closed_l2 (bridge, ANA-009)".to_string(),
                        _ => "DDC DescentProjector + tape.validate_tape (bridge, ANA-008)".to_string(),
                    });
                }
                _ => {
                    obstruction = "bridge demand payload is not a JSON object — no bridge operad admitted".to_string();
                }
            }
        }
        "signed_repair" | "signed_lift" | "signed_report" | "cycle_sign_check" => {
            let spec = demand.fields.get("graph").cloned().unwrap_or_default();
            let protected = parse_usize_list(
                &demand.fields.get("protected").cloned().unwrap_or_default(),
            );
            match parse_graph(&spec).and_then(|(n, edges, _)| {
                SignedGraph::try_new(n, &edges)
                    .map(|_| (n, edges))
                    .map_err(|e| format!("graph refused: {e:?}"))
            }) {
                Ok(_) => {
                    let _ = protected;
                    candidates.push(match demand.kind.as_str() {
                        "signed_repair" => "signed::identify + signed::stacked_cycle_repair, audited by SignedGraphChecker".to_string(),
                        "signed_lift" => "signed::admit_lambda, audited by fresh signed::identify".to_string(),
                        "signed_report" => "signed::identify + signed::simple_cycle_signs (defect report)".to_string(),
                        _ => "signed::cycle_sign (exact GF(2) recomputation)".to_string(),
                    });
                }
                Err(e) => obstruction = e,
            }
        }
        "quotient_kan" => {
            candidates.push(
                "kan::left_kan coend quotient (fixture scope: arrow-category collapse, audited by independent union-find; NOT the general Symbol Game MSS-N descent criterion)".to_string(),
            );
        }
        _ => {
            obstruction =
                "no retrieval hit and no executable owner for this demand kind".to_string();
        }
    }
    // When the caller already reserved this demand's global charge
    // (execute_one does, before branching), the budget condition for
    // THIS demand is satisfied by that reservation; the accountant's
    // raw exhaustion state then describes the NEXT demand, not this
    // one.
    let budget_exhausted = !budget_reserved && accountant.exhausted();
    let admitted = !candidates.is_empty() && !budget_exhausted;
    let out = gate(GateInput {
        harness_verdict: if candidates.is_empty() {
            HarnessVerdict::Inconclusive
        } else {
            HarnessVerdict::Pass
        },
        effective_reject: false,
        open_obligation: candidates.is_empty(),
        budget_exhausted,
        stalled: false,
    });
    let text = format!(
        "{} [{:?}/{}]: candidates [{}]{}",
        if admitted { "ADMITTED" } else { "REFUSED" },
        out.terminal,
        out.reason,
        candidates.join("; "),
        if obstruction.is_empty() {
            String::new()
        } else {
            format!("; obstruction: {obstruction}")
        }
    );
    Admission {
        admitted,
        candidates,
        obstruction,
        text,
    }
}

/// The Prime 002 CanContinue payload for the repair loop. Only the
/// predicates this loop can actually witness under the canonical
/// conjunct contracts are variable; the four it cannot witness
/// (next_carrier_declared, adapter_sound, detector_adequate,
/// skeleton_preserved) and minimal_lift are fixed false — never
/// equated with the weaker observations the loop does make (a
/// constructed next graph, one passed certificate check, a
/// successful identify(), two equal invariants).
fn prime002_payload(has_obligation: bool, has_witness: bool, budget_remains: bool) -> String {
    format!(
        "{{\"has_obligation\":{},\"has_witness\":{},\"next_carrier_declared\":false,\"adapter_sound\":false,\"detector_adequate\":false,\"minimal_lift\":false,\"skeleton_preserved\":false,\"budget_remains\":{}}}",
        has_obligation, has_witness, budget_remains
    )
}

fn execute_one(
    cfg: &OpsConfig,
    store: &mut Store,
    accountant: &mut BudgetAccountant,
    corpus: &CorpusInfo,
    demand: &Demand,
    started: Instant,
) -> OpsReceipt {
    let mut r = base_receipt(demand);
    let key = r.demand_key.clone();
    r.retrieved.push(corpus.record.clone());

    // Reserve -> Execute -> Settle (PR #2044 AMBER review): the
    // global operation charge for this demand is reserved BEFORE
    // any branch executes — including the tamper-check branch, which
    // is an executable branch like any other and is NOT exempt.
    // `BudgetAccountant` has no refund/settle path: a reservation is
    // the charge, and the terminal gate reads the settled state.
    // A refused reservation produces a stalled receipt with no
    // execution at all; the post-execution reservation that used to
    // sit in `finish` (attempted, failure discarded) is gone.
    if let Err(e) = accountant.reserve(1, 1, 1, "ops-demand") {
        r.woland_admission = format!(
            "REFUSED [budget]: global budget reservation failed before execution: {e}"
        );
        r.obstruction =
            "global operation budget exhausted before this demand could reserve its charge"
                .to_string();
        r.verification = "none run: budget reservation refused this demand before any mathematics executed (policy: every executable branch, including tamper checks, reserves one global unit before executing; there is no post-execution charge)".to_string();
        r.disposition = OpsDisposition::Stalled;
        return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
    }

    // OE-011 path: tamper check against a stored receipt line. This
    // is a store-integrity demand: admission is the target lookup,
    // the only candidate is digest recomputation, and no mathematical
    // operad executes.
    if demand.kind == "tamper_check" {
        r.candidates = vec![
            "receipt digest recomputation (SHA-256 over canonical fields)".to_string(),
        ];
        r.woland_admission =
            "ADMITTED [store-integrity]: candidate = receipt digest recomputation".to_string();
        let target = demand.fields.get("receipt_id").cloned().unwrap_or_default();
        let field = demand.fields.get("field").cloned().unwrap_or_default();
        let value = demand.fields.get("value").cloned().unwrap_or_default();
        let line = store
            .lines
            .iter()
            .find(|l| {
                parse_receipt_line(l).map(|sr| sr.id == target).unwrap_or(false)
            })
            .cloned();
        match line {
            Some(line) => {
                let tampered = tamper_line(&line, &field, &value);
                let stored_digest = parse_receipt_line(&line)
                    .map(|sr| sr.digest)
                    .unwrap_or_default();
                let recomputed = verify_receipt_line(&tampered).unwrap_or_default();
                if recomputed != stored_digest {
                    r.obstruction = format!("receipt {target} field {field} altered");
                    r.verification = format!(
                        "digest recompute mismatch: stored {stored_digest} != recomputed {recomputed}; receipt rejected"
                    );
                    r.disposition = OpsDisposition::TamperRejected;
                    return finish(cfg, store, accountant, r, HarnessVerdict::Fail, false, started);
                }
                r.verification = "tamper attempt did not alter a digest-bound field".to_string();
                r.disposition = OpsDisposition::Residual;
                return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
            }
            None => {
                r.obstruction = format!("receipt {target} not in store");
                r.verification = "no such receipt".to_string();
                return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
            }
        }
    }

    // ---- Retrieval -------------------------------------------------
    let store_hit = store.by_key.get(&key).cloned();
    if let Some(prev) = &store_hit {
        if let Ok(sr) = parse_receipt_line(prev) {
            r.retrieved.push(format!(
                "receipt-store hit: {} ({})",
                sr.id, sr.disposition
            ));
        }
    }
    // AlephIR structured retrieval. For `corpus_identity` the demand
    // names a declaration and carries no statement: what retrieval
    // returns (via inspect) IS the statement that will execute.
    let mut corpus_stmt: Option<(DeclHit, String)> = None;
    let mut corpus_ambiguous: Option<String> = None;
    if demand.kind == "corpus_identity" {
        let name = demand.fields.get("name").cloned().unwrap_or_default();
        match alephir_query(cfg, corpus, &name, false) {
            Ok(hits) => {
                for h in &hits {
                    r.retrieved.push(format!(
                        "alephir hit: {} (module {}, kind {})",
                        h.name, h.module, h.kind
                    ));
                }
                match pick_hit(hits, &name) {
                    HitPick::One(hit) => {
                        if let Some(stmt) = alephir_inspect_statement(cfg, corpus, &hit) {
                            r.retrieved.push(format!(
                                "alephir inspect {}: statement retrieved: {stmt}",
                                hit.name
                            ));
                            corpus_stmt = Some((hit, stmt));
                        }
                    }
                    HitPick::None => {}
                    HitPick::Ambiguous(names) => {
                        // Ambiguity is a refusal, never a silent
                        // first-suffix-match selection (PR #2044
                        // AMBER review): two declarations whose
                        // names collide on the demand's name leave
                        // the demand unowned until it is stated
                        // exactly.
                        let text = format!(
                            "ambiguous AlephIR name match for {name:?}: {} declarations match ({}); refusing to select one silently",
                            names.len(),
                            names.join(", ")
                        );
                        r.retrieved.push(format!("alephir: {text}"));
                        corpus_ambiguous = Some(text);
                    }
                }
            }
            Err(e) => r.retrieved.push(format!("alephir query failed: {e}")),
        }
    } else if demand.kind == "identity" {
        // Query by the seed/corpus record name when the statement is
        // a known record, else by demand id (receipt declarations).
        let needle = demand
            .fields
            .get("stmt")
            .and_then(|s| {
                SEED_KNOWLEDGE
                    .iter()
                    .chain(CORPUS_KNOWLEDGE.iter())
                    .find(|(_, known)| norm_stmt(known) == norm_stmt(s))
                    .map(|(name, _)| name.to_string())
            })
            .unwrap_or_else(|| demand.id.clone());
        match alephir_query(cfg, corpus, &needle, false) {
            Ok(hits) => {
                for h in &hits {
                    r.retrieved.push(format!(
                        "alephir hit: {} (module {}, kind {})",
                        h.name, h.module, h.kind
                    ));
                }
            }
            Err(e) => r.retrieved.push(format!("alephir query: {e}")),
        }
    }

    // ---- Woland admission (pre-execution) --------------------------
    let adm = admission(cfg, demand, &corpus_stmt, corpus_ambiguous.as_deref(), true, accountant);
    r.candidates = adm.candidates.clone();
    r.woland_admission = adm.text.clone();
    if !adm.admitted {
        r.obstruction = adm.obstruction.clone();
        if adm.obstruction.starts_with("no retrieval hit") {
            // Unowned demand kinds keep the run-001 residual shape:
            // a bounded-assistance request, recorded, nothing spent.
            r.obligations.push(format!(
                "bounded assistance request: one bounded LLM proposal for demand kind '{}' with max_calls=1, max_tokens=2000; proposal would return as an unverified candidate requiring host-checker verification before any verified status",
                demand.kind
            ));
        }
        r.verification =
            "none run: Woland admission refused this demand before any mathematics executed"
                .to_string();
        r.disposition = OpsDisposition::Residual;
        return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
    }

    execute_kind(
        cfg,
        store,
        accountant,
        demand,
        r,
        store_hit.is_some(),
        corpus_stmt,
        started,
    )
}

fn tamper_line(line: &str, field: &str, value: &str) -> String {
    let pat = format!("\"{field}\":\"");
    if let Some(start) = line.find(&pat) {
        let vstart = start + pat.len();
        if let Some(end) = line[vstart..].find('"') {
            let mut out = line.to_string();
            out.replace_range(vstart..vstart + end, value);
            return out;
        }
    }
    line.to_string()
}

fn execute_kind(
    cfg: &OpsConfig,
    store: &mut Store,
    accountant: &mut BudgetAccountant,
    demand: &Demand,
    mut r: OpsReceipt,
    reused: bool,
    corpus_stmt: Option<(DeclHit, String)>,
    started: Instant,
) -> OpsReceipt {
    match demand.kind.as_str() {
        "identity" | "corpus_identity" => {
            // For corpus_identity the executed statement is the one
            // AlephIR retrieval returned. If the demand ALSO claims a
            // statement and it differs from the retrieved one, the
            // claimed statement is the actual ask: it executes (and
            // fails on its own merits), and the mismatch is recorded.
            let mut stmt = demand.fields.get("stmt").cloned().unwrap_or_default();
            if demand.kind == "corpus_identity" {
                let retrieved_stmt = corpus_stmt
                    .as_ref()
                    .map(|(_, s)| s.clone())
                    .unwrap_or_default();
                if stmt.is_empty() {
                    stmt = retrieved_stmt.clone();
                } else if norm_stmt(&stmt) != norm_stmt(&retrieved_stmt) {
                    r.obstruction = format!(
                        "claimed statement differs from the retrieved AlephIR statement: retrieved {retrieved_stmt:?}, claimed {stmt:?} — executing the claimed statement"
                    );
                }
                // Verified-result CACHING (PR #2044 AMBER review —
                // this is NOT mathematical certificate verification,
                // and the record must not call it that): an ELIGIBLE
                // prior receipt (successful verification disposition,
                // digest verified at store load) for this demand key
                // carries a statement record binding the statement to
                // the checker's config hash. Matching that record
                // against the freshly retrieved statement and the
                // current config hash establishes only the
                // association (prior verified result, same statement,
                // same checker configuration, intact provenance) —
                // SameStatement(s, s') and SameConfig(K, K') do not
                // imply True(s); the identity itself is not
                // re-checked mathematically on this path. Authority
                // rests on the prior receipt's verified disposition
                // plus the store's digest integrity. The computation
                // avoided is the checker run. The CODA path below is
                // the one that performs certificate verification.
                // The original record and the source receipt
                // reference are carried forward onto this receipt,
                // so a third identical demand still finds them (the
                // store indexes the LATEST receipt by demand key).
                if stmt == retrieved_stmt {
                    if let Some(prev) = eligible_prior(store, &r.demand_key) {
                        let cert = prev.certificate.clone();
                        if let Ok(parsed) = parse_json(&cert) {
                            let cert_stmt = parsed.get("statement").and_then(|v| v.as_str()).unwrap_or_default();
                            let cert_checker = parsed.get("checker").and_then(|v| v.as_str()).unwrap_or_default();
                            let cert_hash = parsed.get("config_hash").and_then(|v| v.as_str()).unwrap_or_default();
                            if cert_stmt == retrieved_stmt
                                && cert_checker == "rational_identity"
                                && cert_hash == RationalIdentityChecker.config_hash()
                            {
                                let source = if prev.source_receipt.is_empty() {
                                    prev.id.clone()
                                } else {
                                    prev.source_receipt.clone()
                                };
                                r.operads.push(format!(
                                    "verified-result cache lookup (statement + checker + config binding against prior receipt {source}); checker NOT re-executed"
                                ));
                                r.certificate = cert;
                                r.reuse_kind = "verified_result_cache".to_string();
                                r.source_receipt = source.clone();
                                r.verification = format!(
                                    "verified-result CACHE hit for {:?} (not certificate verification): prior receipt {source} (disposition {}) carries a statement record matching the freshly retrieved statement and the current checker config hash, with store digest integrity verified; the identity was NOT re-verified mathematically in this run — authority rests on the prior verified disposition; reuse categories demonstrated: retrieval + verified-result caching + computational (checker skipped)",
                                    demand.fields.get("name").cloned().unwrap_or_default(),
                                    prev.disposition
                                );
                                r.disposition = OpsDisposition::Reused;
                                return finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started);
                            }
                        }
                    } else if reused {
                        r.retrieved.push(
                            "prior receipt for this demand key is NOT reuse-eligible (no successful verification disposition); executing in full".to_string(),
                        );
                    }
                }
            }
            // Structural retrieval over the seed knowledge base:
            // normalized-statement equality, then normal-form equality
            // is decided by the checker itself at verification time.
            for (name, known) in SEED_KNOWLEDGE {
                if norm_stmt(known) == norm_stmt(&stmt) {
                    r.retrieved.push(format!("seed knowledge base: {name}"));
                }
            }
            // Structural (reformulation) retrieval: a stored identity
            // or seed whose two sides are pairwise normal-form-equal
            // to this demand's sides is the same result in another
            // form. The checker is the normal-form oracle; both side
            // equalities must pass.
            if let Some((lhs, rhs)) = stmt.split_once(" == ") {
                let mut candidates: Vec<(String, String)> = SEED_KNOWLEDGE
                    .iter()
                    .map(|(n, s)| (n.to_string(), s.to_string()))
                    .collect();
                for line in &store.lines {
                    if let Ok(sr) = parse_receipt_line(line) {
                        if sr.kind == "identity" {
                            if let Some(s) = sr.demand.split("stmt=").nth(1) {
                                candidates.push((sr.id.clone(), s.trim().to_string()));
                            }
                        }
                    }
                }
                for (name, cand) in candidates {
                    if norm_stmt(&cand) == norm_stmt(&stmt) {
                        continue;
                    }
                    if let Some((cl, cr)) = cand.split_once(" == ") {
                        let (ok_l, _) = identity_check(&demand.id, &format!("{lhs} == {cl}"));
                        let (ok_r, _) = identity_check(&demand.id, &format!("{rhs} == {cr}"));
                        if ok_l && ok_r {
                            r.retrieved.push(format!(
                                "structural match (normal-form equivalence of both sides): {name}"
                            ));
                            r.operads.push(
                                "structural retrieval via RationalIdentityChecker side-equality".to_string(),
                            );
                            break;
                        }
                    }
                }
            }
            let (pass, verdict) = identity_check(&demand.id, &stmt);
            r.operads.push("RationalIdentityChecker (domain::verification)".to_string());
            if pass {
                r.certificate = format!(
                    "{{\"statement\":{},\"checker\":\"rational_identity\",\"config_hash\":{}}}",
                    json_escape(&stmt),
                    json_escape(&RationalIdentityChecker.config_hash())
                );
                r.verification = format!(
                    "rational_identity checker verdict {verdict}: polynomial normal forms equal over Q^n (exact)"
                );
                if reused {
                    // A prior receipt was retrieved but the checker
                    // re-executed in full: retrieval happened,
                    // computation was NOT avoided, and the record
                    // says so.
                    r.reuse_kind = "retrieval_recompute".to_string();
                    let prev_id = store
                        .by_key
                        .get(&r.demand_key)
                        .and_then(|l| parse_receipt_line(l).ok())
                        .map(|sr| sr.id)
                        .unwrap_or_default();
                    r.source_receipt = prev_id;
                }
                r.disposition = if reused {
                    OpsDisposition::Reused
                } else {
                    OpsDisposition::Verified
                };
                finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started)
            } else {
                // Counterexample search at exact rational points.
                let mut cex = String::new();
                if let Ok(vars) = free_vars_of_comparison(&stmt) {
                    for point in ["2", "3", "-1", "1/2"] {
                        let binds = vars
                            .iter()
                            .map(|v| format!("{v}={point}"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let inst = format!("{stmt} with {binds}");
                        if let Ok(false) = check_rational_claim_str(&inst) {
                            cex = format!("counterexample at {binds}: instance evaluates false");
                            break;
                        }
                    }
                }
                r.obstruction = "identity refuted by exact normal-form comparison".to_string();
                r.verification = if cex.is_empty() {
                    format!("rational_identity checker verdict {verdict}: normal forms differ")
                } else {
                    format!("rational_identity checker verdict {verdict}; {cex}")
                };
                r.antibodies.push("false-assertion rejection (exact counterexample)".to_string());
                r.disposition = OpsDisposition::Rejected;
                finish(cfg, store, accountant, r, HarnessVerdict::Fail, false, started)
            }
        }
        "signed_repair" | "signed_lift" | "signed_report" => {
            let spec = demand.fields.get("graph").cloned().unwrap_or_default();
            let protected = parse_usize_list(&demand.fields.get("protected").cloned().unwrap_or_default());
            let (n, edges, _) = match parse_graph(&spec) {
                Ok(v) => v,
                Err(e) => {
                    r.obstruction = e;
                    return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
                }
            };
            let graph = match SignedGraph::try_new(n, &edges) {
                Ok(g) => g,
                Err(e) => {
                    r.obstruction = format!("graph refused: {e:?}");
                    return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
                }
            };
            let before = match identify(&graph, &protected) {
                Ok(i) => i,
                Err(e) => {
                    r.obstruction = format!("identify refused: {e:?}");
                    return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
                }
            };
            r.obstruction = format!(
                "signed graph: phi={}, syndrome class {}, h1={}",
                before.phi.label(),
                before.obstruction_id(),
                before.h1_dimension
            );
            if demand.kind == "signed_report" {
                // Projection-obstruction style report: local data
                // (per-cycle signs) vs the global class. The demand is
                // to detect and report the defect; a nonzero syndrome
                // is a successful detection, recorded as the
                // obstruction, not a failed execution.
                let (signs, _ops) = simple_cycle_signs(&graph);
                let global_zero = before.sign_class_zero();
                r.repair_or_lift = format!(
                    "local cycle signs {signs:?}; global sign class zero = {global_zero}"
                );
                r.obstruction = if global_zero {
                    format!("{}; no local-to-global defect", r.obstruction)
                } else {
                    format!(
                        "{}; LOCAL-TO-GLOBAL DEFECT: local cycle signs {signs:?} do not descend to a global section (nonzero syndrome)",
                        r.obstruction
                    )
                };
                r.verification = "identify() recomputed in this run; the syndrome above is the recomputed defect".to_string();
                r.disposition = OpsDisposition::Verified;
                return finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started);
            }
            if demand.kind == "signed_repair" {
                let attempts: usize = demand
                    .fields
                    .get("attempts")
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(1);
                // Continuation-guarded repair loop (OE-012 shape when
                // attempts > 1): each attempt reserves budget; Prime
                // 002 CanContinue is consulted through the bridge.
                let mut current = graph.clone();
                let mut last_note = String::new();
                let mut healed = false;
                let mut certificate = None;
                let mut step_succeeded = false;
                // Budget discipline (corrective pass): a demand may
                // carry a LOCAL budget, but it can only ever CONSTRAIN
                // the run-wide budget, never replace it. The effective
                // cap is min(local, global remaining) and EVERY
                // attempt is charged to the GLOBAL accountant.
                let local_budget: Option<u64> = demand
                    .fields
                    .get("budget")
                    .and_then(|v| v.parse().ok());
                let snap = accountant.snapshot();
                let global_remaining = snap.max_calls.saturating_sub(snap.spent_calls);
                let effective_cap = local_budget
                    .map(|b| b.min(global_remaining))
                    .unwrap_or(global_remaining);
                let mut attempts_made: u64 = 0;
                for attempt in 0..attempts {
                    if attempts_made >= effective_cap {
                        // The effective budget (not the attempt
                        // count) ends the sequence: more attempts
                        // were requested than min(local, global
                        // remaining) allows.
                        last_note = format!(
                            "{last_note}; effective continuation budget exhausted at attempt {} of {} requested (cap = min(local {}, global remaining {}))",
                            attempts_made,
                            attempts,
                            local_budget.map(|b| b.to_string()).unwrap_or_else(|| "none".to_string()),
                            global_remaining
                        );
                        r.disposition = OpsDisposition::Stalled;
                        break;
                    }
                    match accountant.reserve(1, 1, 1, "repair-attempt") {
                        Ok(_) => attempts_made += 1,
                        Err(_) => {
                            last_note = format!(
                                "{last_note}; global budget refused attempt {} of {} requested",
                                attempts_made + 1,
                                attempts
                            );
                            r.disposition = OpsDisposition::Stalled;
                            break;
                        }
                    }
                    match stacked_cycle_repair(&current, &protected) {
                        Ok(rep) => {
                            step_succeeded = true;
                            if certificate.is_none() {
                                certificate = Some(rep.certificate.clone());
                            }
                            current = rep.graph.clone();
                            last_note = format!(
                                "stacked_cycle_repair attempt {}: phi {} -> {}",
                                attempt + 1,
                                rep.before.phi.label(),
                                rep.after.phi.label()
                            );
                            if rep.after.phi.floor == 0 {
                                healed = true;
                                break;
                            }
                        }
                        Err(e) => {
                            // Retry shape: the loop does not stop at
                            // the first refusal; the budget guard is
                            // what terminates a nonterminating sequence.
                            last_note = format!(
                                "stacked_cycle_repair attempt {} refused: {e:?}",
                                attempt + 1
                            );
                            if attempts == 1 {
                                break;
                            }
                        }
                    }
                    if attempts > 1 {
                        match heal_once(&current, &protected) {
                            Ok(h) => {
                                step_succeeded = true;
                                current = h.graph.clone();
                                if h.after.phi.floor == 0 {
                                    healed = true;
                                }
                            }
                            Err(e) => {
                                last_note = format!("{last_note}; heal_once refused: {e:?}");
                            }
                        }
                    }
                }
                r.repair_or_lift = last_note.clone();
                // Independent verification FIRST (Prime 002's
                // witnessed predicates below are derived from these
                // results): SignedGraphChecker audits the repair
                // certificate against the ORIGINAL graph
                // (audit_stacked_certificate), plus a fresh identify()
                // on the repaired graph.
                let cert_verdict = match &certificate {
                    Some(cert) => {
                        let req = VerificationRequest::new(
                            &demand.id,
                            Claim::SignedGraphRepair {
                                vertices: n,
                                edges: edges.clone(),
                                protected: protected.clone(),
                            },
                            Some(Witness::SignedGraphRepair(cert.clone())),
                            "signed_graph",
                            "1",
                            SignedGraphChecker.config_hash(),
                        );
                        format!("{:?}", SignedGraphChecker.check(&req).verdict)
                    }
                    None => "no certificate produced".to_string(),
                };
                let re = identify(&current, &protected);
                let re_ok = re
                    .as_ref()
                    .map(|i| i.phi.floor == 0 && i.protected_sign == before.protected_sign)
                    .unwrap_or(false);
                if attempts > 1 {
                    // Prime 002 CanContinue on predicates witnessed
                    // under the CANONICAL conjunct contracts
                    // (atlas/ANA-009-PRIME-ALGOS/docs/
                    // residual_aware_can_continue.md §1.1 and
                    // levels/level_05_prime_002_continuation_and_
                    // can_continue.md §2). The contracts set the
                    // evidence bar; weaker observations made by this
                    // loop do NOT meet it and are sent false:
                    // - has_obligation: a non-zero residual /
                    //   unresolved obligation exists — the unhealed
                    //   obstruction. (Witnessed.)
                    // - has_witness: conjunct 2 in the reconciliation
                    //   document reads "a dual witness certificate χ
                    //   or replay certificate certifies the current
                    //   step" — the produced repair certificate is
                    //   exactly that. (Witnessed when one exists.)
                    // - next_carrier_declared: conjunct 3's sealed
                    //   evidence is a BoundCarrierManifest (carrier
                    //   digest and d0 boundary operator declared).
                    //   The loop constructs the next graph but
                    //   declares neither a digest nor a d0.
                    //   NOT witnessed -> false.
                    // - adapter_sound: conjunct 4 requires an adapter
                    //   check certifying soundness WITH an explicit
                    //   loss ledger L_adapter. The host checker's
                    //   Pass on one certificate is instance
                    //   correctness, not a booked loss ledger.
                    //   NOT witnessed -> false.
                    // - detector_adequate: conjunct 5 requires
                    //   DetectorAdequacy evidence — a detector
                    //   configured for the target carrier separating
                    //   claim from counterclaim. identify() merely
                    //   running exhibits no such evidence.
                    //   NOT witnessed -> false.
                    // - minimal_lift: nothing here measures
                    //   minimality of a lift. NOT witnessed -> false.
                    // - skeleton_preserved: conjunct 7 requires the
                    //   certified lower data preserved (or the loss
                    //   booked in a LossLedger). Protected-sign and
                    //   H1-dimension equality are two SELECTED
                    //   invariants, not the certified skeleton, and
                    //   no loss ledger is booked. NOT witnessed ->
                    //   false.
                    // - budget_remains: attempts remain under the
                    //   effective cap AND the global accountant is
                    //   not exhausted. (Witnessed.)
                    // - gtla_refusal: not sent in the payload — the
                    //   bridge defaults it to false; no GTLA refusal
                    //   has been issued in this run, which is the
                    //   run-state fact that default records.
                    let skeleton_equal = re
                        .as_ref()
                        .map(|i| {
                            i.protected_sign == before.protected_sign
                                && i.h1_dimension == before.h1_dimension
                        })
                        .unwrap_or(false);
                    let budget_remains =
                        attempts_made < effective_cap && !accountant.exhausted();
                    let payload = prime002_payload(
                        !healed,
                        certificate.is_some(),
                        budget_remains,
                    );
                    match bridge_call(cfg, "can_continue", &payload) {
                        Ok(out) => {
                            let cc = match bridge_verified(&out) {
                                Ok((_, parsed)) => parsed
                                    .get("can_continue")
                                    .and_then(|v| v.as_bool())
                                    .map(|b| b.to_string())
                                    .unwrap_or_else(|| "unparsable".to_string()),
                                Err(e) => format!("response rejected: {e}"),
                            };
                            r.can_continue = format!(
                                "Prime 002 CanContinue = {cc} on contract-witnessed predicates [has_obligation={}, has_witness={}, next_carrier_declared=false (unwitnessed: no BoundCarrierManifest), adapter_sound=false (unwitnessed: no LossLedger), detector_adequate=false (unwitnessed: no DetectorAdequacy evidence), minimal_lift=false (unwitnessed), skeleton_preserved=false (unwitnessed: protected-sign/H1 equality is not the certified skeleton; selected invariants equal = {}), budget_remains={}]",
                                !healed,
                                certificate.is_some(),
                                skeleton_equal,
                                budget_remains
                            );
                        }
                        Err(e) => r.can_continue = format!("Prime 002 CanContinue unavailable: {e}"),
                    }
                }
                r.repair_or_lift = last_note;
                r.verification = format!(
                    "signed_graph checker verdict {cert_verdict} on the repair certificate against the original graph; fresh identify() on repaired graph: protected sign preserved and floor 0 = {re_ok}"
                );
                if healed && re_ok && cert_verdict == "Pass" {
                    r.disposition = if reused {
                        OpsDisposition::Reused
                    } else {
                        OpsDisposition::Repaired
                    };
                    return finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started);
                }
                if r.disposition == OpsDisposition::Stalled {
                    return finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started);
                }
                r.obligations.push("repair did not clear the obstruction under the protected constraints".to_string());
                finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
            } else {
                // signed_lift: admit_lambda on the named edge — a
                // structural move admitted only if it does not erase
                // the protected distinction and does not raise Phi.
                let edge: usize = demand
                    .fields
                    .get("edge")
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0);
                match admit_lambda(&graph, &protected, edge) {
                    Ok(lifted) => {
                        let after = identify(&lifted, &protected).expect("identify lifted");
                        r.repair_or_lift = format!(
                            "admit_lambda edge {edge}: phi {} -> {}; protected sign {} -> {}",
                            before.phi.label(),
                            after.phi.label(),
                            before.protected_sign,
                            after.protected_sign
                        );
                        let sign_ok = after.protected_sign == before.protected_sign;
                        let phi_ok = !after.phi.increases_over(before.phi);
                        r.verification = format!(
                            "fresh identify() on lifted graph: protected sign preserved = {sign_ok}, phi not increased = {phi_ok}"
                        );
                        r.disposition = OpsDisposition::Lifted;
                        finish(
                            cfg,
                            store,
                            accountant,
                            r,
                            if sign_ok && phi_ok { HarnessVerdict::Pass } else { HarnessVerdict::Fail },
                            false,
                            started,
                        )
                    }
                    Err(e) => {
                        r.obstruction = format!("{r_obstruction} ; lift refused: {e:?}", r_obstruction = r.obstruction);
                        r.obligations.push("structural lift not justified on this edge".to_string());
                        finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                    }
                }
            }
        }
        "coda_packet" | "prime_analyze" | "prime_repair" | "ddc_descent" => {
            let payload = demand.fields.get("payload").cloned().unwrap_or_default();
            let op = match demand.kind.as_str() {
                "coda_packet" => "coda_packet",
                "prime_analyze" => "prime_analyze",
                "prime_repair" => "prime_repair",
                _ => "ddc_descent",
            };
            // CERTIFICATE REUSE (OE-010, run 002): an ELIGIBLE prior
            // receipt (successful verification disposition, digest
            // verified) for this CODA demand carries the certificate
            // itself. Verify THAT — via the CODA verifier over the
            // bridge — without re-running `coordinate_packet`. This
            // is mathematical certificate verification (the stored
            // certificate is rechecked by its own verifier), unlike
            // the identity path's verified-result caching. The
            // solver is not invoked on this path at all.
            if op == "coda_packet" {
                if let Some(prev) = eligible_prior(store, &r.demand_key) {
                    let cert = prev.certificate.clone();
                    if !cert.is_empty() {
                        match bridge_call(cfg, "coda_verify_cert", &cert) {
                            Ok(out) => match bridge_verified(&out) {
                                Ok((true, _)) => {
                                    r.operads.push(
                                        "CODA verify_coordinate_certificate on the STORED certificate (bridge, ANA-013); coordinate_packet NOT re-executed".to_string(),
                                    );
                                    r.verification = format!(
                                        "certificate reuse: the stored CODA certificate from {} was verified by verify_coordinate_certificate without reconstructing it; reuse categories demonstrated: retrieval + certificate + computational (packet solver skipped)",
                                        prev.id
                                    );
                                    r.certificate = cert;
                                    r.reuse_kind = "certificate_verification".to_string();
                                    r.source_receipt = if prev.source_receipt.is_empty() {
                                        prev.id.clone()
                                    } else {
                                        prev.source_receipt.clone()
                                    };
                                    r.disposition = OpsDisposition::Reused;
                                    return finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started);
                                }
                                Ok((false, _)) => {
                                    r.retrieved.push(
                                        "stored certificate FAILED verification; falling back to full execution".to_string(),
                                    );
                                }
                                Err(e) => {
                                    r.retrieved.push(format!(
                                        "stored certificate response unusable ({e}); falling back to full execution"
                                    ));
                                }
                            },
                            Err(e) => {
                                r.retrieved.push(format!(
                                    "certificate verification bridge call failed ({e}); falling back to full execution"
                                ));
                            }
                        }
                    }
                }
            }
            if op == "coda_packet" && reused && eligible_prior(store, &r.demand_key).is_none() {
                r.retrieved.push(
                    "prior receipt for this demand key is NOT reuse-eligible (no successful verification disposition); executing in full".to_string(),
                );
            }
            match bridge_call(cfg, op, &payload) {
                Ok(out) => {
                    r.operads.push(format!("bridge:{op} (canonical atlas implementation)"));
                    // Typed verification boundary: the response must
                    // parse and its top-level `verified` must be the
                    // boolean true. Anything else — unparsable,
                    // mistyped, nested — does not verify.
                    match bridge_verified(&out) {
                        Ok((verified, parsed)) => {
                            apply_bridge_result(&mut r, &parsed);
                            if op == "coda_packet" {
                                if let Some(cert) = parsed.get("certificate") {
                                    r.certificate = json_to_compact(cert);
                                }
                            }
                            if verified {
                                if r.disposition == OpsDisposition::Residual {
                                    r.disposition = if reused {
                                        OpsDisposition::Reused
                                    } else if op == "prime_repair" {
                                        OpsDisposition::Repaired
                                    } else if op == "ddc_descent" {
                                        OpsDisposition::Lifted
                                    } else {
                                        OpsDisposition::Verified
                                    };
                                }
                                finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started)
                            } else {
                                finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                            }
                        }
                        Err(e) => {
                            r.obstruction = format!("bridge response failed typed verification: {e}");
                            r.verification = format!(
                                "bridge response rejected at the typed verification boundary: {e}; raw response: {out}"
                            );
                            r.obligations.push("bridge response could not be typed-verified".to_string());
                            finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                        }
                    }
                }
                Err(e) => {
                    r.obstruction = format!("bridge execution failed: {e}");
                    r.obligations.push("bridge demand could not be executed".to_string());
                    finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                }
            }
        }
        "quotient_kan" => {
            // Finite example carried in the demand: two objects in J,
            // one object in C, functor collapsing both; set-valued D
            // with a relation identifying elements across the fibers.
            // Enabledness = category/functor/set-valued validation;
            // result = left Kan coend quotient classes; consistency =
            // independent union-find recomputation in this module.
            match kan_example() {
                Ok((classes, ops)) => {
                    r.operads.push("kan::left_kan (coend quotient)".to_string());
                    r.repair_or_lift = format!("quotient classes: {classes:?}");
                    r.verification = format!(
                        "independent union-find recomputation agrees with left_kan classes; validation ops counted {ops}"
                    );
                    r.disposition = if reused {
                        OpsDisposition::Reused
                    } else {
                        OpsDisposition::Verified
                    };
                    finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started)
                }
                Err(e) => {
                    r.obstruction = e;
                    finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                }
            }
        }
        "cycle_sign_check" => {
            let spec = demand.fields.get("graph").cloned().unwrap_or_default();
            let cycle = parse_usize_list(&demand.fields.get("cycle").cloned().unwrap_or_default());
            let (n, edges, _) = parse_graph(&spec).unwrap_or((0, Vec::new(), Vec::new()));
            match SignedGraph::try_new(n, &edges) {
                Ok(g) => match cycle_sign(&g, &cycle) {
                    Ok(s) => {
                        r.verification = format!("cycle_sign over {cycle:?} = {s} (exact GF(2) recomputation)");
                        r.obstruction = format!("cycle sign {s}");
                        r.disposition = OpsDisposition::Verified;
                        finish(cfg, store, accountant, r, HarnessVerdict::Pass, false, started)
                    }
                    Err(e) => {
                        r.obstruction = format!("cycle_sign refused: {e:?}");
                        finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                    }
                },
                Err(e) => {
                    r.obstruction = format!("graph refused: {e:?}");
                    finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
                }
            }
        }
        _ => {
            // Unknown demand: isolate the residual, record a bounded
            // assistance request, spend nothing.
            r.obstruction = "no retrieval hit and no executable owner for this demand kind".to_string();
            r.obligations.push(format!(
                "bounded assistance request: one bounded LLM proposal for demand kind '{}' with max_calls=1, max_tokens=2000; proposal would return as an unverified candidate requiring host-checker verification before any verified status",
                demand.kind
            ));
            r.verification = "none run: no checker applies to an unowned demand kind".to_string();
            r.disposition = OpsDisposition::Residual;
            finish(cfg, store, accountant, r, HarnessVerdict::Inconclusive, true, started)
        }
    }
}

/// Fold a bridge JSON result into the receipt, from the TYPED parse:
/// only fields that are actually JSON strings are read.
fn apply_bridge_result(r: &mut OpsReceipt, parsed: &Json) {
    let get = |k: &str| -> Option<String> {
        parsed.get(k).and_then(|v| v.as_str()).map(|s| s.to_string())
    };
    if let Some(o) = get("obstruction") {
        r.obstruction = o;
    }
    if let Some(v) = get("detail") {
        r.verification = v;
    }
    if let Some(v) = get("action") {
        r.repair_or_lift = v;
    }
    if let Some(v) = get("operad") {
        r.operads.push(v);
    }
}

/// The OE-007 finite quotient example, built from `finite` + `kan`.
///
/// J is the arrow category a -f-> b; C is the one-object discrete
/// category; K collapses both objects to the single object of C.
/// D(a) has 2 elements, D(b) has 3, and D(f) sends x to x. The coend
/// (left Kan extension along K) quotients the 5 fiber elements by the
/// relation (a, x) ~ (b, D(f)(x)): classes {a0,b0}, {a1,b1}, {b2}.
/// Enabledness is the category / functor / set-valued validation;
/// consistency is an independent union-find over the same relation,
/// written here, compared against `left_kan`'s class count and map.
fn kan_example() -> Result<(Vec<Vec<usize>>, u64), String> {
    let j = FiniteCategory::arrow2();
    let c = discrete(1);
    let violations = validate_category(&j);
    if !violations.is_empty() {
        return Err(format!("J is not a category: {violations:?}"));
    }
    let k = FinFunctor {
        obj_map: [("a".to_string(), "o0".to_string()), ("b".to_string(), "o0".to_string())]
            .into_iter()
            .collect(),
        mor_map: [
            ("id_a".to_string(), "id_o0".to_string()),
            ("id_b".to_string(), "id_o0".to_string()),
            ("f".to_string(), "id_o0".to_string()),
        ]
        .into_iter()
        .collect(),
    };
    let d = SetValued {
        obj_size: [("a".to_string(), 2), ("b".to_string(), 3)]
            .into_iter()
            .collect(),
        mor_fn: [
            ("id_a".to_string(), vec![0, 1]),
            ("id_b".to_string(), vec![0, 1, 2]),
            ("f".to_string(), vec![0, 1]),
        ]
        .into_iter()
        .collect(),
    };
    validate_functor(&j, &c, &k).map_err(|e| format!("functor not enabled: {e}"))?;
    validate_set_valued(&j, &d).map_err(|e| format!("set-valued not enabled: {e}"))?;
    let lan = left_kan(&j, &c, &k, &d).map_err(|e| format!("left_kan refused: {e}"))?;
    let classes_count = *lan.obj_size.get("o0").unwrap_or(&0);
    let mor = lan.mor_fn.get("id_o0").cloned().unwrap_or_default();

    // Independent recomputation: elements 0..5 are a0 a1 b0 b1 b2;
    // relation pairs from f: a0~b0, a1~b1.
    let mut parent: Vec<usize> = (0..5).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    for (x, y) in [(0usize, 2usize), (1, 3)] {
        let (rx, ry) = (find(&mut parent, x), find(&mut parent, y));
        if rx != ry {
            parent[rx] = ry;
        }
    }
    let mut by_root: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..5 {
        by_root.entry(find(&mut parent, i)).or_default().push(i);
    }
    let norm: Vec<Vec<usize>> = by_root.into_values().collect();
    if norm.len() != classes_count {
        return Err(format!(
            "quotient inconsistency: independent classes {} != left_kan {}",
            norm.len(),
            classes_count
        ));
    }
    // The induced map on the quotient for the identity of C is a
    // function on the class set: one entry per class, all distinct.
    if mor.len() != classes_count {
        return Err(format!(
            "left_kan class map has {} entries, expected one per class ({classes_count})",
            mor.len()
        ));
    }
    let distinct_map: std::collections::BTreeSet<&usize> = mor.iter().collect();
    if distinct_map.len() != classes_count {
        return Err("left_kan class map disagrees with its class count".to_string());
    }
    Ok((norm, 0))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg(tmp: &std::path::Path) -> OpsConfig {
        OpsConfig {
            store_dir: tmp.to_path_buf(),
            bridge: None,
            aleph_ir_bin: None,
            repo_root: PathBuf::from("."),
            max_ops: 10_000,
            corpus_files: Vec::new(),
        }
    }

    #[test]
    fn receipt_digest_roundtrip_and_tamper() {
        let dir = std::env::temp_dir().join("ops_test_receipts");
        let c = cfg(&dir);
        let receipts = run_demands(&c, "T-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("run");
        assert_eq!(receipts.len(), 1);
        let line = receipts[0].to_json();
        let recomputed = verify_receipt_line(&line).expect("digest recomputes");
        assert_eq!(recomputed, receipts[0].digest);
        let tampered = tamper_line(&line, "verification", "forged");
        assert_ne!(verify_receipt_line(&tampered).unwrap(), receipts[0].digest);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn reuse_key_ignores_demand_id() {
        let dir = std::env::temp_dir().join("ops_test_reuse");
        let c = cfg(&dir);
        let text = "A-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\nA-2 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n";
        let receipts = run_demands(&c, text).expect("run");
        assert_eq!(receipts[0].demand_key, receipts[1].demand_key);
        assert_eq!(receipts[1].disposition, OpsDisposition::Reused);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn false_identity_rejected_with_counterexample() {
        let dir = std::env::temp_dir().join("ops_test_false");
        let c = cfg(&dir);
        let receipts = run_demands(&c, "F-1 | identity | stmt=(x+1)**2 == x**2 + 1\n").expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Rejected);
        assert!(receipts[0].verification.contains("counterexample"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass: EVERY material field of a v2 receipt is
    /// digest-bound. Mutating any one of them must break verification
    /// (the run-001 OE-011 check covered a single field).
    #[test]
    fn digest_binds_every_material_field() {
        let dir = std::env::temp_dir().join("ops_test_bind_all");
        let c = cfg(&dir);
        let receipts = run_demands(&c, "B-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("run");
        let line = receipts[0].to_json();
        let digest = receipts[0].digest.clone();
        assert_eq!(verify_receipt_line(&line).unwrap(), digest);
        for (field, forged) in [
            ("verification", "forged-pass"),
            ("disposition", "REJECTED"),
            ("obstruction", "none"),
            ("repair_or_lift", "forged-repair"),
            ("woland_admission", "ADMITTED forged"),
            ("woland_terminal", "ForgedTerminal"),
            ("woland_reason", "forged"),
            ("can_continue", "forged"),
            ("demand", "B-1 | identity | stmt=x == x"),
            ("kind", "coda_packet"),
        ] {
            let tampered = tamper_line(&line, field, forged);
            assert_ne!(
                verify_receipt_line(&tampered).unwrap_or_default(),
                digest,
                "mutating field {field} must break the digest"
            );
        }
        // Expenditure is bound too.
        let tampered = line.replace("\"llm_calls\":0", "\"llm_calls\":7");
        assert_ne!(verify_receipt_line(&tampered).unwrap_or_default(), digest);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass: bridge verification is typed. Nested,
    /// mistyped, or string-embedded `verified` must NOT verify.
    #[test]
    fn bridge_verification_is_typed() {
        assert_eq!(
            bridge_verified("{\"verified\":true}").unwrap().0,
            true
        );
        assert_eq!(
            bridge_verified("{\"verified\":false}").unwrap().0,
            false
        );
        assert!(bridge_verified("{\"detail\":{\"verified\":true}}").is_err());
        assert!(bridge_verified("{\"verified\":\"true\"}").is_err());
        assert!(bridge_verified("{\"verified\":1}").is_err());
        assert!(bridge_verified("{\"detail\":\"\\\"verified\\\":true\"}").is_err());
        assert!(bridge_verified("not json").is_err());
        assert!(bridge_verified("[{\"verified\":true}]").is_err());
    }

    /// Corrective pass: a demand-provided local budget larger than
    /// the global remaining budget cannot buy extra operations.
    /// Global max_ops is 4 here (each demand also charges the
    /// terminal reserve in `finish`), the demand asks for 8 attempts
    /// with a local budget of 1000 — the loop must stall on the
    /// GLOBAL budget, and the receipt must say the cap was the min.
    #[test]
    fn local_budget_cannot_bypass_global() {
        let dir = std::env::temp_dir().join("ops_test_budget");
        let mut c = cfg(&dir);
        c.max_ops = 4;
        let text = "K-1 | signed_repair | graph=4;0,1,0;0,2,1;0,3,0;1,2,0;1,3,0;2,3,0 | protected=0,2,3 | attempts=8 | budget=1000\n";
        let receipts = run_demands(&c, text).expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Stalled);
        assert!(
            receipts[0].repair_or_lift.contains("cap = min(local 1000, global remaining"),
            "repair note must record the effective cap, got: {}",
            receipts[0].repair_or_lift
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass: persistence failures are surfaced, and a
    /// corrupt store aborts the run instead of being read as empty.
    #[test]
    fn persistence_failure_and_corrupt_store_are_surfaced() {
        // Append failure with a loadable store: the store dir exists
        // and holds no receipts.jsonl (load = empty store), but the
        // append temp path is a directory, so the temp write fails.
        let dir = std::env::temp_dir().join("ops_test_persist_fail");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("receipts.jsonl.tmp")).unwrap();
        let c = cfg(&dir);
        let receipts = run_demands(&c, "P-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n")
            .expect("run completes; persistence failure is per-receipt");
        assert!(
            receipts[0].persistence.starts_with("FAILED"),
            "persistence must be surfaced, got: {}",
            receipts[0].persistence
        );
        let _ = std::fs::remove_dir_all(&dir);

        // Corrupt store: a line whose digest does not verify.
        let dir = std::env::temp_dir().join("ops_test_corrupt");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("receipts.jsonl"),
            "{\"id\":\"X\",\"kind\":\"identity\",\"demand\":\"d\",\"demand_key\":\"k\",\"digest\":\"deadbeef\"}\n",
        )
        .unwrap();
        let c2 = cfg(&dir);
        let err = run_demands(&c2, "P-2 | identity | stmt=x == x\n")
            .expect_err("corrupt store must abort the run");
        assert!(err.contains("corrupt"), "error must name corruption: {err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass 2 (PR #2044 AMBER review): canonical v3 is a
    /// JCS object, so distinctions the v2 delimiter form forgot stay
    /// distinct: one array element containing the separator vs two
    /// elements, and a field-boundary shift across the pipe
    /// separator. Both pairs canonicalize IDENTICALLY under v2 —
    /// the test asserts the v3 digests differ (and, for the record,
    /// that the v2 forms really do collide).
    #[test]
    fn canonical_v3_preserves_boundaries_v2_forgot() {
        let base = StoredReceipt {
            id: "X".to_string(),
            kind: "identity".to_string(),
            demand: "d".to_string(),
            demand_key: "k".to_string(),
            retrieved: Vec::new(),
            candidates: Vec::new(),
            operads: Vec::new(),
            antibodies: Vec::new(),
            obstruction: String::new(),
            repair_or_lift: String::new(),
            verification: "v".to_string(),
            woland_admission: String::new(),
            woland_terminal: "Verified".to_string(),
            woland_reason: String::new(),
            can_continue: String::new(),
            certificate: String::new(),
            reuse_kind: String::new(),
            source_receipt: String::new(),
            disposition: "VERIFIED".to_string(),
            obligations: Vec::new(),
            llm_calls: 0,
            tokens: 0,
            cost_microusd: 0,
            digest: String::new(),
            canon: 3,
        };
        let mut a = base.clone();
        a.operads = vec!["OP-A;OP-B".to_string()];
        let mut b = base.clone();
        b.operads = vec!["OP-A".to_string(), "OP-B".to_string()];
        assert_ne!(stored_digest(&a), stored_digest(&b), "v3 must distinguish one element containing ';' from two elements");
        let mut a2 = a.clone();
        a2.canon = 2;
        let mut b2 = b.clone();
        b2.canon = 2;
        assert_eq!(stored_digest(&a2), stored_digest(&b2), "the v2 form really does collide on this pair (documented historical weakness)");

        let mut c = base.clone();
        c.obstruction = "x".to_string();
        c.repair_or_lift = "y|z".to_string();
        let mut d = base.clone();
        d.obstruction = "x|y".to_string();
        d.repair_or_lift = "z".to_string();
        assert_ne!(stored_digest(&c), stored_digest(&d), "v3 must distinguish a field-boundary shift across '|'");
        let mut c2 = c.clone();
        c2.canon = 2;
        let mut d2 = d.clone();
        d2.canon = 2;
        assert_eq!(stored_digest(&c2), stored_digest(&d2), "the v2 form collides on the pipe shift too");
    }

    /// Corrective pass 2: receipt validation is typed and strict.
    /// Duplicate keys, missing required fields, wrong field types,
    /// a non-null authority_effect, and malformed JSON are all
    /// refused — none of them verifies.
    #[test]
    fn receipt_validation_refuses_bad_lines() {
        let dir = std::env::temp_dir().join("ops_test_validate");
        let c = cfg(&dir);
        let receipts = run_demands(&c, "V-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("run");
        let line = receipts[0].to_json();
        assert!(verify_receipt_line(&line).is_some(), "the genuine v3 line verifies");
        // Duplicate key.
        let dup = line.replacen("\"canon\":\"v3\"", "\"canon\":\"v3\",\"canon\":\"v3\"", 1);
        assert!(parse_receipt_line(&dup).is_err(), "duplicate keys must be refused");
        assert!(verify_receipt_line(&dup).is_none());
        // Wrong field type.
        let mistyped = line.replace("\"llm_calls\":0", "\"llm_calls\":\"0\"");
        assert_ne!(mistyped, line);
        assert!(verify_receipt_line(&mistyped).is_none(), "a string llm_calls must not verify");
        // authority_effect is an immutable schema value.
        let authority = line.replace("\"authority_effect\":null", "\"authority_effect\":\"None\"");
        assert!(verify_receipt_line(&authority).is_none(), "non-null authority_effect must not verify");
        // Missing required field.
        assert!(parse_receipt_line("{\"id\":\"X\"}").is_err(), "missing fields must be refused");
        // Malformed JSON.
        assert!(verify_receipt_line("{not json").is_none());
        assert!(verify_receipt_line("").is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass 2: a historical v2 line still verifies under
    /// its own (weaker, documented) canonical form.
    #[test]
    fn historical_v2_line_still_verifies() {
        let mut sr = StoredReceipt {
            id: "H-1".to_string(),
            kind: "identity".to_string(),
            demand: "H-1 | identity | stmt=x == x".to_string(),
            demand_key: "abc".to_string(),
            retrieved: vec!["r".to_string()],
            candidates: Vec::new(),
            operads: vec!["op".to_string()],
            antibodies: Vec::new(),
            obstruction: String::new(),
            repair_or_lift: String::new(),
            verification: "Pass".to_string(),
            woland_admission: "ADMITTED".to_string(),
            woland_terminal: "Verified".to_string(),
            woland_reason: "host_pass".to_string(),
            can_continue: "not consulted".to_string(),
            certificate: String::new(),
            reuse_kind: String::new(),
            source_receipt: String::new(),
            disposition: "VERIFIED".to_string(),
            obligations: Vec::new(),
            llm_calls: 0,
            tokens: 0,
            cost_microusd: 0,
            digest: String::new(),
            canon: 2,
        };
        sr.digest = stored_digest(&sr);
        let line = format!(
            "{{\"id\":{},\"kind\":{},\"demand\":{},\"demand_key\":{},\"retrieved\":[\"r\"],\"candidates\":[],\"operads\":[\"op\"],\"antibodies\":[],\"obstruction\":\"\",\"repair_or_lift\":\"\",\"verification\":\"Pass\",\"woland_admission\":\"ADMITTED\",\"woland_terminal\":\"Verified\",\"woland_reason\":\"host_pass\",\"can_continue\":\"not consulted\",\"certificate\":\"\",\"llm_calls\":0,\"tokens\":0,\"cost_microusd\":0,\"elapsed_ms\":1,\"disposition\":\"VERIFIED\",\"obligations\":[],\"digest\":{},\"persistence\":\"persisted\",\"authority_effect\":null}}",
            json_escape(&sr.id),
            json_escape(&sr.kind),
            json_escape(&sr.demand),
            json_escape(&sr.demand_key),
            json_escape(&sr.digest),
        );
        assert_eq!(verify_receipt_line(&line).as_deref(), Some(sr.digest.as_str()));
    }

    /// Corrective pass 2: the global charge is reserved BEFORE
    /// execution on every branch. Zero budget refuses a demand
    /// outright; two demands competing for one unit see the second
    /// refused; a tamper check under an exhausted budget is refused
    /// by the same policy (it is an executable branch, not an
    /// exemption).
    #[test]
    fn budget_reserved_before_execution() {
        // Zero budget.
        let dir = std::env::temp_dir().join("ops_test_budget_zero");
        let _ = std::fs::remove_dir_all(&dir);
        let mut c = cfg(&dir);
        c.max_ops = 0;
        let receipts = run_demands(&c, "Z-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Stalled);
        assert!(receipts[0].operads.is_empty(), "nothing may execute under a refused reservation");
        assert!(receipts[0].woland_admission.contains("REFUSED [budget]"));
        let _ = std::fs::remove_dir_all(&dir);

        // Competition for the final unit.
        let dir = std::env::temp_dir().join("ops_test_budget_compete");
        let _ = std::fs::remove_dir_all(&dir);
        let mut c = cfg(&dir);
        c.max_ops = 1;
        let text = "C-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\nC-2 | identity | stmt=(x+1)**3 == x**3 + 3*x**2 + 3*x + 1\n";
        let receipts = run_demands(&c, text).expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Verified);
        assert_eq!(receipts[1].disposition, OpsDisposition::Stalled);
        assert!(receipts[1].operads.is_empty());
        let _ = std::fs::remove_dir_all(&dir);

        // Tamper check under an exhausted budget: refused, NOT
        // tamper-rejected — the check itself never ran.
        let dir = std::env::temp_dir().join("ops_test_budget_tamper");
        let _ = std::fs::remove_dir_all(&dir);
        let c = cfg(&dir);
        let _ = run_demands(&c, "T-0 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("seed run");
        let mut c0 = cfg(&dir);
        c0.max_ops = 0;
        let receipts = run_demands(&c0, "T-1 | tamper_check | receipt_id=T-0 | field=verification | value=forged\n").expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Stalled);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass 2: reuse eligibility is gated on the prior
    /// receipt's disposition. A receipt whose disposition is
    /// REJECTED — even with a valid digest and a certificate-shaped
    /// field — is never eligible reuse evidence.
    #[test]
    fn reuse_eligibility_requires_success_disposition() {
        let dir = std::env::temp_dir().join("ops_test_eligibility");
        let _ = std::fs::remove_dir_all(&dir);
        let c = cfg(&dir);
        let receipts = run_demands(&c, "E-1 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1\n").expect("run");
        let line = receipts[0].to_json();
        let key = receipts[0].demand_key.clone();
        let mut store = Store { lines: vec![line.clone()], by_key: BTreeMap::new() };
        store.by_key.insert(key.clone(), line.clone());
        let eligible = eligible_prior(&store, &key).expect("a verified receipt is eligible");
        assert_eq!(eligible.id, "E-1");
        // Re-seal the same receipt as REJECTED (digest recomputed, so
        // only the disposition gate can refuse it).
        let mut sr = parse_receipt_line(&line).unwrap();
        sr.disposition = "REJECTED".to_string();
        sr.digest = stored_digest(&sr);
        let rejected_line = tamper_line(&line, "disposition", "REJECTED");
        let rejected_line = tamper_line(&rejected_line, "digest", &sr.digest);
        assert_eq!(verify_receipt_line(&rejected_line).as_deref(), Some(sr.digest.as_str()), "the re-sealed line is digest-valid");
        let mut store2 = Store { lines: vec![rejected_line.clone()], by_key: BTreeMap::new() };
        store2.by_key.insert(key.clone(), rejected_line);
        assert!(eligible_prior(&store2, &key).is_none(), "a REJECTED receipt must not be reuse-eligible");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Corrective pass 2: AlephIR name resolution refuses ambiguity.
    #[test]
    fn pick_hit_refuses_ambiguous_suffix_matches() {
        let hit = |name: &str| DeclHit { name: name.to_string(), module: "M".to_string(), kind: "theorem".to_string() };
        match pick_hit(vec![hit("OpsCorpus.corpus_diff_cubes")], "corpus_diff_cubes") {
            HitPick::One(h) => assert_eq!(h.name, "OpsCorpus.corpus_diff_cubes"),
            _ => panic!("a single suffix match resolves"),
        }
        match pick_hit(vec![hit("A.cubes"), hit("B.cubes")], "cubes") {
            HitPick::Ambiguous(names) => assert_eq!(names.len(), 2),
            _ => panic!("two suffix matches must be ambiguous, never first-match"),
        }
        match pick_hit(vec![hit("A.cubes")], "other") {
            HitPick::None => {}
            _ => panic!("no match is None"),
        }
        match pick_hit(vec![hit("cubes"), hit("A.cubes")], "cubes") {
            HitPick::One(h) => assert_eq!(h.name, "cubes"),
            _ => panic!("an exact match wins over suffix matches"),
        }
        // The live corpus shape: bare-suffix collision on "_cubes".
        match pick_hit(
            vec![hit("OpsCorpus.corpus_diff_cubes"), hit("OpsCorpus.corpus_sum_cubes")],
            "cubes",
        ) {
            HitPick::Ambiguous(names) => assert_eq!(names.len(), 2),
            _ => panic!("the corpus _cubes collision must be ambiguous"),
        }
        match pick_hit(
            vec![hit("OpsCorpus.corpus_diff_cubes"), hit("OpsCorpus.corpus_sum_cubes")],
            "corpus_diff_cubes",
        ) {
            HitPick::One(h) => assert_eq!(h.name, "OpsCorpus.corpus_diff_cubes"),
            _ => panic!("a dotted-suffix unique match resolves"),
        }
    }

    /// Corrective pass 2: the Prime 002 payload never equates the
    /// loop's weaker observations with the contract predicates.
    #[test]
    fn prime002_payload_keeps_unwitnessed_predicates_false() {
        let payload = prime002_payload(true, true, true);
        for pred in ["next_carrier_declared", "adapter_sound", "detector_adequate", "minimal_lift", "skeleton_preserved"] {
            assert!(payload.contains(&format!("\"{pred}\":false")), "{pred} must be sent false: {payload}");
        }
        assert!(payload.contains("\"has_witness\":true"));
        assert!(payload.contains("\"budget_remains\":true"));
    }

    /// Corrective pass: Woland admission can refuse a demand BEFORE
    /// any mathematics executes (negative control), and the refusal
    /// is recorded distinctly from the terminal gate.
    #[test]
    fn admission_refuses_malformed_demand_before_execution() {
        let dir = std::env::temp_dir().join("ops_test_admission");
        let c = cfg(&dir);
        let receipts = run_demands(&c, "N-1 | identity | stmt=(x+1)**2\n").expect("run");
        assert_eq!(receipts[0].disposition, OpsDisposition::Residual);
        assert!(receipts[0].woland_admission.contains("REFUSED"));
        assert!(receipts[0]
            .verification
            .contains("admission refused"));
        assert!(receipts[0].operads.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
