//! Stage 9: ablation accounting for the engine itself.
//!
//! Stolen from `experiments/nvidia/omega_engine/ablation.py` and rebuilt
//! as typed `_v0` code in the nvidia salvage slice; the Python original
//! was retired with `experiments/nvidia/` in the same slice, so this
//! module is the single owner of the ablation discipline.
//!
//! AuthorityEffect: None. holds_on: the two arms are a declared pair —
//! monolithic vs split — over an identical seed set, identical model
//! set, identical crucible + version, identical checker identity +
//! version, identical budgets, and one execution origin. The problem,
//! initial state, checker config, and prompt are bound by caller-supplied
//! digests; digests are indexes over those payloads, not proof of their
//! content (the typed analogue of the Python manifest hashes — this
//! crate has no generic canonical-JSON layer to hash payloads with).
//!
//! Counting: a run counts toward its terminal only when the record is
//! bound to the declared arm + seed, carries a unique run id and a
//! receipt digest not seen before, and — for `Verified` and
//! `OpenObstruction` — sits at `ReplayLevel::CheckerReexecuted`.
//! Synthetic-checker runs are tallied separately and never folded into
//! verified counts; below-reexecution mathematical terminals are
//! reported as unverified, not counted. A claimed terminal that
//! disagrees with the replayed terminal is a typed refusal, as are
//! duplicate run ids and receipt reuse.
//!
//! Does not establish: immune-separation in general, or any epistemic
//! claim; counts hold only under the declared prompts / models /
//! budgets / seeds. Research status is never promoted by a tally.

use std::fmt;

use crate::domain::gate::Terminal;
use crate::domain::status::{ExecutionOrigin, ReplayLevel, ResearchStatus};

/// The fence carried by every ablation table.
pub const ABLATION_FENCE: &str = "Counts under these prompts/models/budget/seeds only; \
does not establish immune-separation in general.";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArmKind {
    Monolithic,
    Split,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArmConfig {
    pub name: String,
    pub kind: ArmKind,
    pub models: Vec<String>,
    pub crucible: String,
    pub crucible_version: String,
    pub checker_name: String,
    pub checker_version: String,
    pub seeds: Vec<i64>,
    pub budget_calls: u64,
    pub budget_cost_units: u64,
    pub budget_token_units: u64,
    pub execution_origin: ExecutionOrigin,
    /// Caller-supplied digest binding the declared problem payload.
    pub problem_digest: String,
    /// Caller-supplied digest binding the declared initial state.
    pub initial_state_digest: String,
    /// Caller-supplied digest binding the checker configuration.
    pub checker_config_digest: String,
    /// Caller-supplied digest binding the prompt / prompt template.
    pub prompt_digest: String,
}

fn field(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
    buf.extend_from_slice(bytes);
}

fn field_str(buf: &mut Vec<u8>, s: &str) {
    field(buf, s.as_bytes());
}

impl ArmConfig {
    /// Versioned digest of the declared arm configuration. Equality of
    /// digests is an index over the encoding, not identity of the
    /// underlying experiment.
    pub fn config_digest(&self) -> String {
        let mut buf = Vec::new();
        field_str(&mut buf, "ablation-arm-v1");
        field_str(&mut buf, &self.name);
        buf.push(match self.kind {
            ArmKind::Monolithic => 0,
            ArmKind::Split => 1,
        });
        buf.extend_from_slice(&(self.models.len() as u64).to_be_bytes());
        for m in &self.models {
            field_str(&mut buf, m);
        }
        field_str(&mut buf, &self.crucible);
        field_str(&mut buf, &self.crucible_version);
        field_str(&mut buf, &self.checker_name);
        field_str(&mut buf, &self.checker_version);
        buf.extend_from_slice(&(self.seeds.len() as u64).to_be_bytes());
        for s in &self.seeds {
            buf.extend_from_slice(&s.to_be_bytes());
        }
        buf.extend_from_slice(&self.budget_calls.to_be_bytes());
        buf.extend_from_slice(&self.budget_cost_units.to_be_bytes());
        buf.extend_from_slice(&self.budget_token_units.to_be_bytes());
        buf.push(match self.execution_origin {
            ExecutionOrigin::Synthetic => 0,
            ExecutionOrigin::Live => 1,
            ExecutionOrigin::Host => 2,
        });
        field_str(&mut buf, &self.problem_digest);
        field_str(&mut buf, &self.initial_state_digest);
        field_str(&mut buf, &self.checker_config_digest);
        field_str(&mut buf, &self.prompt_digest);
        crate::sha256_hex(&buf)
    }

    /// Digest binding one (arm, seed) run to the declared manifest:
    /// arm identity, seed, budgets, origin, and the payload digests.
    pub fn manifest_digest(&self, seed: i64) -> String {
        let mut buf = Vec::new();
        field_str(&mut buf, "ablation-manifest-v1");
        field_str(&mut buf, &self.config_digest());
        buf.extend_from_slice(&seed.to_be_bytes());
        field_str(&mut buf, &self.problem_digest);
        field_str(&mut buf, &self.initial_state_digest);
        field_str(&mut buf, &self.checker_config_digest);
        field_str(&mut buf, &self.prompt_digest);
        crate::sha256_hex(&buf)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AblationRefusal {
    EmptyArmName,
    EmptyCrucible,
    MissingBindingDigest(&'static str),
    TooFewSeeds(String),
    DuplicateSeeds(String),
    DuplicateArmName(String),
    KindMismatch,
    ProblemMismatch,
    InitialStateMismatch,
    CheckerConfigMismatch,
    OriginMismatch,
    SeedSetMismatch,
    ModelSetMismatch,
    CrucibleMismatch,
    CheckerMismatch,
    BudgetMismatch(&'static str),
    UnknownArm(String),
    UnknownSeed(String, i64),
    MissingRunId,
    DuplicateRunId(String),
    ReceiptReuse(String),
    TerminalMismatch {
        arm: String,
        seed: i64,
        claimed: Terminal,
        replayed: Terminal,
    },
}

impl fmt::Display for AblationRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AblationRefusal::EmptyArmName => write!(f, "ABLATION_ARM: arm name must be non-empty"),
            AblationRefusal::EmptyCrucible => {
                write!(f, "ABLATION_CRUCIBLE: crucible must be non-empty")
            }
            AblationRefusal::MissingBindingDigest(field) => {
                write!(f, "ABLATION_BINDING: {field} digest must be recorded")
            }
            AblationRefusal::TooFewSeeds(arm) => {
                write!(f, "ABLATION_SEEDS: {arm}: need >= 3 seeds")
            }
            AblationRefusal::DuplicateSeeds(arm) => {
                write!(f, "ABLATION_SEEDS: {arm}: duplicate seeds")
            }
            AblationRefusal::DuplicateArmName(name) => {
                write!(f, "ABLATION_ARMS: duplicate arm name {name:?} would overwrite results")
            }
            AblationRefusal::KindMismatch => {
                write!(f, "ABLATION_ARMS: arms must be monolithic vs split")
            }
            AblationRefusal::ProblemMismatch => {
                write!(f, "ABLATION_PROBLEM: arms must declare equivalent problems")
            }
            AblationRefusal::InitialStateMismatch => {
                write!(f, "ABLATION_PROBLEM: arms must share initial_state")
            }
            AblationRefusal::CheckerConfigMismatch => {
                write!(f, "ABLATION_CHECKER: arms must share checker_config")
            }
            AblationRefusal::OriginMismatch => {
                write!(f, "ABLATION_PROBLEM: arms must share execution_origin")
            }
            AblationRefusal::SeedSetMismatch => {
                write!(f, "ABLATION_SEEDS: paired ablation requires identical seed sets")
            }
            AblationRefusal::ModelSetMismatch => {
                write!(f, "ABLATION_MODELS: arms must name identical model set")
            }
            AblationRefusal::CrucibleMismatch => {
                write!(f, "ABLATION_CRUCIBLE: arms must share crucible+version")
            }
            AblationRefusal::CheckerMismatch => {
                write!(f, "ABLATION_CHECKER: arms must share checker identity/version")
            }
            AblationRefusal::BudgetMismatch(field) => {
                write!(f, "ABLATION_BUDGET: arms must have identical {field}")
            }
            AblationRefusal::UnknownArm(arm) => {
                write!(f, "ABLATION_BINDING_MISMATCH: record for unknown arm {arm:?}")
            }
            AblationRefusal::UnknownSeed(arm, seed) => {
                write!(f, "ABLATION_BINDING_MISMATCH: {arm} seed {seed} not in declared seeds")
            }
            AblationRefusal::MissingRunId => {
                write!(f, "ABLATION_BINDING_MISMATCH: receipt has no run_id")
            }
            AblationRefusal::DuplicateRunId(id) => {
                write!(f, "ABLATION_DUPLICATE_RUN_ID: {id}")
            }
            AblationRefusal::ReceiptReuse(arm) => {
                write!(f, "ABLATION_RECEIPT_REUSE: {arm}: receipt content reused across runs")
            }
            AblationRefusal::TerminalMismatch {
                arm,
                seed,
                claimed,
                replayed,
            } => write!(
                f,
                "ABLATION_TERMINAL_MISMATCH: {arm} seed {seed}: claimed {claimed:?}, replayed {replayed:?}"
            ),
        }
    }
}

fn validate_arm(arm: &ArmConfig) -> Result<(), AblationRefusal> {
    if arm.name.is_empty() {
        return Err(AblationRefusal::EmptyArmName);
    }
    if arm.crucible.is_empty() {
        return Err(AblationRefusal::EmptyCrucible);
    }
    if arm.problem_digest.is_empty() {
        return Err(AblationRefusal::MissingBindingDigest("problem"));
    }
    if arm.initial_state_digest.is_empty() {
        return Err(AblationRefusal::MissingBindingDigest("initial_state"));
    }
    if arm.checker_config_digest.is_empty() {
        return Err(AblationRefusal::MissingBindingDigest("checker_config"));
    }
    if arm.prompt_digest.is_empty() {
        return Err(AblationRefusal::MissingBindingDigest("prompt"));
    }
    if arm.seeds.len() < 3 {
        return Err(AblationRefusal::TooFewSeeds(arm.name.clone()));
    }
    let mut seeds = arm.seeds.clone();
    seeds.sort_unstable();
    if seeds.windows(2).any(|w| w[0] == w[1]) {
        return Err(AblationRefusal::DuplicateSeeds(arm.name.clone()));
    }
    Ok(())
}

/// Validate that two arms form a declared ablation pair. This is the
/// pairing half of the Python discipline; run binding and counting live
/// in [`tally_ablation`].
pub fn validate_arm_pair(monolithic: &ArmConfig, split: &ArmConfig) -> Result<(), AblationRefusal> {
    validate_arm(monolithic)?;
    validate_arm(split)?;
    if monolithic.name == split.name {
        return Err(AblationRefusal::DuplicateArmName(monolithic.name.clone()));
    }
    if monolithic.kind != ArmKind::Monolithic || split.kind != ArmKind::Split {
        return Err(AblationRefusal::KindMismatch);
    }
    if monolithic.problem_digest != split.problem_digest {
        return Err(AblationRefusal::ProblemMismatch);
    }
    if monolithic.initial_state_digest != split.initial_state_digest {
        return Err(AblationRefusal::InitialStateMismatch);
    }
    if monolithic.checker_config_digest != split.checker_config_digest {
        return Err(AblationRefusal::CheckerConfigMismatch);
    }
    if monolithic.execution_origin != split.execution_origin {
        return Err(AblationRefusal::OriginMismatch);
    }
    let mut a = monolithic.seeds.clone();
    let mut b = split.seeds.clone();
    a.sort_unstable();
    b.sort_unstable();
    if a != b {
        return Err(AblationRefusal::SeedSetMismatch);
    }
    let mut ma = monolithic.models.clone();
    let mut mb = split.models.clone();
    ma.sort();
    mb.sort();
    if ma != mb {
        return Err(AblationRefusal::ModelSetMismatch);
    }
    if monolithic.crucible != split.crucible
        || monolithic.crucible_version != split.crucible_version
    {
        return Err(AblationRefusal::CrucibleMismatch);
    }
    if (
        monolithic.checker_name.as_str(),
        monolithic.checker_version.as_str(),
    ) != (split.checker_name.as_str(), split.checker_version.as_str())
    {
        return Err(AblationRefusal::CheckerMismatch);
    }
    if monolithic.budget_calls != split.budget_calls {
        return Err(AblationRefusal::BudgetMismatch("budget_calls"));
    }
    if monolithic.budget_cost_units != split.budget_cost_units {
        return Err(AblationRefusal::BudgetMismatch("budget_cost_units"));
    }
    if monolithic.budget_token_units != split.budget_token_units {
        return Err(AblationRefusal::BudgetMismatch("budget_token_units"));
    }
    Ok(())
}

/// One replayed run record, as supplied by the caller's replay of the
/// controller receipts. This module counts records; it does not replay
/// receipts itself, and a record's `receipt_digest` is an index over the
/// receipt, not evidence a checker ran — the `replay_level` is the
/// caller's established level, taken as reported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunRecord {
    pub arm: String,
    pub seed: i64,
    pub run_id: String,
    pub receipt_digest: String,
    pub terminal: Terminal,
    pub replay_level: ReplayLevel,
    pub synthetic_checker: bool,
    pub claimed_terminal: Option<Terminal>,
}

const TERMINAL_ORDER: [Terminal; 5] = [
    Terminal::Verified,
    Terminal::OpenObstruction,
    Terminal::DiagnosticOnly,
    Terminal::Stalled,
    Terminal::ObligationOpen,
];

fn terminal_index(t: Terminal) -> usize {
    match t {
        Terminal::Verified => 0,
        Terminal::OpenObstruction => 1,
        Terminal::DiagnosticOnly => 2,
        Terminal::Stalled => 3,
        Terminal::ObligationOpen => 4,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArmTally {
    pub arm: String,
    pub kind: ArmKind,
    pub declared_seeds: usize,
    pub config_digest: String,
    /// Counted terminals, in `TERMINAL_ORDER`.
    pub counts: [u64; 5],
    /// Terminals reported but not counted (synthetic-checker runs, and
    /// mathematical terminals below CheckerReexecuted), in
    /// `TERMINAL_ORDER`.
    pub unverified_counts: [u64; 5],
    pub synthetic_runs: u64,
    /// Declared seeds with no record, plus below-reexecution notes, as
    /// (seed, reason) pairs.
    pub incomplete: Vec<(i64, String)>,
    pub counted_runs: u64,
}

impl ArmTally {
    pub fn count(&self, t: Terminal) -> u64 {
        self.counts[terminal_index(t)]
    }

    pub fn unverified_count(&self, t: Terminal) -> u64 {
        self.unverified_counts[terminal_index(t)]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AblationTable {
    pub arms: [ArmTally; 2],
    pub execution_origin: ExecutionOrigin,
    pub research_status: ResearchStatus,
    /// `Some(false)` for synthetic-origin ablations (no empirical claim
    /// is made); `None` otherwise, mirroring the Python table.
    pub empirical_claim: Option<bool>,
    pub authority_effect: Option<()>,
}

impl AblationTable {
    pub fn markdown(&self) -> String {
        let mut lines = vec![
            "| Arm | Kind | Seeds | Verified | OpenObstruction | DiagnosticOnly | Stalled | ObligationOpen | Unverified | Incomplete |".to_string(),
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|".to_string(),
        ];
        for arm in &self.arms {
            let kind = match arm.kind {
                ArmKind::Monolithic => "monolithic",
                ArmKind::Split => "split",
            };
            lines.push(format!(
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
                arm.arm,
                kind,
                arm.declared_seeds,
                arm.counts[0],
                arm.counts[1],
                arm.counts[2],
                arm.counts[3],
                arm.counts[4],
                arm.unverified_counts.iter().sum::<u64>(),
                arm.incomplete.len(),
            ));
        }
        lines.push(String::new());
        lines.push(ABLATION_FENCE.to_string());
        lines.push("AuthorityEffect: None.".to_string());
        lines.join("\n")
    }
}

/// Count replayed run records against a validated arm pair.
///
/// Refuses: unknown arm, undeclared seed, empty or duplicate run id,
/// receipt-digest reuse across any two runs, and a claimed terminal
/// that disagrees with the replayed terminal. Declared seeds with no
/// record are listed incomplete, never silently dropped.
pub fn tally_ablation(
    monolithic: &ArmConfig,
    split: &ArmConfig,
    records: &[RunRecord],
) -> Result<AblationTable, AblationRefusal> {
    validate_arm_pair(monolithic, split)?;
    let arms = [monolithic, split];
    let mut tallies: [ArmTally; 2] = [
        ArmTally {
            arm: monolithic.name.clone(),
            kind: monolithic.kind,
            declared_seeds: monolithic.seeds.len(),
            config_digest: monolithic.config_digest(),
            counts: [0; 5],
            unverified_counts: [0; 5],
            synthetic_runs: 0,
            incomplete: Vec::new(),
            counted_runs: 0,
        },
        ArmTally {
            arm: split.name.clone(),
            kind: split.kind,
            declared_seeds: split.seeds.len(),
            config_digest: split.config_digest(),
            counts: [0; 5],
            unverified_counts: [0; 5],
            synthetic_runs: 0,
            incomplete: Vec::new(),
            counted_runs: 0,
        },
    ];
    let mut seen_run_ids: Vec<&str> = Vec::new();
    let mut seen_receipts: Vec<&str> = Vec::new();
    let mut seen_seeds: [Vec<i64>; 2] = [Vec::new(), Vec::new()];
    for rec in records {
        let idx = if rec.arm == monolithic.name {
            0
        } else if rec.arm == split.name {
            1
        } else {
            return Err(AblationRefusal::UnknownArm(rec.arm.clone()));
        };
        if !arms[idx].seeds.contains(&rec.seed) {
            return Err(AblationRefusal::UnknownSeed(rec.arm.clone(), rec.seed));
        }
        if rec.run_id.is_empty() {
            return Err(AblationRefusal::MissingRunId);
        }
        if seen_run_ids.contains(&rec.run_id.as_str()) {
            return Err(AblationRefusal::DuplicateRunId(rec.run_id.clone()));
        }
        seen_run_ids.push(rec.run_id.as_str());
        if seen_receipts.contains(&rec.receipt_digest.as_str()) {
            return Err(AblationRefusal::ReceiptReuse(rec.arm.clone()));
        }
        seen_receipts.push(rec.receipt_digest.as_str());
        if let Some(claimed) = rec.claimed_terminal {
            if claimed != rec.terminal {
                return Err(AblationRefusal::TerminalMismatch {
                    arm: rec.arm.clone(),
                    seed: rec.seed,
                    claimed,
                    replayed: rec.terminal,
                });
            }
        }
        seen_seeds[idx].push(rec.seed);
        let tally = &mut tallies[idx];
        if rec.synthetic_checker {
            tally.synthetic_runs += 1;
            tally.unverified_counts[terminal_index(rec.terminal)] += 1;
        } else if matches!(rec.terminal, Terminal::Verified | Terminal::OpenObstruction)
            && rec.replay_level != ReplayLevel::CheckerReexecuted
        {
            tally.unverified_counts[terminal_index(rec.terminal)] += 1;
            tally.incomplete.push((
                rec.seed,
                format!(
                    "{:?} at {:?}, not CheckerReexecuted; not counted",
                    rec.terminal, rec.replay_level
                ),
            ));
        } else {
            tally.counts[terminal_index(rec.terminal)] += 1;
            tally.counted_runs += 1;
        }
    }
    for (idx, arm) in arms.iter().enumerate() {
        for seed in &arm.seeds {
            if !seen_seeds[idx].contains(seed) {
                tallies[idx]
                    .incomplete
                    .push((*seed, "no run record supplied".to_string()));
            }
        }
    }
    Ok(AblationTable {
        arms: tallies,
        execution_origin: monolithic.execution_origin,
        research_status: ResearchStatus::NotEstablished,
        empirical_claim: if monolithic.execution_origin == ExecutionOrigin::Synthetic {
            Some(false)
        } else {
            None
        },
        authority_effect: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arm(name: &str, kind: ArmKind) -> ArmConfig {
        ArmConfig {
            name: name.to_string(),
            kind,
            models: vec!["m1".to_string(), "m2".to_string()],
            crucible: "crucible_test".to_string(),
            crucible_version: "1".to_string(),
            checker_name: "rational".to_string(),
            checker_version: "1".to_string(),
            seeds: vec![1, 2, 3],
            budget_calls: 10,
            budget_cost_units: 0,
            budget_token_units: 0,
            execution_origin: ExecutionOrigin::Synthetic,
            problem_digest: "problem-digest".to_string(),
            initial_state_digest: "state-digest".to_string(),
            checker_config_digest: "checker-digest".to_string(),
            prompt_digest: "prompt-digest".to_string(),
        }
    }

    fn pair() -> (ArmConfig, ArmConfig) {
        (
            arm("mono", ArmKind::Monolithic),
            arm("split", ArmKind::Split),
        )
    }

    fn rec(arm: &str, seed: i64, terminal: Terminal, level: ReplayLevel) -> RunRecord {
        RunRecord {
            arm: arm.to_string(),
            seed,
            run_id: format!("{arm}-{seed}"),
            receipt_digest: format!("receipt-{arm}-{seed}"),
            terminal,
            replay_level: level,
            synthetic_checker: false,
            claimed_terminal: None,
        }
    }

    #[test]
    fn valid_pair_validates_and_digests_are_stable_and_sensitive() {
        let (m, s) = pair();
        validate_arm_pair(&m, &s).unwrap();
        assert_eq!(m.config_digest(), m.config_digest());
        assert_ne!(m.config_digest(), s.config_digest());
        assert_ne!(m.manifest_digest(1), m.manifest_digest(2));
        let mut changed = m.clone();
        changed.budget_calls += 1;
        assert_ne!(m.config_digest(), changed.config_digest());
    }

    #[test]
    fn pairing_refusals() {
        let (m, s) = pair();
        let mut bad = s.clone();
        bad.seeds = vec![1, 2, 4];
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::SeedSetMismatch)
        );
        let mut bad = s.clone();
        bad.problem_digest = "other".to_string();
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::ProblemMismatch)
        );
        let mut bad = s.clone();
        bad.kind = ArmKind::Monolithic;
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::KindMismatch)
        );
        let mut bad = s.clone();
        bad.name = "mono".to_string();
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::DuplicateArmName("mono".to_string()))
        );
        let mut bad = s.clone();
        bad.seeds = vec![1, 2];
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::TooFewSeeds("split".to_string()))
        );
        let mut bad = s.clone();
        bad.budget_token_units = 5;
        assert_eq!(
            validate_arm_pair(&m, &bad),
            Err(AblationRefusal::BudgetMismatch("budget_token_units"))
        );
    }

    #[test]
    fn counts_only_checker_reexecuted_mathematical_terminals() {
        let (m, s) = pair();
        let records = vec![
            rec(
                "mono",
                1,
                Terminal::Verified,
                ReplayLevel::CheckerReexecuted,
            ),
            rec(
                "mono",
                2,
                Terminal::Verified,
                ReplayLevel::TransitionReplayed,
            ),
            rec(
                "mono",
                3,
                Terminal::DiagnosticOnly,
                ReplayLevel::ReceiptConsistent,
            ),
            rec(
                "split",
                1,
                Terminal::OpenObstruction,
                ReplayLevel::CheckerReexecuted,
            ),
            rec("split", 2, Terminal::Stalled, ReplayLevel::NotReplayed),
            // split seed 3 missing -> incomplete
        ];
        let table = tally_ablation(&m, &s, &records).unwrap();
        let mono = &table.arms[0];
        assert_eq!(mono.count(Terminal::Verified), 1);
        assert_eq!(mono.unverified_count(Terminal::Verified), 1);
        assert_eq!(mono.count(Terminal::DiagnosticOnly), 1);
        assert_eq!(mono.incomplete.len(), 1); // seed 2 below-reexecution note
        let split = &table.arms[1];
        assert_eq!(split.count(Terminal::OpenObstruction), 1);
        assert_eq!(split.count(Terminal::Stalled), 1);
        assert_eq!(split.incomplete.len(), 1);
        assert_eq!(split.incomplete[0].0, 3);
        assert_eq!(table.research_status, ResearchStatus::NotEstablished);
        assert_eq!(table.empirical_claim, Some(false));
        assert_eq!(table.authority_effect, None);
        assert!(table.markdown().contains("AuthorityEffect: None."));
    }

    #[test]
    fn synthetic_checker_runs_never_count() {
        let (m, s) = pair();
        let mut r = rec(
            "mono",
            1,
            Terminal::Verified,
            ReplayLevel::CheckerReexecuted,
        );
        r.synthetic_checker = true;
        let table = tally_ablation(&m, &s, &[r]).unwrap();
        assert_eq!(table.arms[0].count(Terminal::Verified), 0);
        assert_eq!(table.arms[0].unverified_count(Terminal::Verified), 1);
        assert_eq!(table.arms[0].synthetic_runs, 1);
    }

    #[test]
    fn duplicate_run_id_and_receipt_reuse_refused() {
        let (m, s) = pair();
        let a = rec("mono", 1, Terminal::Stalled, ReplayLevel::NotReplayed);
        let mut b = rec("split", 1, Terminal::Stalled, ReplayLevel::NotReplayed);
        b.run_id = a.run_id.clone();
        assert!(matches!(
            tally_ablation(&m, &s, &[a.clone(), b]),
            Err(AblationRefusal::DuplicateRunId(_))
        ));
        let mut c = rec("split", 1, Terminal::Stalled, ReplayLevel::NotReplayed);
        c.receipt_digest = a.receipt_digest.clone();
        assert!(matches!(
            tally_ablation(&m, &s, &[a, c]),
            Err(AblationRefusal::ReceiptReuse(_))
        ));
    }

    #[test]
    fn claimed_terminal_mismatch_and_unknown_seed_refused() {
        let (m, s) = pair();
        let mut r = rec("mono", 1, Terminal::Stalled, ReplayLevel::NotReplayed);
        r.claimed_terminal = Some(Terminal::Verified);
        assert!(matches!(
            tally_ablation(&m, &s, &[r]),
            Err(AblationRefusal::TerminalMismatch { .. })
        ));
        let r = rec("mono", 9, Terminal::Stalled, ReplayLevel::NotReplayed);
        assert!(matches!(
            tally_ablation(&m, &s, &[r]),
            Err(AblationRefusal::UnknownSeed(_, 9))
        ));
    }
}
