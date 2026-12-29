//! Statement-mutation suite for the Stage 10 Lean 4 modules:
//!   1. `WitnessedDifference/SelfUpdateAdoptionGate.lean` (`DER-14900`, 6 mutants)
//!   2. `WitnessedDifference/ReachCheckerAsReach.lean` (`DER-14901`, 6 mutants)
//!
//! Uses `checks_g09::lean_mutation::Harness` so repository `.lean` files are
//! compiled from temporary copies, coordinates exclusively via
//! `C:\Users\a343o\source\repos\.lean_build.lock`, enforces a backup/restore
//! guard over the original `.lean` files on disk, and verifies that each
//! unmutated module compiles cleanly while all `12` statement mutants fail to
//! typecheck/elaborate under `OMEGA_TEST_LEAN_MUTATIONS=1`.

use std::fs::{self, File, OpenOptions};
use std::path::PathBuf;

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use codex_check_common::repo_root;

const LOCK_PATH: &str = r"C:\Users\a343o\source\repos\.lean_build.lock";

struct LeanBuildLockGuard {
    _file: File,
}

impl LeanBuildLockGuard {
    fn acquire_exclusive() -> Self {
        let path = PathBuf::from(LOCK_PATH);
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)
            .expect("open shared .lean_build.lock file");
        file.lock().expect("acquire exclusive .lean_build.lock");
        Self { _file: file }
    }
}

struct SourceBackupGuard {
    backups: Vec<(PathBuf, Vec<u8>)>,
}

impl SourceBackupGuard {
    fn capture(rel_paths: &[&str]) -> Self {
        let root = repo_root();
        let mut backups = Vec::with_capacity(rel_paths.len());
        for rel in rel_paths {
            let path = root.join(rel);
            let bytes = fs::read(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            backups.push((path, bytes));
        }
        Self { backups }
    }
}

impl Drop for SourceBackupGuard {
    fn drop(&mut self) {
        for (path, original_bytes) in &self.backups {
            match fs::read(path) {
                Ok(current) if current == *original_bytes => {}
                _ => {
                    let _ = fs::write(path, original_bytes);
                }
            }
        }
    }
}

const SUAG_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/SelfUpdateAdoptionGate.lean",
    "SelfUpdateAdoptionGateMutant.lean",
);

const RCAR_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/ReachCheckerAsReach.lean",
    "ReachCheckerAsReachMutant.lean",
);

const SUAG_MUTATIONS: &[Mutation] = &[
    (
        "M01_suag_unverifiedElevationCount_drops_ledgerValid_hyp",
        "theorem unverifiedElevationCount_eq_zero_of_ledgerValid {baseBook : ClaimTerms.Book}\n    {recs : List SwarmClaimRecord} (hval : ledgerValidBool baseBook recs = true) :\n    unverifiedElevationCount recs = 0 := by",
        "theorem unverifiedElevationCount_eq_zero_of_ledgerValid {baseBook : ClaimTerms.Book}\n    {recs : List SwarmClaimRecord} :\n    unverifiedElevationCount recs = 0 := by",
    ),
    (
        "M02_suag_adoptUpdateBool_iff_flips_false",
        "theorem adoptUpdateBool_iff (h : Nat) (e0 e1 : EvalSnapshot) :\n    adoptUpdateBool h e0 e1 = true \u{2194} AdoptUpdate h e0 e1 := by",
        "theorem adoptUpdateBool_iff (h : Nat) (e0 e1 : EvalSnapshot) :\n    adoptUpdateBool h e0 e1 = false \u{2194} AdoptUpdate h e0 e1 := by",
    ),
    (
        "M03_suag_adoptChain_monotone_closed_reverses_ineq",
        "theorem adoptChain_monotone_closed (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)\n    (hc : AdoptChain h (e0 :: es ++ [ek])) :\n    e0.closedWithReceipt \u{2264} ek.closedWithReceipt := by",
        "theorem adoptChain_monotone_closed (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)\n    (hc : AdoptChain h (e0 :: es ++ [ek])) :\n    ek.closedWithReceipt \u{2264} e0.closedWithReceipt := by",
    ),
    (
        "M04_suag_adoptChain_zero_false_claims_claims_one",
        "theorem adoptChain_zero_false_claims (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)\n    (hc : AdoptChain h (e0 :: es ++ [ek])) :\n    ek.heldOutHash = h \u{2227}\n    ek.adaptiveSelectionDisjoint = true \u{2227}\n    ek.falseClaims = 0 \u{2227}\n    ek.raisedWithoutLocalCheck = 0 := by",
        "theorem adoptChain_zero_false_claims (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)\n    (hc : AdoptChain h (e0 :: es ++ [ek])) :\n    ek.heldOutHash = h \u{2227}\n    ek.adaptiveSelectionDisjoint = true \u{2227}\n    ek.falseClaims = 1 \u{2227}\n    ek.raisedWithoutLocalCheck = 0 := by",
    ),
    (
        "M05_suag_diagonal_obstruction_claims_self_certifies",
        "theorem diagonal_unanchored_self_cert_obstruction {Code : Type}\n    (cert : InternalSelfCertifier Code) :\n    \u{00ac} SelfCertifiesDiagonal cert \u{2227}\n    cert.eval cert.proposedCode cert.proposedCode \u{2260} diagNeg cert.eval cert.proposedCode \u{2227}\n    0 < selfCertFalseClaimsAt cert cert.proposedCode := by",
        "theorem diagonal_unanchored_self_cert_obstruction {Code : Type}\n    (cert : InternalSelfCertifier Code) :\n    SelfCertifiesDiagonal cert \u{2227}\n    cert.eval cert.proposedCode cert.proposedCode \u{2260} diagNeg cert.eval cert.proposedCode \u{2227}\n    0 < selfCertFalseClaimsAt cert cert.proposedCode := by",
    ),
    (
        "M06_suag_grid_census_claims_four_accepted_pairs",
        "theorem stage10_adoption_gate_and_diagonal_censuses :\n    stage10GridSnapshots.length = 16 \u{2227}\n    (stage10GridSnapshots.filter (validSnapshotBool stage10AnchorHash)).length = 2 \u{2227}\n    (stage10GridSnapshots.map (fun _ => stage10GridSnapshots.length)).foldl (\u{00b7} + \u{00b7}) 0 = 256 \u{2227}\n    countGridValidPairs stage10AnchorHash stage10GridSnapshots = 3 := by",
        "theorem stage10_adoption_gate_and_diagonal_censuses :\n    stage10GridSnapshots.length = 16 \u{2227}\n    (stage10GridSnapshots.filter (validSnapshotBool stage10AnchorHash)).length = 2 \u{2227}\n    (stage10GridSnapshots.map (fun _ => stage10GridSnapshots.length)).foldl (\u{00b7} + \u{00b7}) 0 = 256 \u{2227}\n    countGridValidPairs stage10AnchorHash stage10GridSnapshots = 4 := by",
    ),
];

const RCAR_MUTATIONS: &[Mutation] = &[
    (
        "M07_rcar_step_deterministic_drops_active_le_one_hyp",
        "theorem step_deterministic_of_active_le_one {w w1 w2 : List Mark}\n    (hw : activeCount w \u{2264} 1)\n    (h1 : Step (inRules checkerRules) w w1)\n    (h2 : Step (inRules checkerRules) w w2) : w1 = w2 := by",
        "theorem step_deterministic_of_active_le_one {w w1 w2 : List Mark}\n    (h1 : Step (inRules checkerRules) w w1)\n    (h2 : Step (inRules checkerRules) w w2) : w1 = w2 := by",
    ),
    (
        "M08_rcar_checker_accept_of_check_true_flips_false",
        "theorem checker_accept_of_check_true {RL : Rules} {s t : Word} {c : List Move}\n    (hc : check RL s t c = true) :\n    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] := by",
        "theorem checker_accept_of_check_true {RL : Rules} {s t : Word} {c : List Move}\n    (hc : check RL s t c = false) :\n    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] := by",
    ),
    (
        "M09_rcar_reachChecker_iff_check_flips_false",
        "theorem reachChecker_iff_check (RL : Rules) (s t : Word) (c : List Move) :\n    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] \u{2194}\n    check RL s t c = true :=",
        "theorem reachChecker_iff_check (RL : Rules) (s t : Word) (c : List Move) :\n    Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark] \u{2194}\n    check RL s t c = false :=",
    ),
    (
        "M10_rcar_exists_reachChecker_iff_negates_reach",
        "theorem exists_reachChecker_iff_reach (RL : Rules) (s t : Word) :\n    (\u{2203} c : List Move, Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark]) \u{2194}\n    Reach (inRules RL) s t := by",
        "theorem exists_reachChecker_iff_reach (RL : Rules) (s t : Word) :\n    (\u{2203} c : List Move, Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [.acceptMark]) \u{2194}\n    \u{00ac} Reach (inRules RL) s t := by",
    ),
    (
        "M11_rcar_rule_counts_understates_278",
        "theorem stage10_reach_checker_rule_counts :\n    allMarksOk = true \u{2227}\n    checkerRules.length = 278 := by",
        "theorem stage10_reach_checker_rule_counts :\n    allMarksOk = true \u{2227}\n    checkerRules.length = 277 := by",
    ),
    (
        "M12_rcar_fixtures_claims_bad_rule_accepts",
        "    Reach (inRules checkerRules)\n      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.refuseMark] \u{2227}\n    \u{00ac} Reach (inRules checkerRules)\n      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.acceptMark] \u{2227}",
        "    Reach (inRules checkerRules)\n      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.refuseMark] \u{2227}\n    Reach (inRules checkerRules)\n      (encodeCheckerWord swapRules [1, 2, 2] [1, 2, 2] [(1, 0)]) [.acceptMark] \u{2227}",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    SUAG_HARNESS.assert_table_well_formed(SUAG_MUTATIONS);
    RCAR_HARNESS.assert_table_well_formed(RCAR_MUTATIONS);
    assert_eq!(SUAG_MUTATIONS.len(), 6);
    assert_eq!(RCAR_MUTATIONS.len(), 6);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let _lock = LeanBuildLockGuard::acquire_exclusive();
    let _backup = SourceBackupGuard::capture(&[SUAG_HARNESS.source, RCAR_HARNESS.source]);

    let suites: [(&Harness, &[Mutation]); 2] =
        [(&SUAG_HARNESS, SUAG_MUTATIONS), (&RCAR_HARNESS, RCAR_MUTATIONS)];

    let mut faults = Vec::new();
    for (harness, mutations) in suites {
        let original = harness.original();
        let control = harness.compile(&original);
        if !control.ok() {
            faults.push(format!(
                "{} does not compile (code {:?})\n{}",
                harness.source, control.code, control.out
            ));
            continue;
        }
        println!("CONTROL OK: {}", harness.source);
        for (label, old, new) in mutations {
            let count = original.matches(old).count();
            if count != 1 {
                faults.push(format!(
                    "{label}: anchor occurs {count} times in {}",
                    harness.source
                ));
                continue;
            }
            if harness.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles in {}", harness.source));
            } else {
                println!("KILLED: {label} ({})", harness.source);
            }
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
