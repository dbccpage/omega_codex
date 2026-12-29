//! Statement-mutation suite for the Stage 9 Lean 4 modules:
//!   1. `WitnessedDifference/AtMostNProbeCount.lean` (`DER-14850`, 4 mutants)
//!   2. `WitnessedDifference/RungDemandAndClassCount.lean` (`DER-14851`, 4 mutants)
//!   3. `WitnessedDifference/SwarmClaimLedgerContract.lean` (`DER-14852`, 4 mutants)
//!
//! Uses `checks_g09::lean_mutation::Harness` so repository `.lean` files are never
//! modified on disk, coordinates with `C:\Users\a343o\source\repos\.lean_build.lock`,
//! and verifies that each unmutated module compiles cleanly while every mutant
//! statement fails to typecheck/elaborate under `OMEGA_TEST_LEAN_MUTATIONS=1`.

use std::fs::{File, OpenOptions};
use std::path::PathBuf;

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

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

const AMNP_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/AtMostNProbeCount.lean",
    "AtMostNProbeCountMutant.lean",
);

const RDCC_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/RungDemandAndClassCount.lean",
    "RungDemandAndClassCountMutant.lean",
);

const SCLC_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/SwarmClaimLedgerContract.lean",
    "SwarmClaimLedgerContractMutant.lean",
);

const AMNP_MUTATIONS: &[Mutation] = &[
    (
        "M01_amnp_at_most_n_upper_bound_drops_atMostClasses_hyp",
        "theorem at_most_n_upper_bound (N n : Nat) (hN : 1 \u{2264} N) (hNn : N \u{2264} n) (p : Nat \u{2192} Nat)\n    (hp : AtMostClasses N n p) :\n    (runP (cappedProbeProto N n) p (atMostNBound N n)).length \u{2264} atMostNBound N n \u{2227}\n    Sharp n (cappedEval N n (runP (cappedProbeProto N n) p (atMostNBound N n))) p := by",
        "theorem at_most_n_upper_bound (N n : Nat) (hN : 1 \u{2264} N) (hNn : N \u{2264} n) (p : Nat \u{2192} Nat) :\n    (runP (cappedProbeProto N n) p (atMostNBound N n)).length \u{2264} atMostNBound N n \u{2227}\n    Sharp n (cappedEval N n (runP (cappedProbeProto N n) p (atMostNBound N n))) p := by",
    ),
    (
        "M02_amnp_at_most_n_lower_bound_relaxes_lt_to_le",
        "theorem at_most_n_lower_bound (N n : Nat) (hN : 1 \u{2264} N) (hNn : N \u{2264} n)\n    (pol : Proto) (rl : Tr \u{2192} Eval) (k : Nat) (hk : k < atMostNBound N n) :\n    \u{2203} p : Nat \u{2192} Nat, AtMostClasses N n p \u{2227} \u{00ac} Sharp n (rl (runP pol p k)) p := by",
        "theorem at_most_n_lower_bound (N n : Nat) (hN : 1 \u{2264} N) (hNn : N \u{2264} n)\n    (pol : Proto) (rl : Tr \u{2192} Eval) (k : Nat) (hk : k \u{2264} atMostNBound N n) :\n    \u{2203} p : Nat \u{2192} Nat, AtMostClasses N n p \u{2227} \u{00ac} Sharp n (rl (runP pol p k)) p := by",
    ),
    (
        "M03_amnp_exactly_n_lower_bound_relaxes_strict_diagonal",
        "theorem exactly_n_lower_bound_lt (N n : Nat) (hN : 1 \u{2264} N) (hNn : N < n)\n    (pol : Proto) (rl : Tr \u{2192} Eval) (k : Nat) (hk : k < atMostNBound N n) :\n    \u{2203} p : Nat \u{2192} Nat, ExactlyClasses N n p \u{2227} \u{00ac} Sharp n (rl (runP pol p k)) p := by",
        "theorem exactly_n_lower_bound_lt (N n : Nat) (hN : 1 \u{2264} N) (hNn : N \u{2264} n)\n    (pol : Proto) (rl : Tr \u{2192} Eval) (k : Nat) (hk : k < atMostNBound N n) :\n    \u{2203} p : Nat \u{2192} Nat, ExactlyClasses N n p \u{2227} \u{00ac} Sharp n (rl (runP pol p k)) p := by",
    ),
    (
        "M04_amnp_18_cell_census_understates_n4_n6_probes",
        "      , (4, 5, 51, 9, 9, true)\n      , (4, 6, 187, 12, 12, true) ] := by",
        "      , (4, 5, 51, 9, 9, true)\n      , (4, 6, 187, 11, 12, true) ] := by",
    ),
];

const RDCC_MUTATIONS: &[Mutation] = &[
    (
        "M05_rdcc_hasDemandGeneralBool_iff_flips_polarity",
        "theorem hasDemandGeneralBool_iff_hasDemand (S : Stake) (r : RungRegime) :\n    hasDemandGeneralBool S r = true \u{2194} HasDemand S r := by",
        "theorem hasDemandGeneralBool_iff_hasDemand (S : Stake) (r : RungRegime) :\n    hasDemandGeneralBool S r = false \u{2194} HasDemand S r := by",
    ),
    (
        "M06_rdcc_class_rep_list_length_eq_drops_hy_hyp",
        "theorem class_rep_list_length_eq {r : RungRegime} {xs ys : List Nat}\n    (hx : Reps r xs) (hy : Reps r ys) :\n    xs.length = ys.length :=",
        "theorem class_rep_list_length_eq {r : RungRegime} {xs ys : List Nat}\n    (hx : Reps r xs) :\n    xs.length = ys.length :=",
    ),
    (
        "M07_rdcc_holdsTwo_iff_two_le_classCount_weakens_threshold",
        "theorem holdsTwo_iff_two_le_classCount (r : RungRegime) :\n    HoldsTwo r \u{2194} 2 \u{2264} classCount r := by",
        "theorem holdsTwo_iff_two_le_classCount (r : RungRegime) :\n    HoldsTwo r \u{2194} 1 \u{2264} classCount r := by",
    ),
    (
        "M08_rdcc_binary_form_separates_flips_allApart_demand",
        "    hasDemandGeneralBool allApartStake binaryForm = false \u{2227}\n    \u{00ac} HasDemand allApartStake binaryForm \u{2227}\n    orderedHasDemandBool allApartStake binaryForm = true \u{2227}\n    hasDemandGeneralBool allSameStake binaryForm = true \u{2227}\n    HasDemand allSameStake binaryForm \u{2227}\n    orderedHasDemandBool allSameStake binaryForm = false := by",
        "    hasDemandGeneralBool allApartStake binaryForm = true \u{2227}\n    \u{00ac} HasDemand allApartStake binaryForm \u{2227}\n    orderedHasDemandBool allApartStake binaryForm = true \u{2227}\n    hasDemandGeneralBool allSameStake binaryForm = true \u{2227}\n    HasDemand allSameStake binaryForm \u{2227}\n    orderedHasDemandBool allSameStake binaryForm = false := by",
    ),
];

const SCLC_MUTATIONS: &[Mutation] = &[
    (
        "M09_sclc_claims_raised_without_local_check_zero_drops_hval",
        "theorem claims_raised_without_local_check_zero {baseBook : ClaimTerms.Book}\n    {recs : List SwarmClaimRecord} (hval : ledgerValidBool baseBook recs = true) :\n    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && !rec.localCheckPassed)).length = 0 \u{2227}\n    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && rec.receiptOpt.isNone)).length = 0 := by",
        "theorem claims_raised_without_local_check_zero\n    {recs : List SwarmClaimRecord} :\n    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && !rec.localCheckPassed)).length = 0 \u{2227}\n    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && rec.receiptOpt.isNone)).length = 0 := by",
    ),
    (
        "M10_sclc_total_accounting_drops_batchAccounted_hyp",
        "theorem total_accounting_closed_plus_abstained_eq_total {rows : List BatchOutcome}\n    (hacc : batchAccountedBool rows = true) :\n    closedCount rows + abstainedCount rows = rows.length := by",
        "theorem total_accounting_closed_plus_abstained_eq_total {rows : List BatchOutcome} :\n    closedCount rows + abstainedCount rows = rows.length := by",
    ),
    (
        "M11_sclc_heldOut_non_leakage_drops_disjoint_hyp",
        "theorem heldOut_non_leakage_of_disjoint {p : HeldOutPartition}\n    (hdisj : heldOutDisjointBool p = true) :\n    (p.heldOutIds.filter (fun x => p.adaptivePoolIds.contains x || p.adaptiveTouchedIds.contains x)).length = 0 := by",
        "theorem heldOut_non_leakage_of_disjoint {p : HeldOutPartition} :\n    (p.heldOutIds.filter (fun x => p.adaptivePoolIds.contains x || p.adaptiveTouchedIds.contains x)).length = 0 := by",
    ),
    (
        "M12_sclc_woland_separation_drops_accepted_hyp",
        "theorem woland_separation_of_accepted {rep : WolandAuditReport}\n    (hacc : (evalWolandAudit rep).isAccepted = true) :\n    rep.omegaCheckerId \u{2260} rep.wolandCheckerId \u{2227}\n    rep.proposalsFaithful + rep.proposalsRefuted = rep.proposalsChecked := by",
        "theorem woland_separation_of_accepted {rep : WolandAuditReport} :\n    rep.omegaCheckerId \u{2260} rep.wolandCheckerId \u{2227}\n    rep.proposalsFaithful + rep.proposalsRefuted = rep.proposalsChecked := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    AMNP_HARNESS.assert_table_well_formed(AMNP_MUTATIONS);
    RDCC_HARNESS.assert_table_well_formed(RDCC_MUTATIONS);
    SCLC_HARNESS.assert_table_well_formed(SCLC_MUTATIONS);
    assert_eq!(AMNP_MUTATIONS.len(), 4);
    assert_eq!(RDCC_MUTATIONS.len(), 4);
    assert_eq!(SCLC_MUTATIONS.len(), 4);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let _lock = LeanBuildLockGuard::acquire_exclusive();
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&AMNP_HARNESS, AMNP_MUTATIONS),
        (&RDCC_HARNESS, RDCC_MUTATIONS),
        (&SCLC_HARNESS, SCLC_MUTATIONS),
    ];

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
