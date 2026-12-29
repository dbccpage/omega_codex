//! Run with `cargo run -p engine_wdp --example finite_derivations`.
//! Declared finite mathematics only; each replay checks the actual problem.


use engine_wdp::types::CheckedInvariantExt;
use std::collections::BTreeSet;

use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::semiring_lumpability::lumpable_quotient;
use engine_finite_probability::finite_valuation::BooleanValuation;
use engine_measurement::affine_calibration::{AffineCalibration, BoundedReading};
use engine_measurement::finite_chain_clock::ChainClock;
use engine_number_theory::cyclotomic::GaussianRat;
use engine_number_theory::rational::{ri, rq};
use engine_functional::operator_theory::exact_hermitian::outer;
use engine_quantum_physics::exact_instrument::ExactDensityState;
use engine_quantum_physics::instrument_repeatability::analyze_repeatability;
use engine_wdp::calibration_adapter::{
    evaluate_calibration_packet, verify_calibration_receipt, CalibrationPacket,
    NamedCalibrationStage,
};
use engine_wdp::clock_adequacy_adapter::{
    evaluate_clock_adequacy, evaluate_clock_coarsening, verify_clock_adequacy,
    verify_clock_coarsening, NamedChainClockPacket,
};
use engine_wdp::empirical_adapter::{MeasurementCover, RunTable};
use engine_wdp::empirical_repair::{repair, sampling_tolerance, verify_repair};
use engine_wdp::instrument_adapter::FiniteQuantumInstrument;
use engine_wdp::profile_evaluator::{FiniteProfile, ProfileStatus, TableEvidence};
use engine_wdp::retention::{compute_behavioral_quotient, make_cm1_static_carrier};

fn sum_block_entries(
    matrix: &[[i64; 3]; 3],
    rows: &[usize],
    cols: &[usize],
) -> Result<i64, &'static str> {
    let mut sum = 0i64;
    for &row in rows {
        for &col in cols {
            let entry = matrix
                .get(row)
                .and_then(|line| line.get(col))
                .ok_or("matrix index")?;
            sum = sum.checked_add(*entry).ok_or("block sum overflow")?;
        }
    }
    Ok(sum)
}

fn sum_fine_rows(matrix: &[[i64; 3]; 3], rows: &[usize]) -> Result<i64, &'static str> {
    let mut fine = 0i64;
    for &row in rows {
        for entry in matrix.get(row).ok_or("matrix index")? {
            fine = fine.checked_add(*entry).ok_or("row sum overflow")?;
        }
    }
    Ok(fine)
}

fn lumpable_block_identity() -> Result<[[i64; 2]; 2], &'static str> {
    let matrix = [[2i64, -1, 3], [0, 1, 3], [4, -2, 1]];
    let blocks: [&[usize]; 2] = [&[0, 1], &[2]];
    let mut quotient = [[0i64; 2]; 2];
    for (row_index, rows) in blocks.iter().enumerate() {
        for (col_index, cols) in blocks.iter().enumerate() {
            quotient[row_index][col_index] = sum_block_entries(&matrix, rows, cols)?;
        }
        let fine = sum_fine_rows(&matrix, rows)?;
        let coarse = quotient[row_index][0]
            .checked_add(quotient[row_index][1])
            .ok_or("quotient row overflow")?;
        if fine != coarse {
            return Err("block row sum disagrees with the quotient row");
        }
    }
    Ok(quotient)
}

fn main() {
    match lumpable_block_identity() {
        Ok(quotient) if quotient == [[2, 6], [2, 1]] => {}
        Ok(_) | Err(_) => {
            eprintln!("finite_derivations: lumpable block identity refused");
            std::process::exit(2);
        }
    }
    let (classes, _) = compute_behavioral_quotient(&make_cm1_static_carrier()).checked_invariant("checked invariant");
    println!("Retention: {classes} behavioral classes");

    let clock = ChainClock::new(
        [1, 2, 3, 4].into_iter().map(ri).collect(),
        [0, 2, 5, 7, 12].into_iter().map(ri).collect(),
        ri(1),
        vec![ri(1); 4],
    )
    .checked_invariant("checked invariant");
    let full_interval = clock.interval_bound(0, 4).checked_invariant("checked invariant");
    assert_eq!(full_interval.discrepancy, ri(2));
    assert_eq!(full_interval.error_budget, ri(4));
    let clock_packet = NamedChainClockPacket::new(
        "finite-clock".into(),
        (0..=4).map(|index| format!("occurrence-{index}")).collect(),
        clock,
    )
    .checked_invariant("checked invariant");
    let clock_receipt = evaluate_clock_adequacy(&clock_packet).checked_invariant("checked invariant");
    assert!(verify_clock_adequacy(&clock_packet, &clock_receipt).checked_invariant("checked invariant"));
    let coarsening = evaluate_clock_coarsening(&clock_packet, &[0, 2, 4]).checked_invariant("checked invariant");
    assert!(verify_clock_coarsening(&clock_packet, &[0, 2, 4], &coarsening).checked_invariant("checked invariant"));
    println!("Clock: interval discrepancy 2 <= budget 4; adequacy and block coarsening verified");

    let valuation = BooleanValuation::try_new(
        2,
        vec![(BTreeSet::new(), ri(0)), (BTreeSet::from([0, 1]), ri(9))],
    )
    .checked_invariant("checked invariant");
    assert!(!valuation.singleton_extension_is_unique());
    println!(
        "Valuation: atom mass {}; individual witness masses are ambiguous",
        valuation.atom_masses()[0]
    );

    let transition = BasicMatrix::from_row_major(
        3,
        3,
        [2, -1, 3, 0, 1, 3, 4, -2, 1].into_iter().map(ri).collect(),
    )
    .checked_invariant("checked invariant");
    let quotient = lumpable_quotient(&transition, &[vec![0, 1], vec![2]])
        .checked_invariant("checked invariant")
        .checked_invariant("declared partition satisfies outgoing block sums");
    println!(
        "Coarse-graining: quotient [[{}, {}], [{}, {}]] preserves endpoint-block sums",
        quotient.get_ref(0, 0).checked_invariant("checked invariant"),
        quotient.get_ref(0, 1).checked_invariant("checked invariant"),
        quotient.get_ref(1, 0).checked_invariant("checked invariant"),
        quotient.get_ref(1, 1).checked_invariant("checked invariant")
    );

    let packet = CalibrationPacket::new(
        "finite-measurement".into(),
        BoundedReading::new(ri(2), rq(1, 10)).checked_invariant("checked invariant"),
        vec![
            NamedCalibrationStage::new(
                "first".into(),
                AffineCalibration::new(ri(2), ri(1), rq(1, 10), rq(1, 20), ri(0)).checked_invariant("checked invariant"),
            )
            .checked_invariant("checked invariant"),
            NamedCalibrationStage::new(
                "second".into(),
                AffineCalibration::new(ri(-3), ri(2), ri(0), ri(0), rq(1, 50)).checked_invariant("checked invariant"),
            )
            .checked_invariant("checked invariant"),
        ],
    )
    .checked_invariant("checked invariant");
    let receipt = evaluate_calibration_packet(&packet).checked_invariant("checked invariant");
    assert!(verify_calibration_receipt(&packet, &receipt).checked_invariant("checked invariant"));
    let output = receipt.readings.last().checked_invariant("checked invariant");
    assert_eq!(output.center(), &ri(-13));
    assert_eq!(output.radius(), &rq(7, 5));
    println!(
        "Calibration: {} +/- {}; actual packet replay verified",
        output.center(),
        output.radius()
    );

    let amplitude = vec![
        GaussianRat::from_rational(rq(3, 5)),
        GaussianRat::from_rational(rq(4, 5)),
        GaussianRat::zero(),
    ];
    let state = ExactDensityState::try_new(outer(&amplitude, &amplitude).checked_invariant("checked invariant")).checked_invariant("checked invariant");
    let projectors = (0..3)
        .map(|index| {
            let mut basis = vec![GaussianRat::zero(); 3];
            basis[index] = GaussianRat::from_ints(1, 0);
            vec![outer(&basis, &basis).checked_invariant("checked invariant")]
        })
        .collect();
    let instrument = FiniteQuantumInstrument::new(3, 3, projectors, "three-outcome").checked_invariant("checked invariant");
    let mut probabilities = Vec::new();
    for outcome in 0..3 {
        let receipt = instrument.receipt(outcome, &state).checked_invariant("checked invariant");
        assert!(instrument.verify_receipt(&state, &receipt).checked_invariant("checked invariant"));
        probabilities.push(receipt.probability);
    }
    assert_eq!(probabilities, vec![rq(9, 25), rq(16, 25), ri(0)]);
    println!("Quantum instrument: probabilities 9/25, 16/25, 0; all receipts verified");
    assert!(analyze_repeatability(instrument.instrument())
        .checked_invariant("checked invariant")
        .is_repeatable());
    println!("Repeatability: every cross-outcome Kraus product vanishes");

    let cover = MeasurementCover::new(1, 3, vec![vec![0]; 3]).checked_invariant("checked invariant");
    let runs = RunTable::new(&cover, vec![vec![vec![0]], vec![vec![1]], vec![vec![2]]]).checked_invariant("checked invariant");
    let repair_receipt = repair(&cover, &runs, 20, 2000).checked_invariant("checked invariant");
    verify_repair(&cover, &runs, &repair_receipt, 20).checked_invariant("checked invariant");
    assert_eq!(repair_receipt.radius, rq(4, 3));
    println!("Empirical repair: three-context radius 4/3; exact primal/dual replay verified");

    let sample_cover = MeasurementCover::new(1, 2, vec![vec![0]; 2]).checked_invariant("checked invariant");
    let sample_runs = RunTable::new(&sample_cover, vec![vec![vec![0]; 400]; 2]).checked_invariant("checked invariant");
    let tolerance =
        sampling_tolerance(&sample_cover, &sample_runs, &[rq(1, 10), rq(1, 10)], 10).checked_invariant("checked invariant");
    assert_eq!(tolerance.uniform_tolerance, rq(1, 5));
    println!("Sampling: iid compatible-population pair tolerance 1/5, failure bound 1/2");

    let query = "calibration-replay".to_owned();
    let profile = FiniteProfile::new(
        vec![(query.clone(), true)],
        BTreeSet::from([query.clone()]),
        BTreeSet::new(),
        1,
    )
    .checked_invariant("checked invariant");
    let evidence = [TableEvidence {
        query: query.clone(),
        value: verify_calibration_receipt(&packet, &receipt).checked_invariant("checked invariant"),
    }];
    let status_receipt = profile.evaluate_with_receipt(&query, &evidence).checked_invariant("checked invariant");
    profile
        .verify_receipt(&query, &evidence, &status_receipt)
        .checked_invariant("checked invariant");
    assert_eq!(status_receipt.status, ProfileStatus::Proved);
    println!("Profile: Proved in the declared finite table; receipt replay verified");
}
