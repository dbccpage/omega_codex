//! V0* contract. Fixtures are built here and passed to the shipped functions.

use _v0::*;

fn bowtie_case() -> (SignedGraph, Vec<usize>) {
    let graph = SignedGraph::try_new(
        5,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (0, 3, 0),
            (3, 4, 0),
            (4, 0, 0),
        ],
    )
    .unwrap();
    (graph, vec![0, 3, 4])
}

#[test]
fn authority_effect_is_none() {
    assert_eq!(authority_effect(), None);
    assert_eq!(AUTHORITY_EFFECT, None);
}

#[test]
fn obstruction_changes_and_distinction_holds() {
    let (graph, protected) = bowtie_case();
    let before = identify(&graph, &protected).unwrap();
    assert!(!before.sign_class_zero());
    assert!(before.h1_dimension > 0);
    assert!(before.phi.floor > 0);
    let healed = heal_once(&graph, &protected).unwrap();
    assert_ne!(healed.before.obstruction_id(), healed.after.obstruction_id());
    assert_eq!(healed.before.protected_sign, healed.after.protected_sign);
    assert_eq!(healed.before.h1_dimension, healed.after.h1_dimension);
    assert!(healed.after.h1_dimension > 0);
    assert!(healed.after.phi.floor < healed.before.phi.floor);
    assert!(!healed.after.phi.increases_over(healed.before.phi));
    assert_eq!(healed.after.protected_sign, cycle_sign(&healed.graph, &protected).unwrap());
}

#[test]
fn gauge_preserves_the_class_and_is_not_the_lift() {
    let (graph, protected) = bowtie_case();
    let gauged = gauge_vertex(&graph, 1).unwrap();
    let sep = separate(&graph, &gauged, &protected).unwrap();
    assert_eq!(sep.class_delta, 0);
    assert!(sep.epsilon > 0);
    assert!(sep.label().unwrap().starts_with("0+"));
    let lifted = heal_once(&graph, &protected).unwrap();
    assert_ne!(
        lifted.before.obstruction_id(),
        lifted.after.obstruction_id()
    );
}

#[test]
fn square_grid_is_monotone_and_separated_by_lifts() {
    let (graph, protected) = bowtie_case();
    let grid = square_grid(&graph, &protected).unwrap();
    assert_eq!(grid.levels.len(), 2);
    assert_eq!(grid.levels[0].cells.len(), 2);
    assert_eq!(grid.levels[1].cells.len(), 2);
    assert!(grid.lift.floor_after < grid.lift.floor_before);
    assert_ne!(grid.lift.obstruction_before, grid.lift.obstruction_after);
    assert_eq!(grid.lift.distinction_before, grid.lift.distinction_after);
    assert_eq!(grid.lift.h1_before, grid.lift.h1_after);
    assert!(grid.lift.h1_after > 0);
    assert_eq!(grid.levels[0].separation.class_delta, 0);
    assert!(grid.levels[0].separation.epsilon > 0);
    assert_eq!(grid.levels[1].separation.class_delta, 0);
    assert!(grid.levels[1].separation.epsilon > 0);
    assert!(grid.levels[1].phi.label().starts_with("0+"));
    for level in &grid.levels {
        for cell in &level.cells {
            assert!(!cell.identity.phi.increases_over(level.cells[0].identity.phi));
            assert_eq!(cell.identity.protected_sign, grid.lift.distinction_before);
        }
    }
    let back = admit_lambda(&grid.levels[1].cells[0].graph, &protected, 0);
    assert_eq!(back, Err(Refuse::IncreasesPhi));
}

#[test]
fn erased_distinction_and_vanished_class_fail_closed() {
    let (graph, protected) = bowtie_case();
    let protected_edge = graph.edge_index(0, 3).unwrap();
    let erased = admit_lambda(&graph, &protected, protected_edge);
    assert_eq!(erased, Err(Refuse::ErasedDistinction));

    let even = SignedGraph::try_new(3, &[(0, 1, 0), (1, 2, 0), (2, 0, 0)]).unwrap();
    let id = cohomology_report(&even, &[0, 1, 2]).unwrap();
    assert!(id.sign_class_zero());
    assert!(id.h1_dimension > 0);
    let edge = SignedGraph::try_new(2, &[(0, 1, 0)]).unwrap();
    assert_eq!(h1_dimension(&edge), 0);
    assert_eq!(
        vanished_class_as_h1_zero(&even, &[0, 1, 2]),
        Err(Refuse::VanishedClassIsNotH1Zero)
    );
    let odd = SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).unwrap();
    let odd_report = vanished_class_as_h1_zero(&odd, &[0, 1, 2]).unwrap();
    assert!(!odd_report.sign_class_zero());
    assert!(odd_report.h1_dimension > 0);
    assert_eq!(
        heal_once(&odd, &[0, 1, 2]),
        Err(Refuse::ErasedDistinction)
    );
}

#[test]
fn symmetry_cut_and_burnside_refusal() {
    let mut edges = Vec::new();
    for u in 0..4 {
        for v in (u + 1)..4 {
            edges.push((u, v, 1u8));
        }
    }
    let k4 = SignedGraph::try_new(4, &edges).unwrap();
    let cut = symmetry_cut(&k4).unwrap();
    assert!(cut.basis_ops < cut.naive_ops);
    assert_eq!(cut.basis_odd, cut.naive_odd);
    assert!(cut.h1_dimension > 0);

    match triangle_rotation_burnside() {
        OrbitReport::Counted {
            orbits,
            enumerated,
            group_order,
            configurations,
        } => {
            assert_eq!(orbits, enumerated);
            assert!(group_order > 1);
            assert!(orbits < configurations);
        }
        OrbitReport::NotBurnside { reason } => panic!("{reason}"),
    }
    match large_group_generator_average(5001) {
        OrbitReport::NotBurnside { reason } => {
            assert!(reason.contains("not Burnside"));
        }
        OrbitReport::Counted { .. } => panic!("large-group branch returned a count"),
    }
    let edge = SignedGraph::try_new(2, &[(0, 1, 0)]).unwrap();
    assert!(symmetry_cut(&edge).is_err());
    let wide_graph = SignedGraph::try_new(65, &[(0, 1, 0)]).unwrap();
    assert!(symmetry_cut(&wide_graph).is_err());
}

#[test]
fn retrospective_merge_requires_values_and_refuses_euler_alias() {
    let (graph, _) = bowtie_case();
    let basis = construction_basis("spanning-tree", &graph);
    let simple = construction_simple("simple-cycles", &graph);
    assert!(retrospective_merge(&basis, &simple).is_ok());
    let named = Construction {
        name: "h1",
        compared_values: false,
        obstruction_odd: basis.obstruction_odd,
        h1_dimension: basis.h1_dimension,
    };
    assert_eq!(
        retrospective_merge(&named, &named),
        Err(ExperimentRefuse::NameOnlyMerge)
    );
    let even = SignedGraph::try_new(3, &[(0, 1, 0), (1, 2, 0), (2, 0, 0)]).unwrap();
    assert_eq!(
        merge_euler_with_syndrome(&even),
        Err(ExperimentRefuse::ConstructionsDisagree)
    );
    let odd = SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).unwrap();
    assert_eq!(
        merge_euler_with_syndrome(&odd),
        Err(ExperimentRefuse::RankIsNotTheSyndrome)
    );
    let receipt = experiment_receipts().unwrap();
    assert!(receipt.contains("constructions=Ok(())"));
    assert!(receipt.contains("negative_control_euler_even=Err(ConstructionsDisagree)"));
    assert!(receipt.contains("negative_control_euler_odd=Err(RankIsNotTheSyndrome)"));
    assert!(!receipt.contains("euler_even=Ok"));
    assert!(!receipt.contains("euler_odd=Ok"));
}

#[test]
fn crystallization_beats_brute_and_repetition_is_not_a_law() {
    let (graph, protected) = bowtie_case();
    let second = SignedGraph::try_new(
        6,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
        ],
    )
    .unwrap();
    let generator = discover(&[(&graph, protected.as_slice()), (&second, &[3, 4, 5])]).unwrap();
    assert!(generator.is_verified());
    assert_eq!(repetition_as_law(8), Err(ExperimentRefuse::RepetitionIsNotALaw));

    let held = SignedGraph::try_new(
        9,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
            (6, 7, 1),
            (7, 8, 1),
            (8, 6, 1),
        ],
    )
    .unwrap();
    let protected = vec![3, 4, 5];
    let reused = investigate(&held, &protected, Some(&generator)).unwrap();
    let fresh = investigate(&held, &protected, None).unwrap();
    let applied = apply_generator(&held, &protected, &generator).unwrap();
    let searched = brute_clear(&held, &protected).unwrap();
    assert!(reused.used_prior);
    assert!(!fresh.used_prior);
    assert!(
        applied.ops < searched.ops,
        "apply {} is not below the first clearing mask {}",
        applied.ops,
        searched.ops
    );
    assert!(reused.ops < fresh.ops, "{} >= {}", reused.ops, fresh.ops);
    assert_eq!(reused.distinction, fresh.distinction);
    assert_eq!(reused.h1_dimension, fresh.h1_dimension);
    assert!(reused.h1_dimension > 0);
    assert_eq!(reused.phi.floor, 0);
    assert!(reused.phi.residual > 0);
    assert!(!reused.phi.increases_over(fresh.phi));
}

#[test]
fn workflow_output_changes_the_next_run_only_when_carried() {
    let (graph, protected) = bowtie_case();
    let second = SignedGraph::try_new(
        6,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
        ],
    )
    .unwrap();
    let first = investigate(&graph, &protected, None).unwrap();
    assert!(!first.used_prior);
    let generator = discover(&[(&graph, protected.as_slice()), (&second, &[3, 4, 5])]).unwrap();
    let held = SignedGraph::try_new(
        9,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
            (6, 7, 1),
            (7, 8, 1),
            (8, 6, 1),
        ],
    )
    .unwrap();
    let held_p = vec![3, 4, 5];
    let carried = investigate(&held, &held_p, Some(&generator)).unwrap();
    let disconnected = investigate(&held, &held_p, None).unwrap();
    assert!(carried.used_prior);
    assert!(!disconnected.used_prior);
    assert!(carried.ops < disconnected.ops);
    assert_ne!(carried.ops, first.ops);
}

#[test]
fn representative_entry_is_stable() {
    let left = representative_json().unwrap();
    let right = representative_json().unwrap();
    assert_eq!(left, right);
    let report = representative_report().unwrap();
    assert_ne!(report.obstruction_before, report.obstruction_after);
    assert_eq!(report.distinction_before, report.distinction_after);
    assert!(report.held_out_reuse_ops < report.uncrystallized_ops);
    assert!(report.h1_dimension > 0);
    assert_eq!(report.authority_effect, None);
    assert!(report.phi_after.starts_with("0+"));
    assert!(report.separation.starts_with("0+"));
    assert_ne!(report.phi_after, report.separation);
    let mut obs = 0u8;
    for bit in &report.obstruction_signs {
        obs ^= bit;
    }
    let mut dist = 0u8;
    for bit in &report.distinction_signs {
        dist ^= bit;
    }
    assert_eq!(obs, 1);
    assert_eq!(dist, report.distinction_before);
}

#[test]
fn measurement_counts_a_duplicate_file_and_lists_every_row() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let text = measure_report(&root.join("tests").join("hist_fixture"), &root, None);
    for row in [
        "Rust source files",
        "Non-generated Rust source lines",
        "Distinct executable operations",
        "Duplicated mathematical constructions",
        "External mathematical dependencies",
        "Supported test cases",
        "Verified mathematical relationships",
        "Computation cost on common fixtures",
        "Cost of reconstruction adapters",
        "Encoding:",
        "Kolmogorov",
    ] {
        assert!(text.contains(row), "{row} missing from {text}");
    }
    assert!(text.contains("Duplicated mathematical constructions\thistorical=1"));
    assert!(text.contains("reconstructed=0\nExternal"));
    assert!(text.contains("Verified mathematical relationships\thistorical=0\treconstructed=0"));
    let src_files = rust_source_files(&root.join("src"));
    let file_row = text.lines().next().expect("file row");
    assert!(
        file_row.ends_with(&format!("reconstructed={src_files}")),
        "{file_row} does not count every src file ({src_files})"
    );
}

fn rust_source_files(dir: &std::path::Path) -> usize {
    let mut count = 0usize;
    let Ok(entries) = std::fs::read_dir(dir) else {
        return 0;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            count += rust_source_files(&path);
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            count += 1;
        }
    }
    count
}

use std::path::PathBuf;
