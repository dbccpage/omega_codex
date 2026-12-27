//! Cross-check `engine_majorana` surface grids and `h1_basis` against canonical
//! `engine_homology::square_lattice` constructions (moved from `engine_homology`
//! so math crates never depend on physics crates).
//!
//! AuthorityEffect: None.

use engine_homology::square_lattice::{open_square_complex, periodic_square_complex};
use engine_majorana::complexes::{surface_grid, ChainComplexGf2};

#[test]
fn the_periodic_lattice_matches_surface_grid_entry_by_entry() {
    for (m, n) in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 5)] {
        let theirs = surface_grid(m, n, true);
        let lattice = periodic_square_complex(m, n).unwrap();
        let ours = lattice.f2_complex().unwrap();
        let from_math = ChainComplexGf2::try_from_homology_lattice("periodic", &lattice).unwrap();
        assert_eq!(
            (theirs.num_vertices, theirs.num_edges, theirs.num_faces),
            (ours.cell_count(0), ours.cell_count(1), ours.cell_count(2))
        );
        assert_eq!(theirs.d0.data, ours.coboundary(0).unwrap().to_rows(), "d0 of {m} x {n}");
        assert_eq!(theirs.d1.data, ours.coboundary(1).unwrap().to_rows(), "d1 of {m} x {n}");
        assert_eq!(from_math.d0.data, theirs.d0.data);
        assert_eq!(from_math.d1.data, theirs.d1.data);
    }
}

#[test]
fn the_open_lattice_matches_surface_grid_entry_by_entry() {
    for (m, n) in [(1, 1), (2, 2), (2, 3), (4, 3)] {
        let theirs = surface_grid(m, n, false);
        let lattice = open_square_complex(m, n).unwrap();
        let ours = lattice.f2_complex().unwrap();
        let from_math = ChainComplexGf2::try_from_homology_lattice("open", &lattice).unwrap();
        assert_eq!(
            (theirs.num_vertices, theirs.num_edges, theirs.num_faces),
            (ours.cell_count(0), ours.cell_count(1), ours.cell_count(2))
        );
        assert_eq!(theirs.d0.data, ours.coboundary(0).unwrap().to_rows(), "d0 of {m} x {n}");
        assert_eq!(theirs.d1.data, ours.coboundary(1).unwrap().to_rows(), "d1 of {m} x {n}");
        assert_eq!(from_math.d0.data, theirs.d0.data);
        assert_eq!(from_math.d1.data, theirs.d1.data);
    }
}

#[test]
fn an_independent_h1_computation_finds_the_same_dimension() {
    for (m, n) in [(2, 2), (3, 3), (3, 5)] {
        let theirs = surface_grid(m, n, true);
        let basis = engine_majorana::h1_basis(&theirs.d0, &theirs.d1);
        let ours = periodic_square_complex(m, n).unwrap().f2_complex().unwrap();
        assert_eq!(basis.dim, ours.cohomology_dimension(1).unwrap());
        assert_eq!(basis.dim, 2);
        assert_eq!(theirs.d0.to_f2_matrix().unwrap().rank(), theirs.d0.rref().0);
    }
    let planar = surface_grid(3, 3, false);
    assert_eq!(engine_majorana::h1_basis(&planar.d0, &planar.d1).dim, 0);
}

