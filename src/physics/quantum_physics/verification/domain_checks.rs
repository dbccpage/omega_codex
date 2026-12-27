use algebraic_fields::finite_cyclotomic_tower as cyclotomic_tower;
#[path = "../gravity/finite_spinfoam_model.rs"]
pub mod finite_spinfoam_model;
use algebraic_fields::gaussian_identities as gaussian_rational;
use engine_number_theory::finite_difference as primitive_difference;
use engine_finite_probability::normalization_witness as primitives;
pub use crate::simplicial_entropy_schedule;

pub fn domain_invariants_hold() -> Result<(), &'static str> {
    const NAMES: &[&str] = &[
        "cyclotomic_tower",
        "gaussian_rational",
        "primitive_difference",
        "primitives",
    ];
    let mut mass = 0u64;
    for (index, name) in NAMES.iter().enumerate() {
        if name.is_empty() || NAMES[..index].contains(name) {
            return Err("domain module list is not a set of names");
        }
        mass += (index as u64) + 1;
    }
    let n = NAMES.len() as u64;
    if mass != n * (n + 1) / 2 {
        return Err("domain index mass");
    }
    gaussian_rational::sample_norm_identity()?;
    cyclotomic_tower::prime_relation_vanishes()?;
    primitive_difference::sample_cocycle().map_err(|_| "primitive difference cocycle")?;
    let total = primitives::normalization_two_ways(&[1, 2, 3]).map_err(|_| "normalization")?;
    if total != 6 {
        return Err("weights 1+2+3 are not 6");
    }
    Ok(())
}
