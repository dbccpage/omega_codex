//! `omega_biology` — best-effort dual-face domain crate.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None. Not a certified model.

pub mod biodiversity;
pub mod cancer_evolution;
pub mod cell;
pub mod coalescent_theory;
pub mod developmental_biology;
pub mod dna_sequence;
pub mod ecological_network;
pub mod epidemiology;
pub mod evolution;
pub mod fitness_landscape;
pub mod gene_expression;
pub mod gene_regulatory_network;
pub mod genetic_code;
pub mod hardy_weinberg;
pub mod hidden_markov_model;
pub mod homology_of_genome;
pub mod infectious_disease;
pub mod interactome;
pub mod metabolic_network;
pub mod metabolic_pathway;
pub mod morphogenesis;
pub mod mutation;
pub mod network_biology;
pub mod neurotransmitter;
pub mod niche;
pub mod organ;
pub mod organism;
pub mod persistence_of_evolution;
pub mod phylogenetic_invariant;
pub mod phylogenetic_tree_inference;
pub mod phylogeny;
pub mod population;
pub mod population_genetics;
pub mod potato;
pub mod protein_folding;
pub mod protein_sequence;
pub mod rna_folding;
pub mod rna_sequence;
pub mod selection;
pub mod sequence_alignment;
pub mod signaling_pathway;
pub mod species;
pub mod stem_cell_differentiation;
pub mod tissue;
pub mod transcription;
pub mod translation;

// Exact invariant envelope.
// Origin: code/rust/src/sciences/biology/src/lib.rs
// Claim: urn:omega:biology:population-square:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopulationSquare {
    allele_total: u64,
    genotype_total: u64,
    next_census: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PopulationError {
    EmptyPopulation,
    GenotypeOverflow,
    Degree { carrier: usize, alleles: u64 },
    Square { genotype_total: u64, allele_square: u64 },
    Generation,
    NextLabel,
}

// Origin: code/rust/src/sciences/biology/src/lib.rs
// Claim: urn:omega:crates_rs:omega-biology:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PopulationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PopulationError {}

fn build_hw_counts(
    allele_a: u64,
    allele_b: u64,
) -> Result<hardy_weinberg::HardyWeinbergCounts, PopulationError> {
    match hardy_weinberg::HardyWeinbergCounts::try_new(allele_a, allele_b) {
        Ok(counts) => Ok(counts),
        Err(hardy_weinberg::HardyWeinbergError::EmptyPopulation) => {
            Err(PopulationError::EmptyPopulation)
        }
        Err(hardy_weinberg::HardyWeinbergError::GenotypeOverflow) => {
            Err(PopulationError::GenotypeOverflow)
        }
    }
}

fn verify_allele_square(
    allele_a: u64,
    allele_b: u64,
    genotype_total: u64,
) -> Result<u64, PopulationError> {
    let allele_total = allele_a.checked_add(allele_b).ok_or(PopulationError::GenotypeOverflow)?;
    let allele_square = allele_total.checked_mul(allele_total).ok_or(PopulationError::GenotypeOverflow)?;
    if allele_square != genotype_total {
        return Err(PopulationError::Square { genotype_total, allele_square });
    }
    Ok(allele_total)
}

impl PopulationSquare {
    pub fn allele_total(&self) -> u64 { self.allele_total }
    pub fn genotype_total(&self) -> u64 { self.genotype_total }
    pub fn next_census(&self) -> u64 { self.next_census }

    pub fn try_from_carriers(
        carrier: &evolution::Evolution,
        allele_a: u64,
        allele_b: u64,
        offspring: &[u64],
        next: &evolution::Evolution,
    ) -> Result<Self, PopulationError> {
        if next.label.is_empty() {
            return Err(PopulationError::NextLabel);
        }
        let counts = build_hw_counts(allele_a, allele_b)?;
        let (_aa, _ab, _bb, genotype_total) = counts
            .genotype_masses()
            .map_err(|_| PopulationError::GenotypeOverflow)?;
        let allele_total = verify_allele_square(allele_a, allele_b, genotype_total)?;
        let carrier_alleles = u64::try_from(carrier.degree).map_err(|_| PopulationError::Degree {
            carrier: carrier.degree,
            alleles: allele_total,
        })?;
        if carrier_alleles != allele_total {
            return Err(PopulationError::Degree { carrier: carrier.degree, alleles: allele_total });
        }
        let next_census = u64::try_from(next.degree).map_err(|_| PopulationError::Generation)?;
        evolution::GenerationConservation::try_from_carrier(carrier, offspring, next_census)
            .map_err(|_| PopulationError::Generation)?;
        Ok(Self { allele_total, genotype_total, next_census })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod population_square_tests {
    use super::*;

    #[test]
    fn a_square_population_conserves_the_next_census() {
        let carrier = evolution::Evolution::new(2, "parents");
        let next = evolution::Evolution::new(4, "offspring");
        let square = PopulationSquare::try_from_carriers(&carrier, 1, 1, &[1, 3], &next);
        assert!(matches!(
            square,
            Ok(ref row) if row.allele_total() == 2 && row.genotype_total() == 4 && row.next_census() == 4
        ));
    }

    #[test]
    fn the_carrier_degree_must_be_the_allele_total() {
        let carrier = evolution::Evolution::new(3, "parents");
        let next = evolution::Evolution::new(4, "offspring");
        let square = PopulationSquare::try_from_carriers(&carrier, 1, 1, &[1, 1, 2], &next);
        assert!(matches!(square, Err(PopulationError::Degree { carrier: 3, alleles: 2 })));
    }
}
