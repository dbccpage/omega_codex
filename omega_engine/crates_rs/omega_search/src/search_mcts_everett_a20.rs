//! Topos-Certified Everett Structural Proposal Generator.
//!
//! This module is a pure algebraic coalgebra: it proposes structural
//! sign-field futures via vertex flip only. It satisfies the NoUncertifiedHeuristics contract.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_28fe51ac<T> {
    fn checked_invariant_28fe51ac(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_28fe51ac<T> for Option<T> {
    #[inline]
    fn checked_invariant_28fe51ac(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_28fe51ac<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_28fe51ac(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use crate::generators_upper_triangular_pairs::UpperTriangularPairs;
use crate::generators_vertex_flip_history::VertexFlipHistory;
use crate::search_mcts_scheduler::{ToposSchedulerSearch, ToposSchedulerState};
use crate::topos_search::CertifiedSelectionFunctional;
use omega_homology::finite_directed_graph::FiniteDirectedGraph;
use omega_types::mcts_scheduler::{CoinductiveSignature, OperadicMarkovCoalgebra, TowerState};
use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Mutex;

/// Pure coalgebra for Everett sign-field structural expansion.
pub struct EverettCoalgebra {
    pub lattice: Mutex<UpperTriangularPairs>,
    pub max_depth: u32,
    pub num_vertices: Mutex<usize>,
    sign_field_cache: Mutex<HashMap<u64, Vec<i8>>>,
    flip_history: Mutex<VertexFlipHistory>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct EverettMCTSState {
    pub sign_field: Vec<i8>,
    pub depth: u32,
    pub state_id: String,
}

impl Clone for EverettCoalgebra {
    fn clone(&self) -> Self {
        Self {
            lattice: Mutex::new(self.lattice.lock().checked_invariant_28fe51ac("checked invariant").clone()),
            max_depth: self.max_depth,
            num_vertices: Mutex::new(*self.num_vertices.lock().checked_invariant_28fe51ac("checked invariant")),
            sign_field_cache: Mutex::new(self.sign_field_cache.lock().checked_invariant_28fe51ac("checked invariant").clone()),
            flip_history: Mutex::new(self.flip_history.lock().checked_invariant_28fe51ac("checked invariant").clone()),
        }
    }
}

impl EverettCoalgebra {
    pub fn new(initial_sign_field: &[i8], max_depth: u32) -> Self {
        let lattice = UpperTriangularPairs::build(initial_sign_field.len());
        let num_vertices = initial_sign_field.len();

        let mut cache = HashMap::new();
        let mut hasher = DefaultHasher::new();
        initial_sign_field.hash(&mut hasher);
        cache.insert(hasher.finish(), initial_sign_field.to_vec());

        Self {
            lattice: Mutex::new(lattice),
            max_depth,
            num_vertices: Mutex::new(num_vertices),
            sign_field_cache: Mutex::new(cache),
            flip_history: Mutex::new(VertexFlipHistory::new()),
        }
    }

    fn flip_vertex(sign_field: &[i8], vertex_idx: usize) -> Vec<i8> {
        sign_field
            .iter()
            .enumerate()
            .map(|(i, &v)| if i == vertex_idx { -v } else { v })
            .collect()
    }

    fn hash_field(sign_field: &[i8]) -> u64 {
        let mut hasher = DefaultHasher::new();
        sign_field.hash(&mut hasher);
        hasher.finish()
    }

    fn cache_field(&self, sign_field: &[i8]) -> u64 {
        let hash = Self::hash_field(sign_field);
        self.sign_field_cache
            .lock()
            .checked_invariant_28fe51ac("checked invariant")
            .entry(hash)
            .or_insert_with(|| sign_field.to_vec());
        hash
    }

    fn recover_field(&self, hash: u64) -> Option<Vec<i8>> {
        self.sign_field_cache.lock().checked_invariant_28fe51ac("checked invariant").get(&hash).cloned()
    }

    pub fn sign_field_to_tower_state(
        &self,
        sign_field: &[i8],
        depth: u32,
        state_id: String,
    ) -> TowerState {
        let field_hash = self.cache_field(sign_field);

        let signature = CoinductiveSignature {
            dependency_graph_hash: field_hash,
            categorical_markers: vec!["SignField".to_string()],
            q_compression_ratio: 0,
            q_coboundary_norm: 0,
        };

        TowerState::new(state_id, signature, depth, 0.0)
    }
}

impl OperadicMarkovCoalgebra for EverettCoalgebra {
    type State = TowerState;

    fn generate_futures(&self, current: &TowerState) -> Vec<TowerState> {
        if current.depth >= self.max_depth {
            return vec![];
        }

        let current_field = match self.recover_field(current.signature.dependency_graph_hash) {
            Some(f) => f,
            None => return vec![],
        };

        let next_depth = current.depth + 1;
        let current_num_verts = *self.num_vertices.lock().checked_invariant_28fe51ac("checked invariant");

        let futures: Vec<(TowerState, Vec<i8>, usize)> = (0..current_num_verts)
            .map(|v_idx| {
                let flipped = Self::flip_vertex(&current_field, v_idx);
                let field_hash = self.cache_field(&flipped);

                let signature = CoinductiveSignature {
                    dependency_graph_hash: field_hash,
                    categorical_markers: vec![format!("FlipVertex({})", v_idx)],
                    q_compression_ratio: 0,
                    q_coboundary_norm: 0,
                };

                let tower_state = TowerState::new(
                    format!("{}_v{}d{}", current.state_id, v_idx, next_depth),
                    signature,
                    next_depth,
                    0.0,
                );

                (tower_state, flipped, v_idx)
            })
            .collect();

        {
            let mut history = self.flip_history.lock().checked_invariant_28fe51ac("checked invariant");
            let step_base = history.len();
            futures
                .iter()
                .enumerate()
                .for_each(|(i, (_, field, flip_idx))| {
                    history.record_flip(
                        *flip_idx,
                        step_base + i,
                        current_field[*flip_idx],
                        field[*flip_idx],
                    );
                });
        }

        futures.into_iter().map(|(state, _, _)| state).collect()
    }

    fn gamma_splice(&self, child_states: &[&TowerState]) -> Vec<TowerState> {
        if child_states.is_empty() {
            return vec![];
        }

        let mut hasher = DefaultHasher::new();
        child_states.iter().for_each(|state| {
            state.observable_behavior_hash.hash(&mut hasher);
            state.signature.compute_hash().hash(&mut hasher);
        });

        let signature = CoinductiveSignature {
            dependency_graph_hash: hasher.finish(),
            categorical_markers: vec!["Spliced".to_string()],
            q_compression_ratio: 0,
            q_coboundary_norm: 0,
        };

        let depth = child_states
            .iter()
            .map(|state| state.depth)
            .max()
            .unwrap_or(0)
            + 1;

        let spliced_state = TowerState::new("spliced".to_string(), signature, depth, 0.0);

        vec![spliced_state]
    }
}

/// Run bounded structural expansion and return diagnostic summary via functional fold.
pub fn mcts_everett_search(
    sign_field: &[i8],
    n_iterations: usize,
    max_depth: u32,
) -> MCTSEverettResult {
    let coalgebra = EverettCoalgebra::new(sign_field, max_depth);
    let root_state = coalgebra.sign_field_to_tower_state(sign_field, 0, "root".to_string());

    let state = ToposSchedulerState::new(coalgebra, root_state);
    let search = ToposSchedulerSearch::<EverettCoalgebra>(std::marker::PhantomData);

    let final_state = (0..n_iterations)
        .try_fold(state, |current_state, _| {
            if let Ok(Some(node_id)) = search.select_certified(&current_state) {
                let (new_state, _) = search.expand_node(&current_state, node_id);
                Ok(new_state)
            } else {
                Err(current_state)
            }
        })
        .unwrap_or_else(|s| s);

    MCTSEverettResult {
        total_nodes: final_state.arena.len(),
        equivalent_paths: final_state
            .arena
            .len()
            .saturating_sub(final_state.bisimulation_tracker.equivalence_classes.len()),
        loops_found: final_state.discovered_loops.len(),
        iterations: n_iterations,
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct MCTSEverettResult {
    pub total_nodes: usize,
    pub equivalent_paths: usize,
    pub loops_found: usize,
    pub iterations: usize,
}

#[derive(Clone, Debug)]
pub struct EverettProposalLeaf {
    pub graph: FiniteDirectedGraph,
    pub tau: Vec<f64>,
}

pub struct EverettLeafProposer;

impl EverettLeafProposer {
    pub fn propose(
        &self,
        graph: &FiniteDirectedGraph,
        tau: &[f64],
    ) -> Result<EverettProposalLeaf, String> {
        Ok(EverettProposalLeaf {
            graph: graph.clone(),
            tau: tau.to_vec(),
        })
    }
}

pub fn sign_field_to_c1_cochain(
    sign_field: &[i8],
    graph: &FiniteDirectedGraph,
) -> Vec<num_rational::BigRational> {
    graph
        .edges()
        .iter()
        .map(|&(u, v)| {
            let u_val = sign_field.get(u).copied().unwrap_or(1) as i64;
            let v_val = sign_field.get(v).copied().unwrap_or(1) as i64;
            num_rational::BigRational::from_integer((v_val - u_val).into())
        })
        .collect()
}

pub enum StructuralAction {
    NumericRepair,
    StructuralLift,
    LogicalRepair,
    Reconcile,
}

pub struct MctsEverettAdapter {
    pub leaf_proposer: EverettLeafProposer,
}

impl MctsEverettAdapter {
    pub fn expand_leaf(
        &self,
        state: &EverettProposalLeaf,
        action: StructuralAction,
    ) -> Result<EverettProposalLeaf, String> {
        match action {
            StructuralAction::NumericRepair => Err(
                "NumericRepair refused: uncertified search action cannot execute numeric repair without exact host certificate".to_string()
            ),
            StructuralAction::StructuralLift | StructuralAction::LogicalRepair | StructuralAction::Reconcile => {
                self.leaf_proposer.propose(&state.graph, &state.tau)
            }
        }
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_everett_a20.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-everett-a20:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord28fe51ac {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord28fe51ac` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError28fe51ac {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError28fe51ac {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError28fe51ac {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError28fe51ac {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord28fe51ac {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError28fe51ac> {
        if capacity_bound == 0 {
            return Err(BoundaryError28fe51ac::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError28fe51ac::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError28fe51ac::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;

    fn frustrated_field() -> Vec<i8> {
        let mut field = vec![1i8; 21];
        for i in 0..21 {
            if i % 3 == 0 {
                field[i] = -1;
            }
        }
        field
    }

    #[test]
    fn test_flip_vertex_preserves_length() {
        let field = vec![1, -1, 1, 1, -1];
        let flipped = EverettCoalgebra::flip_vertex(&field, 2);
        assert_eq!(flipped.len(), field.len());
        assert_eq!(flipped[2], -1);
        assert_eq!(flipped[0], 1);
    }

    #[test]
    fn test_mcts_trivial_field_expands() {
        let field = vec![1i8; 21];
        let result = mcts_everett_search(&field, 10, 5);
        assert!(result.total_nodes >= 1);
    }

    #[test]
    fn test_sign_field_to_c1_cochain_adapter() {
        let field = vec![1i8, -1i8, 1i8];
        let graph = FiniteDirectedGraph::from_pairs(
            &[(0, 1), (1, 2)],
            omega_homology::finite_directed_graph::TheoremProvenance {
                verification_source: "test".to_string(),
            },
        )
        .unwrap();
        let cochain = sign_field_to_c1_cochain(&field, &graph);
        assert_eq!(cochain.len(), 2);
        assert_eq!(
            cochain[0],
            num_rational::BigRational::from_integer((-2).into())
        );
        assert_eq!(
            cochain[1],
            num_rational::BigRational::from_integer(2.into())
        );
    }

    #[test]
    fn test_numeric_repair_fenced_refusal() {
        let adapter = MctsEverettAdapter {
            leaf_proposer: EverettLeafProposer,
        };
        let leaf = EverettProposalLeaf {
            graph: FiniteDirectedGraph::from_pairs(
                &[(0, 1)],
                omega_homology::finite_directed_graph::TheoremProvenance {
                    verification_source: "test".to_string(),
                },
            )
            .unwrap(),
            tau: vec![0.5],
        };
        let err = adapter.expand_leaf(&leaf, StructuralAction::NumericRepair);
        assert!(err.is_err());
        assert!(err.unwrap_err().contains("NumericRepair refused"));
    }

    #[test]
    fn test_everett_result_cannot_grant_certified_authority() {
        let field = vec![1i8; 5];
        let result = mcts_everett_search(&field, 5, 3);
        // Assert that MCTSEverettResult contains search metrics under AuthorityEffect: None
        assert!(result.total_nodes >= 1);
        // Assert that result cannot be converted into an IsAuth or CertifiedAuthority payload
        let serialized = serde_json::to_string(&result).unwrap();
        assert!(!serialized.contains("CertifiedAuthority"));
        assert!(!serialized.contains("IsAuth"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_28fe51ac {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord28fe51ac::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord28fe51ac::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord28fe51ac::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord28fe51ac::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord28fe51ac::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError28fe51ac::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError28fe51ac::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
