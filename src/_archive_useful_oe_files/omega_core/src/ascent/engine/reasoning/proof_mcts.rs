//! --- yaml
//! title: Proof-Space MCTS
//! file_name: proof_mcts.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/proof_mcts.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/proof_mcts.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 35d9229e1d16384247ab429d7e9100aeb8451623eaf6e26bbb1a669025e08d9b
//! version: 1
//! ---
//! # Proof-Space MCTS — PUCT-Guided Tree Search Over ProofState Space
//!
//! Complements the existing mutation-strategy MCTS (`omega_engine_mcts.rs`) by
//! navigating the **proof-state** space directly. Each node is a `ProofState`,
//! each edge is a `ReasoningMove`, and search is guided by PUCT (AlphaZero-style)
//! with pluggable value and policy estimators.
//!
//! Key features:
//! - PUCT selection: Q + c * P * sqrt(N_parent) / (1 + N_child)
//! - Transposition table: state_hash → node_id prevents redundant exploration
//! - ObstructionMap integration: known-bad moves pruned before expansion
//! - Trait-based estimators: heuristic now, neural later (zero tree code changes)

use std::collections::{HashMap, HashSet};
use uuid::Uuid;

use crate::ascent::engine::reasoning::proof_state::{ProofState, ReasoningMove};
use crate::omega_engine::omega_engine_obstruction_map::ObstructionMap;

// ---------------------------------------------------------------------------
// Value & Policy Estimator traits
// ---------------------------------------------------------------------------

/// Value estimator: heuristic now, neural network later.
///
/// Estimates the probability of reaching a successful proof from the given state.
pub trait ValueEstimator: Send + Sync {
    fn estimate(&self, state: &ProofState, l1: f64) -> f64;
}

/// Policy estimator: returns prior probabilities over available moves.
///
/// Uniform now, learned policy network later.
pub trait PolicyEstimator: Send + Sync {
    fn prior(&self, state: &ProofState, moves: &[ReasoningMove]) -> Vec<f64>;
}

// ---------------------------------------------------------------------------
// L1-based heuristic estimators
// ---------------------------------------------------------------------------

/// L1-based value heuristic: V = exp(-l1_obstruction).
///
/// Low L1 → high value (close to proof). High L1 → low value (far from proof).
pub struct L1ValueEstimator;

impl ValueEstimator for L1ValueEstimator {
    fn estimate(&self, _state: &ProofState, l1: f64) -> f64 {
        (-l1).exp()
    }
}

/// Uniform policy with domain-specific boosts.
///
/// All moves get equal prior, except:
/// - VerifyGoal gets 2x boost (directly addresses goals)
/// - ComputeSign gets 1.5x boost (concrete computation)
pub struct UniformPolicyEstimator;

impl PolicyEstimator for UniformPolicyEstimator {
    fn prior(&self, _state: &ProofState, moves: &[ReasoningMove]) -> Vec<f64> {
        if moves.is_empty() {
            return Vec::new();
        }
        let mut weights: Vec<f64> = moves
            .iter()
            .map(|m| match m {
                ReasoningMove::VerifyGoal { .. } => 2.0,
                ReasoningMove::ComputeSign { .. } => 1.5,
                _ => 1.0,
            })
            .collect();

        let total: f64 = weights.iter().sum();
        if total > 0.0 {
            for w in &mut weights {
                *w /= total;
            }
        }
        weights
    }
}

// ---------------------------------------------------------------------------
// ProofMCTSNode
// ---------------------------------------------------------------------------

/// Node in proof-space MCTS.
///
/// Each node represents a concrete ProofState reached via a specific
/// ReasoningMove from its parent.
pub struct ProofMCTSNode {
    pub id: Uuid,
    /// blake3 hash from ProofState::canonical_hash().
    pub state_hash: String,
    /// The move that led to this node (None for root).
    pub parent_move: Option<ReasoningMove>,
    /// Parent node ID (None for root).
    pub parent_id: Option<Uuid>,
    /// Child node IDs.
    pub children: Vec<Uuid>,
    /// Number of times this node has been visited.
    pub visit_count: u32,
    /// Total accumulated value from backpropagation.
    pub total_value: f64,
    /// Policy prior P(move|parent_state).
    pub prior_probability: f64,
    /// L1 obstruction score from CoboundaryNorm.
    pub l1_obstruction: f64,
    /// Move keys blocked by ObstructionMap for this state.
    pub blocked_moves: HashSet<String>,
    /// Terminal success: a proof goal was verified.
    pub is_terminal_success: bool,
    /// Terminal failure: state is a dead end.
    pub is_terminal_failure: bool,
}

impl ProofMCTSNode {
    /// Average Q-value for this node.
    pub fn q_value(&self) -> f64 {
        if self.visit_count == 0 {
            0.0
        } else {
            self.total_value / self.visit_count as f64
        }
    }

    /// PUCT score: Q + c * P * sqrt(N_parent) / (1 + N_child).
    pub fn puct_score(&self, parent_visits: u32, c_puct: f64) -> f64 {
        let q = self.q_value();
        let u = c_puct * self.prior_probability * (parent_visits as f64).sqrt()
            / (1.0 + self.visit_count as f64);
        q + u
    }
}

// ---------------------------------------------------------------------------
// ProofMCTSTree
// ---------------------------------------------------------------------------

/// The proof-space MCTS tree.
///
/// Navigates ProofState space (not mutation strategy space).
/// Uses PUCT for selection, ObstructionMap for pruning, and
/// transposition tables for cycle detection.
pub struct ProofMCTSTree {
    nodes: HashMap<Uuid, ProofMCTSNode>,
    root_id: Uuid,
    /// Transposition table: state_hash → node_id.
    state_index: HashMap<String, Uuid>,
    /// Obstruction map for pruning known-bad moves.
    obstruction_map: ObstructionMap,
    /// PUCT exploration constant (default: 1.5).
    c_puct: f64,
}

impl ProofMCTSTree {
    /// Create a new tree rooted at the given proof state.
    pub fn new(root_state: &ProofState, obstruction_map: ObstructionMap) -> Self {
        let root_id = Uuid::new_v4();
        let state_hash = root_state.canonical_hash();

        let root_node = ProofMCTSNode {
            id: root_id,
            state_hash: state_hash.clone(),
            parent_move: None,
            parent_id: None,
            children: Vec::new(),
            visit_count: 0,
            total_value: 0.0,
            prior_probability: 1.0,
            l1_obstruction: 0.0,
            blocked_moves: HashSet::new(),
            is_terminal_success: false,
            is_terminal_failure: false,
        };

        let mut nodes = HashMap::new();
        nodes.insert(root_id, root_node);

        let mut state_index = HashMap::new();
        state_index.insert(state_hash, root_id);

        Self {
            nodes,
            root_id,
            state_index,
            obstruction_map,
            c_puct: 1.5,
        }
    }

    /// Set the PUCT exploration constant.
    pub fn set_c_puct(&mut self, c: f64) {
        self.c_puct = c;
    }

    /// Select the best child of a node using PUCT.
    ///
    /// Returns None if node has no children.
    pub fn select_child(&self, node_id: Uuid) -> Option<Uuid> {
        let node = self.nodes.get(&node_id)?;
        if node.children.is_empty() {
            return None;
        }

        let parent_visits = node.visit_count;
        let mut best_id = None;
        let mut best_score = f64::NEG_INFINITY;

        for &child_id in &node.children {
            if let Some(child) = self.nodes.get(&child_id) {
                let score = child.puct_score(parent_visits, self.c_puct);
                if score > best_score {
                    best_score = score;
                    best_id = Some(child_id);
                }
            }
        }

        best_id
    }

    /// Expand a node by creating children for the given moves.
    ///
    /// Filters out moves blocked by the ObstructionMap.
    /// Uses transposition table to detect already-visited states.
    /// Returns IDs of newly created child nodes.
    pub fn expand(
        &mut self,
        node_id: Uuid,
        state: &ProofState,
        moves: Vec<ReasoningMove>,
        priors: Vec<f64>,
    ) -> Vec<Uuid> {
        let l1 = self
            .nodes
            .get(&node_id)
            .map(|n| n.l1_obstruction)
            .unwrap_or(0.0);

        let mut new_children = Vec::new();

        for (i, mv) in moves.iter().enumerate() {
            let move_key = mv.key();

            // Check obstruction map
            if self.obstruction_map.is_blocked(state, l1, &move_key) {
                continue;
            }

            let prior = priors.get(i).copied().unwrap_or(0.0);

            // For now, child state hash = parent hash + move key (simplified).
            // In a full implementation, the move would be applied to produce a new ProofState.
            let child_hash = format!(
                "{}:{}",
                self.nodes
                    .get(&node_id)
                    .map(|n| n.state_hash.as_str())
                    .unwrap_or(""),
                move_key
            );

            // Transposition detection
            if let Some(&existing_id) = self.state_index.get(&child_hash) {
                // Already visited — link as child but don't create new node
                if let Some(node) = self.nodes.get_mut(&node_id) {
                    if !node.children.contains(&existing_id) {
                        node.children.push(existing_id);
                    }
                }
                continue;
            }

            let child_id = Uuid::new_v4();
            let blocked = self.obstruction_map.blocked_move_keys(state, l1);

            let child_node = ProofMCTSNode {
                id: child_id,
                state_hash: child_hash.clone(),
                parent_move: Some(mv.clone()),
                parent_id: Some(node_id),
                children: Vec::new(),
                visit_count: 0,
                total_value: 0.0,
                prior_probability: prior,
                l1_obstruction: 0.0, // Will be set by caller after evaluation
                blocked_moves: blocked,
                is_terminal_success: false,
                is_terminal_failure: false,
            };

            self.nodes.insert(child_id, child_node);
            self.state_index.insert(child_hash, child_id);

            if let Some(node) = self.nodes.get_mut(&node_id) {
                node.children.push(child_id);
            }

            new_children.push(child_id);
        }

        new_children
    }

    /// Backpropagate a value from a leaf node to the root.
    pub fn backpropagate(&mut self, leaf_id: Uuid, value: f64) {
        let mut current = Some(leaf_id);
        while let Some(id) = current {
            if let Some(node) = self.nodes.get_mut(&id) {
                node.visit_count += 1;
                node.total_value += value;
                current = node.parent_id;
            } else {
                break;
            }
        }
    }

    /// Run the full MCTS search loop.
    ///
    /// Performs `n_simulations` iterations of select → expand → evaluate → backpropagate.
    /// Returns the best move from the root (highest visit count).
    pub fn search(
        &mut self,
        root_state: &ProofState,
        n_simulations: u32,
        value_fn: &dyn ValueEstimator,
        policy_fn: &dyn PolicyEstimator,
    ) -> Option<ReasoningMove> {
        for _ in 0..n_simulations {
            // SELECT: walk down the tree using PUCT
            let mut current_id = self.root_id;
            loop {
                let has_children = self
                    .nodes
                    .get(&current_id)
                    .map(|n| !n.children.is_empty())
                    .unwrap_or(false);

                let is_terminal = self
                    .nodes
                    .get(&current_id)
                    .map(|n| n.is_terminal_success || n.is_terminal_failure)
                    .unwrap_or(false);

                if !has_children || is_terminal {
                    break;
                }

                match self.select_child(current_id) {
                    Some(child_id) => current_id = child_id,
                    None => break,
                }
            }

            // Check terminal
            let is_terminal = self
                .nodes
                .get(&current_id)
                .map(|n| n.is_terminal_success || n.is_terminal_failure)
                .unwrap_or(false);

            if is_terminal {
                let value = if self
                    .nodes
                    .get(&current_id)
                    .map(|n| n.is_terminal_success)
                    .unwrap_or(false)
                {
                    1.0
                } else {
                    0.0
                };
                self.backpropagate(current_id, value);
                continue;
            }

            // EXPAND: generate children from available moves
            let moves = root_state.available_moves();
            let priors = policy_fn.prior(root_state, &moves);
            let new_children = self.expand(current_id, root_state, moves, priors);

            // EVALUATE: get value for the first new child (or current if no expansion)
            let eval_id = new_children.first().copied().unwrap_or(current_id);
            let l1 = self
                .nodes
                .get(&eval_id)
                .map(|n| n.l1_obstruction)
                .unwrap_or(0.0);
            let value = value_fn.estimate(root_state, l1);

            // BACKPROPAGATE
            self.backpropagate(eval_id, value);
        }

        self.best_move()
    }

    /// Return the best move from the root (highest visit count child).
    pub fn best_move(&self) -> Option<ReasoningMove> {
        let root = self.nodes.get(&self.root_id)?;
        let mut best_visits = 0;
        let mut best_move = None;

        for &child_id in &root.children {
            if let Some(child) = self.nodes.get(&child_id) {
                if child.visit_count > best_visits {
                    best_visits = child.visit_count;
                    best_move = child.parent_move.clone();
                }
            }
        }

        best_move
    }

    /// Total number of nodes in the tree.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Check if any terminal success node exists in the tree.
    pub fn has_solution(&self) -> bool {
        self.nodes.values().any(|n| n.is_terminal_success)
    }

    /// Get a reference to a node by ID.
    pub fn get_node(&self, id: &Uuid) -> Option<&ProofMCTSNode> {
        self.nodes.get(id)
    }

    /// Get the root node ID.
    pub fn root_id(&self) -> Uuid {
        self.root_id
    }

    /// Get mutable access to the obstruction map.
    pub fn obstruction_map_mut(&mut self) -> &mut ObstructionMap {
        &mut self.obstruction_map
    }

    /// Mark a node as terminal success.
    pub fn mark_success(&mut self, node_id: Uuid) {
        if let Some(node) = self.nodes.get_mut(&node_id) {
            node.is_terminal_success = true;
        }
    }

    /// Mark a node as terminal failure.
    pub fn mark_failure(&mut self, node_id: Uuid) {
        if let Some(node) = self.nodes.get_mut(&node_id) {
            node.is_terminal_failure = true;
        }
    }

    /// Set L1 obstruction for a node.
    pub fn set_l1(&mut self, node_id: Uuid, l1: f64) {
        if let Some(node) = self.nodes.get_mut(&node_id) {
            node.l1_obstruction = l1;
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::engine::reasoning::proof_state::{Goal, MathObject, MathObjectKind};
    use std::collections::BTreeMap;

    fn make_test_state() -> ProofState {
        ProofState {
            objects: vec![
                MathObject::new(MathObjectKind::Lattice).with_label("L1"),
                MathObject::new(MathObjectKind::Permutation).with_label("p1"),
                MathObject::new(MathObjectKind::Cluster).with_label("c1"),
                MathObject::new(MathObjectKind::Cluster).with_label("c2"),
            ],
            goals: vec![Goal::ComputeSign],
            metadata: BTreeMap::new(),
        }
    }

    #[test]
    fn test_l1_value_estimator() {
        let est = L1ValueEstimator;
        let state = ProofState::new();
        // L1=0 → value=1.0
        assert!((est.estimate(&state, 0.0) - 1.0).abs() < 1e-10);
        // L1=large → value≈0
        assert!(est.estimate(&state, 10.0) < 0.001);
    }

    #[test]
    fn test_uniform_policy_estimator() {
        let est = UniformPolicyEstimator;
        let state = ProofState::new();
        let moves = vec![
            ReasoningMove::VerifyGoal {
                goal: Goal::ComputeSign,
            },
            ReasoningMove::Decompose {
                object_label: "x".into(),
            },
            ReasoningMove::LlmProposal {
                prompt_hint: "test".into(),
            },
        ];
        let priors = est.prior(&state, &moves);
        assert_eq!(priors.len(), 3);
        // Sum should be ~1.0
        let total: f64 = priors.iter().sum();
        assert!((total - 1.0).abs() < 1e-10);
        // VerifyGoal should have highest prior (2x boost)
        assert!(priors[0] > priors[1]);
    }

    #[test]
    fn test_puct_score() {
        let node = ProofMCTSNode {
            id: Uuid::new_v4(),
            state_hash: "test".into(),
            parent_move: None,
            parent_id: None,
            children: Vec::new(),
            visit_count: 5,
            total_value: 3.0,
            prior_probability: 0.5,
            l1_obstruction: 0.0,
            blocked_moves: HashSet::new(),
            is_terminal_success: false,
            is_terminal_failure: false,
        };
        let q = node.q_value();
        assert!((q - 0.6).abs() < 1e-10); // 3.0 / 5.0

        let score = node.puct_score(100, 1.5);
        // Q + c * P * sqrt(N_parent) / (1 + N_child) = 0.6 + 1.5 * 0.5 * 10 / 6
        let expected = 0.6 + 1.5 * 0.5 * 10.0 / 6.0;
        assert!((score - expected).abs() < 1e-10);
    }

    #[test]
    fn test_tree_creation() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let tree = ProofMCTSTree::new(&state, map);

        assert_eq!(tree.node_count(), 1);
        assert!(!tree.has_solution());
    }

    #[test]
    fn test_expand_creates_children() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        let moves = state.available_moves();
        let n_moves = moves.len();
        let priors = vec![1.0 / n_moves as f64; n_moves];

        let children = tree.expand(root_id, &state, moves, priors);
        assert!(!children.is_empty());
        assert!(tree.node_count() > 1);

        // Root should have children
        let root = tree.get_node(&root_id).unwrap();
        assert_eq!(root.children.len(), children.len());
    }

    #[test]
    fn test_expand_filters_blocked_moves() {
        let state = make_test_state();
        let mut map = ObstructionMap::new();
        // Block all merge moves
        map.add_rule(
            crate::omega_engine::omega_engine_obstruction_map::ObstructionRule {
                id: "block_merge".into(),
                motif_signature: "test".into(),
                state_pattern: crate::omega_engine::omega_engine_obstruction_map::StatePattern::Any,
                blocked_moves: vec![
                    crate::omega_engine::omega_engine_obstruction_map::MovePattern::BlockMerge,
                ],
                strength: 1.0,
                half_life_generations: 100,
                created_at_generation: 0,
                last_activated: 0,
                activation_count: 0,
            },
        );

        let mut tree = ProofMCTSTree::new(&state, map);
        let root_id = tree.root_id();
        let moves = state.available_moves();
        let n_moves = moves.len();
        let priors = vec![1.0 / n_moves as f64; n_moves];

        let children = tree.expand(root_id, &state, moves, priors);

        // Merge moves should be filtered out
        for &child_id in &children {
            let child = tree.get_node(&child_id).unwrap();
            if let Some(ref mv) = child.parent_move {
                assert!(
                    !matches!(mv, ReasoningMove::MergeCluster { .. }),
                    "merge moves should be blocked"
                );
            }
        }
    }

    #[test]
    fn test_backpropagate() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        let moves = vec![ReasoningMove::LlmProposal {
            prompt_hint: "test".into(),
        }];
        let priors = vec![1.0];
        let children = tree.expand(root_id, &state, moves, priors);
        assert!(!children.is_empty());

        let child_id = children[0];
        tree.backpropagate(child_id, 0.8);

        // Child should have 1 visit with value 0.8
        let child = tree.get_node(&child_id).unwrap();
        assert_eq!(child.visit_count, 1);
        assert!((child.total_value - 0.8).abs() < 1e-10);

        // Root should also have 1 visit with value 0.8
        let root = tree.get_node(&root_id).unwrap();
        assert_eq!(root.visit_count, 1);
        assert!((root.total_value - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_select_child_puct() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        let moves = vec![
            ReasoningMove::LlmProposal {
                prompt_hint: "a".into(),
            },
            ReasoningMove::LlmProposal {
                prompt_hint: "b".into(),
            },
        ];
        let priors = vec![0.8, 0.2];
        let children = tree.expand(root_id, &state, moves, priors);
        assert_eq!(children.len(), 2);

        // Before any visits, child with higher prior should be selected
        // (need at least 1 parent visit for PUCT to work)
        tree.nodes.get_mut(&root_id).unwrap().visit_count = 1;
        let selected = tree.select_child(root_id).unwrap();
        assert_eq!(selected, children[0]); // Higher prior
    }

    #[test]
    fn test_transposition_detection() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        let moves = vec![ReasoningMove::LlmProposal {
            prompt_hint: "test".into(),
        }];
        let priors = vec![1.0];

        // First expansion creates a new node
        let children1 = tree.expand(root_id, &state, moves.clone(), priors.clone());
        assert_eq!(children1.len(), 1);
        let count_after_first = tree.node_count();

        // Second expansion with same move should detect transposition
        let children2 = tree.expand(root_id, &state, moves, priors);
        assert_eq!(children2.len(), 0); // No new nodes created
        assert_eq!(tree.node_count(), count_after_first);
    }

    #[test]
    fn test_search_returns_move() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let value_fn = L1ValueEstimator;
        let policy_fn = UniformPolicyEstimator;

        let result = tree.search(&state, 10, &value_fn, &policy_fn);
        assert!(result.is_some());
    }

    #[test]
    fn test_terminal_success() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        tree.mark_success(root_id);
        assert!(tree.has_solution());
    }

    #[test]
    fn test_best_move_by_visit_count() {
        let state = make_test_state();
        let map = ObstructionMap::new();
        let mut tree = ProofMCTSTree::new(&state, map);

        let root_id = tree.root_id();
        let moves = vec![
            ReasoningMove::LlmProposal {
                prompt_hint: "a".into(),
            },
            ReasoningMove::LlmProposal {
                prompt_hint: "b".into(),
            },
        ];
        let priors = vec![0.5, 0.5];
        let children = tree.expand(root_id, &state, moves, priors);

        // Give child B more visits
        tree.backpropagate(children[0], 0.5);
        tree.backpropagate(children[1], 0.3);
        tree.backpropagate(children[1], 0.4);
        tree.backpropagate(children[1], 0.6);

        let best = tree.best_move().unwrap();
        // Child B has 3 visits vs child A's 1 visit
        assert_eq!(
            best,
            ReasoningMove::LlmProposal {
                prompt_hint: "b".into()
            }
        );
    }
}
