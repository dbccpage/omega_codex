//! --- yaml
//! title: merkle_digest_operator
//! lambda_id: L428
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l428/mod.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: "Cryptographic Hash Tree (Blake3 → Merkle DAG)"
//! substrate: Rust
//! content_hash: pending
//! version: 1
//! ---
//!
//! # Merkle Digest Operator (L428)
//!
//! Extracted from `auto_p_db/autopdb.rs` to provide a standalone Merkle tree
//! construction operator for the Tower.
//!
//! ## Mathematical Structure
//!
//! A Merkle tree is a functor `M: List(Hash) → Hash` satisfying:
//!   - `M([])` = hash("EMPTY_AUTOPDB")  (terminal object)
//!   - `M([h])` = h  (identity on singletons)
//!   - `M([h₁, h₂, ...])` = recursive binary tree hashing
//!
//! The odd-leaf duplication rule ensures balanced trees: when |leaves| is odd,
//! the last leaf is duplicated before pairing.
//!
//! ## Categorical Properties
//!
//! - **Associativity up to hash collision**: Under cryptographic hash assumptions,
//!   different tree structures on the same leaves produce distinct roots (no accidental commutativity).
//! - **Determinism**: Same leaves → same root (functoriality).
//! - **Inclusion proof**: Path from leaf to root is a morphism in the category of proofs.

use blake3::Hash;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

use crate::define_atp_engine;

define_atp_engine!(
    Name: MerkleDigestOperator,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// Type Aliases
// ---------------------------------------------------------------------------

/// Blake3 hash used as Merkle tree node digests.
pub type MerkleHash = Hash;

// ---------------------------------------------------------------------------
// MerkleNode
// ---------------------------------------------------------------------------

/// A node in the Merkle tree.
///
/// Interior nodes have `left` and `right` children; leaf nodes have both as `None`.
/// The `hash` field contains the Blake3 digest of the node's content.
#[derive(Clone, Serialize, Deserialize)]
pub struct MerkleNode {
    /// The Blake3 hash of this node's content.
    pub hash: MerkleHash,
    /// Left child (None for leaf nodes).
    pub left: Option<Box<MerkleNode>>,
    /// Right child (None for leaf nodes).
    pub right: Option<Box<MerkleNode>>,
}

impl std::fmt::Debug for MerkleNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MerkleNode")
            .field("hash", &self.hash.to_hex())
            .field("left", &self.left.as_ref().map(|_| "..."))
            .field("right", &self.right.as_ref().map(|_| "..."))
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Core Function: build_merkle_tree
// ---------------------------------------------------------------------------

/// Build a Merkle tree from a list of leaf hashes, returning the root hash.
///
/// ## Algorithm
///
/// 1. If `leaves` is empty, return `hash(b"EMPTY_AUTOPDB")` as sentinel.
/// 2. If `leaves` has one element, return that element (identity).
/// 3. Otherwise, pair adjacent leaves and hash concatenated bytes.
/// 4. For odd-length lists, duplicate the last leaf before pairing.
/// 5. Recurse until a single root hash remains.
///
/// ## Complexity
///
/// - Time: O(n) hashing operations
/// - Space: O(n) for intermediate level storage
///
/// ## Example
///
/// ```ignore
/// let leaves = vec![blake3::hash(b"a"), blake3::hash(b"b")];
/// let root = build_merkle_tree(leaves);
/// ```
pub fn build_merkle_tree(mut leaves: Vec<MerkleHash>) -> MerkleHash {
    if leaves.is_empty() {
        return blake3::hash(b"EMPTY_AUTOPDB");
    }

    while leaves.len() > 1 {
        let mut next_level = Vec::new();

        for pair in leaves.chunks(2) {
            let combined = if pair.len() == 2 {
                [pair[0].as_bytes().as_slice(), pair[1].as_bytes().as_slice()].concat()
            } else {
                // Odd number of leaves: duplicate the last one
                [pair[0].as_bytes().as_slice(), pair[0].as_bytes().as_slice()].concat()
            };

            next_level.push(blake3::hash(&combined));
        }

        leaves = next_level;
    }

    leaves[0]
}

// ---------------------------------------------------------------------------
// PyO3 Bridge
// ---------------------------------------------------------------------------

/// Compute a Merkle root from hex-encoded leaf hashes (Python bridge).
///
/// # Arguments
///
/// * `leaf_hexes` - A list of 64-character hex strings (Blake3 hashes).
///
/// # Returns
///
/// The Merkle root as a 64-character hex string.
///
/// # Errors
///
/// Returns `PyValueError` if any input string is not a valid 64-char hex hash.
#[pyfunction]
pub fn py_build_merkle_tree(leaf_hexes: Vec<String>) -> PyResult<String> {
    let mut leaves = Vec::with_capacity(leaf_hexes.len());

    for (i, hex) in leaf_hexes.iter().enumerate() {
        if hex.len() != 64 {
            return Err(pyo3::exceptions::PyValueError::new_err(format!(
                "Leaf {} has invalid length {} (expected 64 hex chars)",
                i,
                hex.len()
            )));
        }

        let mut bytes = [0u8; 32];
        for (j, chunk) in hex.as_bytes().chunks(2).enumerate() {
            let high = hex_digit(chunk[0]).ok_or_else(|| {
                pyo3::exceptions::PyValueError::new_err(format!(
                    "Invalid hex digit in leaf {}: {:?}",
                    i, chunk[0] as char
                ))
            })?;
            let low = hex_digit(chunk[1]).ok_or_else(|| {
                pyo3::exceptions::PyValueError::new_err(format!(
                    "Invalid hex digit in leaf {}: {:?}",
                    i, chunk[1] as char
                ))
            })?;
            bytes[j] = (high << 4) | low;
        }

        // Blake3 Hash can be constructed from 32 bytes
        leaves.push(blake3::Hash::from_bytes(bytes));
    }

    let root = build_merkle_tree(leaves);
    Ok(root.to_hex().to_string())
}

/// Convert a hex ASCII digit to its numeric value.
fn hex_digit(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_leaves() {
        // Empty list returns the sentinel hash
        let root = build_merkle_tree(vec![]);
        let expected = blake3::hash(b"EMPTY_AUTOPDB");
        assert_eq!(root, expected);
    }

    #[test]
    fn test_single_leaf() {
        // Single leaf returns that leaf unchanged
        let leaf = blake3::hash(b"single_leaf_data");
        let root = build_merkle_tree(vec![leaf]);
        assert_eq!(root, leaf);
    }

    #[test]
    fn test_two_leaves() {
        // Two leaves: root = hash(leaf0 || leaf1)
        let leaf0 = blake3::hash(b"leaf_zero");
        let leaf1 = blake3::hash(b"leaf_one");

        let root = build_merkle_tree(vec![leaf0, leaf1]);

        let expected_combined = [leaf0.as_bytes().as_slice(), leaf1.as_bytes().as_slice()].concat();
        let expected = blake3::hash(&expected_combined);

        assert_eq!(root, expected);
    }

    #[test]
    fn test_odd_leaves() {
        // Three leaves: last leaf is duplicated
        // Tree structure:
        //           root
        //          /    \
        //    hash(0,1)  hash(2,2)
        //      / \        / \
        //     0   1      2   2 (dup)

        let leaf0 = blake3::hash(b"leaf_0");
        let leaf1 = blake3::hash(b"leaf_1");
        let leaf2 = blake3::hash(b"leaf_2");

        let root = build_merkle_tree(vec![leaf0, leaf1, leaf2]);

        // Manually compute expected root
        let pair_01 = [leaf0.as_bytes().as_slice(), leaf1.as_bytes().as_slice()].concat();
        let hash_01 = blake3::hash(&pair_01);

        let pair_22 = [leaf2.as_bytes().as_slice(), leaf2.as_bytes().as_slice()].concat();
        let hash_22 = blake3::hash(&pair_22);

        let final_pair = [hash_01.as_bytes().as_slice(), hash_22.as_bytes().as_slice()].concat();
        let expected = blake3::hash(&final_pair);

        assert_eq!(root, expected);
    }

    #[test]
    fn test_four_leaves() {
        // Four leaves: balanced tree
        let leaves: Vec<_> = (0..4)
            .map(|i| blake3::hash(format!("leaf_{}", i).as_bytes()))
            .collect();

        let root = build_merkle_tree(leaves.clone());

        // Level 1
        let h01 = blake3::hash(
            &[
                leaves[0].as_bytes().as_slice(),
                leaves[1].as_bytes().as_slice(),
            ]
            .concat(),
        );
        let h23 = blake3::hash(
            &[
                leaves[2].as_bytes().as_slice(),
                leaves[3].as_bytes().as_slice(),
            ]
            .concat(),
        );

        // Level 2 (root)
        let expected =
            blake3::hash(&[h01.as_bytes().as_slice(), h23.as_bytes().as_slice()].concat());

        assert_eq!(root, expected);
    }

    #[test]
    fn test_determinism() {
        // Same leaves always produce the same root
        let leaves1: Vec<_> = (0..5)
            .map(|i| blake3::hash(format!("det_{}", i).as_bytes()))
            .collect();
        let leaves2 = leaves1.clone();

        let root1 = build_merkle_tree(leaves1);
        let root2 = build_merkle_tree(leaves2);

        assert_eq!(root1, root2);
    }

    #[test]
    fn test_order_sensitivity() {
        // Different order produces different root (non-commutative)
        let leaf0 = blake3::hash(b"alpha");
        let leaf1 = blake3::hash(b"beta");

        let root_ab = build_merkle_tree(vec![leaf0, leaf1]);
        let root_ba = build_merkle_tree(vec![leaf1, leaf0]);

        assert_ne!(root_ab, root_ba);
    }
}
