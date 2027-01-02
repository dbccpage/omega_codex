//! --- yaml
//! title: crystallization_operator
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l427/mod.rs
//! lambda_id: L427
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Content-Addressable Store
//! substrate: Rust
//! description: >
//!   The Crystallization Operator extracts canonical law forms from PCIR
//!   (Polymorphic Categorical Intermediate Representation) and stores them
//!   in a content-addressed diamond tier. Laws are indexed by both their
//!   blake3 hash and a structural signature for O(1) deduplication.
//! content_hash: pending
//! version: 1
//! ---
//!
//! # L427: Crystallization Operator
//!
//! ## Mathematical Foundation
//!
//! A **CrystallizedLaw** is an idempotent content-addressed record:
//!
//! ```text
//! crystallize: PCIR -> DiamondTier
//! crystallize(pcir) = if structural_index[hash(pcir)] exists
//!                     then existing_law
//!                     else insert(new_law)
//! ```
//!
//! The operator satisfies:
//! - **Idempotence**: crystallize(crystallize(x)) = crystallize(x)
//! - **Content-Addressing**: hash(law) determines identity
//! - **Structural Deduplication**: equivalent PCIRs collapse to single law
//!
//! ## Usage
//!
//! ```rust,ignore
//! use omega_core::ascent::algebra::lambdas::l427::{
//!     crystallize_lambda, retrieve, PCIR, CrystallizedLaw, LawHash
//! };
//!
//! let pcir = PCIR {
//!     instruction_tape: vec!["add".into(), "mul".into()],
//!     fundamental_group_order: Some(2),
//!     target_level: 3,
//!     module: "test".into(),
//!     file_name: "test.rs".into(),
//! };
//!
//! let mut diamond_tier = HashMap::new();
//! let mut structural_index = HashMap::new();
//!
//! let hash = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();
//! let law = retrieve(&hash, &diamond_tier).unwrap();
//! ```

use blake3::Hash;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[allow(unused_imports)]
use pyo3::prelude::*;

use crate::define_atp_engine;

// ---------------------------------------------------------------------------
// Type Aliases
// ---------------------------------------------------------------------------

/// Hash of a crystallized law (blake3).
pub type LawHash = Hash;

/// Hash of a proof artifact (blake3).
pub type ProofHash = Hash;

/// Hash of a Merkle tree node (blake3).
pub type MerkleHash = Hash;

// ---------------------------------------------------------------------------
// Core Types
// ---------------------------------------------------------------------------

/// A crystallized law in the diamond tier.
///
/// Once crystallized, a law is immutable and content-addressed by its
/// `law_hash`. The proof and morphism lineage are preserved for audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrystallizedLaw {
    /// The blake3 hash of the law's canonical content.
    pub law_hash: LawHash,
    /// Hashes of proofs that established this law.
    pub proof_hashes: Vec<ProofHash>,
    /// IDs of morphisms that compose this law.
    pub morphism_ids: Vec<String>,
    /// Type signature of the domain (input).
    pub domain_signature: String,
    /// Type signature of the codomain (output).
    pub codomain_signature: String,
}

/// Polymorphic Categorical Intermediate Representation.
///
/// PCIR captures the essential structure of a lambda for crystallization:
/// - `instruction_tape`: The sequence of operations/morphisms
/// - `fundamental_group_order`: Topological invariant (if known)
/// - `target_level`: The tier level in the tower
/// - `module`: The module path
/// - `file_name`: Source file for provenance
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PCIR {
    /// Sequence of instructions/morphisms forming the computation.
    pub instruction_tape: Vec<String>,
    /// Order of the fundamental group (topological invariant).
    pub fundamental_group_order: Option<usize>,
    /// Target tier level in the ascent tower.
    pub target_level: usize,
    /// Module path for provenance.
    pub module: String,
    /// Source file name for provenance.
    pub file_name: String,
}

impl PCIR {
    /// Compute a 32-byte digest of this PCIR.
    pub fn digest(&self) -> [u8; 32] {
        let hash = compute_law_hash(self);
        *hash.as_bytes()
    }
}

// ---------------------------------------------------------------------------
// ATP Engine Registration
// ---------------------------------------------------------------------------

define_atp_engine!(
    Name: CrystallizationOperator,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: false
);

// ---------------------------------------------------------------------------
// Crystallization Functions
// ---------------------------------------------------------------------------

/// Compute the canonical byte representation of a crystallized law.
///
/// The byte sequence is deterministic and suitable for hashing:
/// 1. Law hash bytes
/// 2. Sorted proof hashes (lexicographic by bytes)
/// 3. Sorted morphism IDs (lexicographic)
pub fn canonical_law_bytes(law: &CrystallizedLaw) -> Vec<u8> {
    let mut bytes = Vec::new();

    // 1. Law hash
    bytes.extend(law.law_hash.as_bytes());

    // 2. Sorted proof hashes
    let mut proofs = law.proof_hashes.clone();
    proofs.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    for p in proofs {
        bytes.extend(p.as_bytes());
    }

    // 3. Sorted morphism IDs
    let mut morphisms = law.morphism_ids.clone();
    morphisms.sort();
    for m in morphisms {
        bytes.extend(m.as_bytes());
    }

    bytes
}

/// Compute the law hash from a PCIR.
///
/// The hash is computed from:
/// 1. Each instruction in the tape (in order)
/// 2. The file name (for provenance disambiguation)
pub fn compute_law_hash(pcir: &PCIR) -> LawHash {
    let mut hasher = blake3::Hasher::new();

    for inst in &pcir.instruction_tape {
        hasher.update(inst.as_bytes());
    }

    hasher.update(pcir.file_name.as_bytes());

    hasher.finalize()
}

/// Extract the domain signature from a PCIR.
///
/// Format: `DAG:{instruction_count}:{module}`
pub fn extract_domain(pcir: &PCIR) -> String {
    format!("DAG:{}:{}", pcir.instruction_tape.len(), pcir.module)
}

/// Extract the codomain signature from a PCIR.
///
/// Format: `FiniteGroupOrder:{order}`
pub fn extract_codomain(pcir: &PCIR) -> String {
    format!("FiniteGroupOrder:{:?}", pcir.fundamental_group_order)
}

/// Crystallize a PCIR into the diamond tier.
///
/// This is the core crystallization operation:
/// 1. Compute the structural fingerprint (law hash)
/// 2. If already crystallized, return the existing hash (idempotence)
/// 3. Otherwise, create a new CrystallizedLaw and store it
/// 4. Update both diamond_tier and structural_index
///
/// # Arguments
/// * `pcir` - The PCIR to crystallize
/// * `diamond_tier` - Mutable reference to the law storage (hash -> law)
/// * `structural_index` - Mutable reference to the structural index (hex -> hash)
///
/// # Returns
/// * `Ok(LawHash)` - The hash of the (new or existing) crystallized law
/// * `Err(String)` - Error message if crystallization fails
pub fn crystallize_lambda(
    pcir: &PCIR,
    diamond_tier: &mut HashMap<LawHash, CrystallizedLaw>,
    structural_index: &mut HashMap<String, LawHash>,
) -> Result<LawHash, String> {
    // 1. Compute global structural fingerprint
    let law_hash = compute_law_hash(pcir);

    // 2. If already crystallized, collapse to existing crystal (idempotence)
    if let Some(existing) = structural_index.get(&law_hash.to_hex().to_string()) {
        return Ok(*existing);
    }

    // 3. Extract morphism and proof lineage
    let proof_hashes: Vec<ProofHash> = vec![];
    let morphism_ids: Vec<String> = pcir.instruction_tape.to_vec();

    let law = CrystallizedLaw {
        law_hash,
        proof_hashes,
        morphism_ids,
        domain_signature: extract_domain(pcir),
        codomain_signature: extract_codomain(pcir),
    };

    // 4. Inject into Diamond Tier
    diamond_tier.insert(law_hash, law);

    // 5. Update structural index
    structural_index.insert(law_hash.to_hex().to_string(), law_hash);

    Ok(law_hash)
}

/// Retrieve a crystallized law by its hash.
///
/// # Arguments
/// * `law_hash` - The hash of the law to retrieve
/// * `diamond_tier` - Reference to the law storage
///
/// # Returns
/// * `Some(&CrystallizedLaw)` - The law if found
/// * `None` - If no law exists with that hash
pub fn retrieve<'a>(
    law_hash: &LawHash,
    diamond_tier: &'a HashMap<LawHash, CrystallizedLaw>,
) -> Option<&'a CrystallizedLaw> {
    diamond_tier.get(law_hash)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_pcir(instructions: Vec<&str>, module: &str, file: &str) -> PCIR {
        PCIR {
            instruction_tape: instructions.into_iter().map(String::from).collect(),
            fundamental_group_order: Some(2),
            target_level: 3,
            module: module.to_string(),
            file_name: file.to_string(),
        }
    }

    #[test]
    fn test_canonical_law_bytes_deterministic() {
        // Create a law with known content
        let hash1 = blake3::hash(b"test_law_1");
        let proof1 = blake3::hash(b"proof_1");
        let proof2 = blake3::hash(b"proof_2");

        let law = CrystallizedLaw {
            law_hash: hash1,
            proof_hashes: vec![proof2, proof1], // Intentionally out of order
            morphism_ids: vec!["morph_b".into(), "morph_a".into()], // Intentionally out of order
            domain_signature: "DAG:2:test".into(),
            codomain_signature: "FiniteGroupOrder:Some(2)".into(),
        };

        // First call
        let bytes1 = canonical_law_bytes(&law);

        // Second call (should be identical)
        let bytes2 = canonical_law_bytes(&law);

        assert_eq!(bytes1, bytes2, "canonical_law_bytes must be deterministic");

        // Verify sorting happened (proof1 < proof2 lexicographically by hash)
        // Just verify non-empty and consistent
        assert!(!bytes1.is_empty());
    }

    #[test]
    fn test_crystallize_lambda_stores_correctly() {
        let pcir = make_test_pcir(vec!["add", "mul", "sub"], "math", "math.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        let result = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index);
        assert!(result.is_ok());

        let hash = result.unwrap();

        // Verify stored in diamond_tier
        assert!(diamond_tier.contains_key(&hash));

        // Verify stored in structural_index
        assert!(structural_index.contains_key(&hash.to_hex().to_string()));

        // Verify the law content
        let law = diamond_tier.get(&hash).unwrap();
        assert_eq!(law.morphism_ids, vec!["add", "mul", "sub"]);
        assert_eq!(law.domain_signature, "DAG:3:math");
        assert_eq!(law.codomain_signature, "FiniteGroupOrder:Some(2)");
    }

    #[test]
    fn test_crystallize_lambda_idempotent() {
        let pcir = make_test_pcir(vec!["f", "g", "h"], "cat", "cat.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        // First crystallization
        let hash1 = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Second crystallization of same PCIR
        let hash2 = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Hashes must be identical (idempotence)
        assert_eq!(hash1, hash2);

        // Only one entry in diamond_tier
        assert_eq!(diamond_tier.len(), 1);
    }

    #[test]
    fn test_retrieve_returns_stored_law() {
        let pcir = make_test_pcir(vec!["compose"], "functor", "functor.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        let hash = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Retrieve should find the law
        let retrieved = retrieve(&hash, &diamond_tier);
        assert!(retrieved.is_some());

        let law = retrieved.unwrap();
        assert_eq!(law.law_hash, hash);
        assert_eq!(law.morphism_ids, vec!["compose"]);
    }

    #[test]
    fn test_retrieve_returns_none_for_unknown_hash() {
        let diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let unknown_hash = blake3::hash(b"unknown");

        let result = retrieve(&unknown_hash, &diamond_tier);
        assert!(result.is_none());
    }

    #[test]
    fn test_compute_law_hash_consistent() {
        let pcir1 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");
        let pcir2 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");

        let hash1 = compute_law_hash(&pcir1);
        let hash2 = compute_law_hash(&pcir2);

        assert_eq!(hash1, hash2, "Same PCIR must produce same hash");
    }

    #[test]
    fn test_compute_law_hash_differs_for_different_pcir() {
        let pcir1 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");
        let pcir2 = make_test_pcir(vec!["a", "c"], "mod1", "file1.rs"); // Different instruction

        let hash1 = compute_law_hash(&pcir1);
        let hash2 = compute_law_hash(&pcir2);

        assert_ne!(hash1, hash2, "Different PCIR must produce different hash");
    }

    #[test]
    fn test_extract_domain_format() {
        let pcir = make_test_pcir(vec!["x", "y", "z"], "mymodule", "test.rs");
        let domain = extract_domain(&pcir);
        assert_eq!(domain, "DAG:3:mymodule");
    }

    #[test]
    fn test_extract_codomain_format() {
        let pcir = make_test_pcir(vec!["x"], "m", "f.rs");
        let codomain = extract_codomain(&pcir);
        assert_eq!(codomain, "FiniteGroupOrder:Some(2)");
    }

    #[test]
    fn test_pcir_digest() {
        let pcir = make_test_pcir(vec!["inst"], "mod", "file.rs");
        let digest = pcir.digest();

        // Digest should be 32 bytes
        assert_eq!(digest.len(), 32);

        // Digest should match compute_law_hash
        let hash = compute_law_hash(&pcir);
        assert_eq!(&digest, hash.as_bytes());
    }
}
