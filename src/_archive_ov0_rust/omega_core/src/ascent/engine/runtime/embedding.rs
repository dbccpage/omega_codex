//! # Embedding Engine — Vector Embedding Generator (Runtime/Service)
//!
//! Relocated from `ascent/algebra/lambdas/l040/embedding.rs` by audit 2026-03-16.
//! This is a Runtime/Service, NOT a mathematical Lambda:
//! - Generates deterministic vector embeddings via hash-seeded PRNG
//! - Does not implement a mathematical operator primitive
//! - Cannot compose via f ∘ g with other lambdas
//!
//! Rust replacement for `application/services/embedding.py`.
//!
//! Generates deterministic vector embeddings for text content.
//! Uses seeded hash-based pseudo-random generation for reproducibility.
//!
//! ## Design Notes
//!
//! The Python version used `random.seed(text)` with `random.gauss(0, 1)`.
//! The Rust version uses a deterministic hash-seeded PRNG for identical
//! reproducibility guarantees with better performance.

use serde::{Deserialize, Serialize};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

// ============================================================================
// Configuration — source of truth is config.yaml → models.embedding_service
// ============================================================================

/// Fallback embedding dimensions if config is unavailable.
/// Canonical value lives in: courage/infrastructure/config.yaml
///   models.embedding_service.default_dimensions
pub const FALLBACK_DIMENSIONS: usize = 1536;

/// Fallback model identifier if config is unavailable.
/// Canonical value lives in: courage/infrastructure/config.yaml
///   models.embedding_service.default_model
pub const FALLBACK_MODEL: &str = "text-embedding-3-small";

// ============================================================================
// Types
// ============================================================================

/// Request for embedding generation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddingRequest {
    /// The text to embed.
    pub text: String,
    /// Number of dimensions (default: 1536).
    pub dimensions: Option<usize>,
}

/// Result of embedding generation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddingResult {
    /// The embedding vector.
    pub embedding: Vec<f64>,
    /// Dimensions of the embedding.
    pub dimensions: usize,
    /// Model used for generation.
    pub model: String,
    /// Token count (approximate).
    pub token_count: usize,
}

/// Error during embedding generation.
#[derive(Debug, Clone)]
pub enum EmbeddingError {
    EmptyText,
    InvalidDimensions(usize),
}

impl std::fmt::Display for EmbeddingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyText => write!(f, "Empty text content"),
            Self::InvalidDimensions(d) => write!(f, "Invalid dimensions: {}", d),
        }
    }
}

impl std::error::Error for EmbeddingError {}

// ============================================================================
// Embedding Engine
// ============================================================================

/// Generates deterministic vector embeddings for text content.
///
/// Uses hash-seeded pseudo-random generation for reproducibility.
/// The same text always produces the same embedding vector.
pub struct EmbeddingEngine {
    dimensions: usize,
    model: String,
}

impl EmbeddingEngine {
    pub fn new(dimensions: usize, model: String) -> Self {
        Self { dimensions, model }
    }

    /// Generate an embedding for the given text.
    pub fn embed(&self, text: &str) -> Result<EmbeddingResult, EmbeddingError> {
        if text.is_empty() {
            return Err(EmbeddingError::EmptyText);
        }

        let embedding = self.generate_deterministic_embedding(text);
        let token_count = text.split_whitespace().count();

        Ok(EmbeddingResult {
            embedding,
            dimensions: self.dimensions,
            model: self.model.clone(),
            token_count,
        })
    }

    /// Generate an embedding from a request.
    pub fn embed_request(
        &self,
        request: &EmbeddingRequest,
    ) -> Result<EmbeddingResult, EmbeddingError> {
        let dims = request.dimensions.unwrap_or(self.dimensions);
        if dims == 0 {
            return Err(EmbeddingError::InvalidDimensions(dims));
        }

        if request.text.is_empty() {
            return Err(EmbeddingError::EmptyText);
        }

        let engine = if dims != self.dimensions {
            EmbeddingEngine::new(dims, self.model.clone())
        } else {
            EmbeddingEngine::new(self.dimensions, self.model.clone())
        };

        engine.embed(&request.text)
    }

    /// Generate a deterministic pseudo-random embedding vector.
    ///
    /// Uses a hash of the text as seed, then generates Gaussian-distributed
    /// values via the Box-Muller transform for each dimension.
    fn generate_deterministic_embedding(&self, text: &str) -> Vec<f64> {
        // Seed from text hash
        let mut hasher = DefaultHasher::new();
        text.hash(&mut hasher);
        let seed = hasher.finish();

        // Simple LCG-based PRNG seeded deterministically
        let mut state = seed;
        let mut values = Vec::with_capacity(self.dimensions);

        for _ in 0..self.dimensions {
            // Box-Muller transform for Gaussian distribution
            let u1 = lcg_uniform(&mut state);
            let u2 = lcg_uniform(&mut state);

            // Avoid log(0)
            let u1 = if u1 < 1e-10 { 1e-10 } else { u1 };

            let z0 = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
            values.push(z0);
        }

        // Normalize to unit vector
        let norm: f64 = values.iter().map(|v| v * v).sum::<f64>().sqrt();
        if norm > 0.0 {
            for v in &mut values {
                *v /= norm;
            }
        }

        values
    }

    /// Compute cosine similarity between two embeddings.
    pub fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
        if a.len() != b.len() || a.is_empty() {
            return 0.0;
        }

        let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
        let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();

        if norm_a == 0.0 || norm_b == 0.0 {
            return 0.0;
        }

        dot / (norm_a * norm_b)
    }
}

impl Default for EmbeddingEngine {
    fn default() -> Self {
        Self::new(FALLBACK_DIMENSIONS, FALLBACK_MODEL.to_string())
    }
}

/// Linear congruential generator producing uniform [0, 1) values.
fn lcg_uniform(state: &mut u64) -> f64 {
    // LCG constants from Knuth's MMIX
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*state >> 11) as f64 / (1u64 << 53) as f64
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_embed_basic() {
        let engine = EmbeddingEngine::default();
        let result = engine.embed("hello world").unwrap();
        assert_eq!(result.dimensions, FALLBACK_DIMENSIONS);
        assert_eq!(result.embedding.len(), FALLBACK_DIMENSIONS);
        assert_eq!(result.token_count, 2);
    }

    #[test]
    fn test_embed_deterministic() {
        let engine = EmbeddingEngine::default();
        let r1 = engine.embed("test text").unwrap();
        let r2 = engine.embed("test text").unwrap();
        assert_eq!(
            r1.embedding, r2.embedding,
            "Same text must produce same embedding"
        );
    }

    #[test]
    fn test_embed_different_texts_differ() {
        let engine = EmbeddingEngine::default();
        let r1 = engine.embed("hello").unwrap();
        let r2 = engine.embed("goodbye").unwrap();
        assert_ne!(r1.embedding, r2.embedding, "Different texts must differ");
    }

    #[test]
    fn test_embed_empty_text() {
        let engine = EmbeddingEngine::default();
        assert!(engine.embed("").is_err());
    }

    #[test]
    fn test_embed_unit_vector() {
        let engine = EmbeddingEngine::default();
        let result = engine.embed("normalize me").unwrap();
        let norm: f64 = result.embedding.iter().map(|v| v * v).sum::<f64>().sqrt();
        assert!(
            (norm - 1.0).abs() < 1e-10,
            "Embedding should be unit vector, got norm={}",
            norm
        );
    }

    #[test]
    fn test_cosine_similarity_identical() {
        let engine = EmbeddingEngine::default();
        let r = engine.embed("test").unwrap();
        let sim = EmbeddingEngine::cosine_similarity(&r.embedding, &r.embedding);
        assert!((sim - 1.0).abs() < 1e-10, "Self-similarity should be 1.0");
    }

    #[test]
    fn test_cosine_similarity_different() {
        let engine = EmbeddingEngine::default();
        let r1 = engine.embed("quantum mechanics").unwrap();
        let r2 = engine.embed("chocolate cake recipe").unwrap();
        let sim = EmbeddingEngine::cosine_similarity(&r1.embedding, &r2.embedding);
        // Random embeddings should have near-zero cosine similarity in high dimensions
        assert!(
            sim.abs() < 0.3,
            "Unrelated texts should have low similarity: {}",
            sim
        );
    }

    #[test]
    fn test_custom_dimensions() {
        let engine = EmbeddingEngine::new(64, "custom-model".to_string());
        let result = engine.embed("small embedding").unwrap();
        assert_eq!(result.dimensions, 64);
        assert_eq!(result.embedding.len(), 64);
        assert_eq!(result.model, "custom-model");
    }

    #[test]
    fn test_embed_request() {
        let engine = EmbeddingEngine::default();
        let request = EmbeddingRequest {
            text: "hello".to_string(),
            dimensions: Some(256),
        };
        let result = engine.embed_request(&request).unwrap();
        assert_eq!(result.dimensions, 256);
        assert_eq!(result.embedding.len(), 256);
    }
}
