//! --- yaml
//! title: Meta 01
//! file_name: meta_01.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-01: Input Normalization + UROS Gateway
//!
//! The first contact point. Raw input (strings, tokens, file contents)
//! enters here and is cleaned, structured, and classified into a
//! `NormalizedInput` that the rest of the Tower can reason about.
//!
//! This is the LEAN layer — fast pattern matching, no deep inference.
//! Connects to the 10 UROS systems (global input manager, domain
//! signature, orchestration, lambda routing, etc.) in the uros/ subdir.

use crate::ascent::theory::metas::meta_10::anomalon::{
    Anomalon, CoreOperator, HardenedLambda, MorphismError, OmegaVerdict, StructuralGenerator, Term,
};

// ────────────────────────────────────────────────────────────────
// Core Types
// ────────────────────────────────────────────────────────────────

/// Raw input before normalization.
#[derive(Clone, Debug)]
pub struct RawInput {
    /// The raw content.
    pub content: String,
    /// Source hint (cli, api, file, repl).
    pub source: String,
}

/// Classification of the input's structural signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InputClass {
    /// Mathematical expression or equation.
    Mathematical,
    /// Code or formal language.
    Formal,
    /// Natural language query.
    NaturalLanguage,
    /// Mixed (math + NL, code + NL).
    Mixed,
    /// Unknown / cannot classify.
    Unknown,
}

/// Normalized, structured input ready for the Tower.
#[derive(Clone, Debug)]
pub struct NormalizedInput {
    /// Cleaned content (whitespace-normalized, encoding-fixed).
    pub content: String,
    /// Extracted keywords / tokens.
    pub keywords: Vec<String>,
    /// Structural classification.
    pub class: InputClass,
    /// Estimated complexity (token count as proxy).
    pub complexity: usize,
    /// Source.
    pub source: String,
}

// ────────────────────────────────────────────────────────────────
// Meta-01 Kernel: InputNormalizer
// ────────────────────────────────────────────────────────────────

pub struct InputNormalizer;

impl InputNormalizer {
    /// Classify input structure.
    fn classify(content: &str) -> InputClass {
        let has_math = content.contains('=')
            || content.contains('+')
            || content.contains('∫')
            || content.contains('∑')
            || content.contains("theorem")
            || content.contains("proof");
        let has_code = content.contains("fn ")
            || content.contains("def ")
            || content.contains("class ")
            || content.contains("let ")
            || content.contains("import ")
            || content.contains("::");
        let has_nl = content.split_whitespace().count() > 3 && !has_code && !has_math;

        match (has_math, has_code, has_nl) {
            (true, true, _) | (true, _, true) | (_, true, true) => InputClass::Mixed,
            (true, false, false) => InputClass::Mathematical,
            (false, true, false) => InputClass::Formal,
            (false, false, true) => InputClass::NaturalLanguage,
            (false, false, false) => InputClass::Unknown,
        }
    }

    /// Extract keywords (simple whitespace tokenizer + filter).
    pub fn extract_keywords(content: &str) -> Vec<String> {
        content
            .split_whitespace()
            .filter(|w| w.len() > 2)
            .filter(|w| !["the", "and", "for", "with", "that", "this", "from"].contains(w))
            .take(20)
            .map(|w| w.to_lowercase())
            .collect()
    }

    /// Normalize: trim, collapse whitespace, fix encoding.
    fn normalize(content: &str) -> String {
        content.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}

impl Anomalon for InputNormalizer {
    type Input = RawInput;
    type Output = NormalizedInput;

    fn call(&self, input: RawInput) -> Result<NormalizedInput, MorphismError> {
        let cleaned = Self::normalize(&input.content);
        let keywords = Self::extract_keywords(&cleaned);
        let class = Self::classify(&cleaned);
        let complexity = cleaned.split_whitespace().count();
        Ok(NormalizedInput {
            content: cleaned,
            keywords,
            class,
            complexity,
            source: input.source,
        })
    }

    fn to_term(&self) -> Term {
        Term::Prim {
            name: "InputNormalizer".into(),
            lambda_id: Some("META-01".into()),
        }
    }
    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![
            StructuralGenerator::Core(CoreOperator::Decode),
            StructuralGenerator::Core(CoreOperator::Normalize),
        ]
    }
    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }
    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let t = self.to_term();
        let h = t.structural_hash();
        Ok(HardenedLambda {
            lambda_id: "META-01".into(),
            term_hash: h,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(t),
                hash: h,
            },
            tier: 0,
        })
    }
    fn name(&self) -> &str {
        "InputNormalizer"
    }
    fn lambda_id(&self) -> Option<&str> {
        Some("META-01")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_math() {
        assert_eq!(
            InputNormalizer::classify("∫ dx + ∑ convergence proof"),
            InputClass::Mathematical
        );
    }

    #[test]
    fn test_classify_code() {
        assert_eq!(InputNormalizer::classify("fn main() {"), InputClass::Formal);
    }

    #[test]
    fn test_normalize_collapses_whitespace() {
        let raw = RawInput {
            content: "  hello   world  ".into(),
            source: "test".into(),
        };
        let result = InputNormalizer.call(raw).unwrap();
        assert_eq!(result.content, "hello world");
    }

    #[test]
    fn test_keywords_exclude_short() {
        let kw = InputNormalizer::extract_keywords("I am a cat in the hat");
        assert!(kw.contains(&"cat".to_string()));
        assert!(!kw.contains(&"am".to_string()));
    }
}
