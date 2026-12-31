//! --- yaml
//! title: Theorem Template
//! file_name: theorem_template.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L141 — Theorem Template Generator
//!
//! **Operator:** Generates a theorem-proof-example triple from a
//! mathematical statement template.
//!
//! ```text
//! generate: TheoremSpec → TheoremBundle
//! ```

use serde::{Deserialize, Serialize};

/// Specification for a theorem to generate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremSpec {
    pub name: String,
    pub domain: String,
    pub variables: Vec<String>,
    pub hypothesis: String,
    pub conclusion: String,
}

/// A generated theorem-proof-example bundle.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremBundle {
    pub statement: String,
    pub proof_sketch: String,
    pub example: String,
    pub counterexample_hint: Option<String>,
}

/// Generate a theorem bundle from a specification.
pub fn generate_theorem(spec: &TheoremSpec) -> TheoremBundle {
    let vars = spec.variables.join(", ");
    let statement = format!(
        "Theorem ({}). For all {} in {}, if {} then {}.",
        spec.name, vars, spec.domain, spec.hypothesis, spec.conclusion
    );

    let proof_sketch = format!(
        "Proof. Let {} be arbitrary elements of {}. Assume {}. [HOLE: main argument]. Therefore {}. □",
        vars, spec.domain, spec.hypothesis, spec.conclusion
    );

    let example = format!(
        "Example. Take {} from {}. Verify {} directly.",
        spec.variables.first().unwrap_or(&"x".into()),
        spec.domain,
        spec.conclusion
    );

    TheoremBundle {
        statement,
        proof_sketch,
        example,
        counterexample_hint: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generates_nonempty() {
        let spec = TheoremSpec {
            name: "Cauchy-Schwarz".into(),
            domain: "ℝⁿ".into(),
            variables: vec!["u".into(), "v".into()],
            hypothesis: "u, v ∈ ℝⁿ".into(),
            conclusion: "|⟨u,v⟩| ≤ ‖u‖·‖v‖".into(),
        };
        let bundle = generate_theorem(&spec);
        assert!(!bundle.statement.is_empty());
        assert!(bundle.proof_sketch.contains("HOLE"));
    }
}
