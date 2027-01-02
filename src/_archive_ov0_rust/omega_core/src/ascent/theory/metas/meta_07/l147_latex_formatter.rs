//! --- yaml
//! title: L147 Latex Formatter
//! file_name: l147_latex_formatter.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L147 — LaTeX Formatter (RU-TEXTBOOK)
//!
//! **Operator:** Formats mathematical abstract syntax arrays into rigorous LaTeX.
//!
//! ```text
//! format_latex: (MathAST) → String
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MathNode {
    Var(String),
    Num(f64),
    Add(Box<MathNode>, Box<MathNode>),
    Integral(Box<MathNode>, Box<MathNode>, Box<MathNode>),
}

pub fn format_latex(node: &MathNode) -> String {
    match node {
        MathNode::Var(v) => v.clone(),
        MathNode::Num(n) => n.to_string(),
        MathNode::Add(a, b) => format!("({} + {})", format_latex(a), format_latex(b)),
        MathNode::Integral(lower, upper, integrand) => {
            format!(
                "\\int_{{{}}}^{{{}}} {} \\, dx",
                format_latex(lower),
                format_latex(upper),
                format_latex(integrand)
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_latex_formatter() {
        let node = MathNode::Integral(
            Box::new(MathNode::Num(0.0)),
            Box::new(MathNode::Var("\\infty".into())),
            Box::new(MathNode::Var("e^{-x}".into())),
        );
        let tex = format_latex(&node);
        assert_eq!(tex, "\\int_{0}^{\\infty} e^{-x} \\, dx");
    }
}
