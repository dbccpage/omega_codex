//! --- yaml
//! title: L149 Prerequisite Verifier
//! file_name: l149_prerequisite_verifier.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L149 — Prerequisites Verifier (RU-TEXTBOOK)
//!
//! **Operator:** Checks if a section's requisite concepts have been introduced.
//!
//! ```text
//! check_prerequisites: (Section, Glossary) → Vec<MissingConcept>
//! ```

use serde::{Deserialize, Serialize};
use std::collections::HashSet;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TextbookSection {
    pub id: String,
    pub introduces: Vec<String>,
    pub requires: Vec<String>,
}

pub fn check_prerequisites(sections: &[TextbookSection]) -> Vec<(String, String)> {
    let mut known = HashSet::new();
    let mut missing = Vec::new();

    {
        let mut __iter = (sections).into_iter();
        loop {
            match __iter.next() {
                Some(sec) => {
                    {
                        let mut __iter = (&sec.requires).into_iter();
                        loop {
                            match __iter.next() {
                                Some(req) => {
                                    if !known.contains(req) {
                                        missing.push((sec.id.clone(), req.clone()));
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    {
                        let mut __iter = (&sec.introduces).into_iter();
                        loop {
                            match __iter.next() {
                                Some(intro) => {
                                    known.insert(intro.clone());
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }
    missing
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prerequisites_check() {
        let sections = vec![
            TextbookSection {
                id: "Ch1".into(),
                introduces: vec!["Set".into()],
                requires: vec![],
            },
            TextbookSection {
                id: "Ch2".into(),
                introduces: vec!["Group".into()],
                requires: vec!["Set".into(), "BinaryOp".into()],
            },
        ];

        let missing = check_prerequisites(&sections);
        assert_eq!(missing.len(), 1);
        assert_eq!(missing[0], ("Ch2".into(), "BinaryOp".into()));
    }
}
