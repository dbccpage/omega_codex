//! --- yaml
//! title: L143 Glossary Builder
//! file_name: l143_glossary_builder.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L143 — Glossary Builder (RU-TEXTBOOK)
//!
//! **Operator:** Extracts mathematical terms and organizes them into a glossary.
//!
//! ```text
//! build_glossary: (Vec<TextbookSection>) → Glossary
//! ```

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TermEntry {
    pub term: String,
    pub definition: String,
    pub first_seen: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Glossary {
    pub entries: BTreeMap<String, TermEntry>,
}

pub fn build_glossary(extracts: &[(String, String, String)]) -> Glossary {
    let mut entries = BTreeMap::new();
    {
        let mut __iter = (extracts).into_iter();
        loop {
            match __iter.next() {
                Some((term, definition, location)) => {
                    // Simple insertion
                    entries.entry(term.to_lowercase()).or_insert(TermEntry {
                        term: term.clone(),
                        definition: definition.clone(),
                        first_seen: location.clone(),
                    });
                }
                None => break,
            }
        }
    }
    Glossary { entries }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_glossary_deduplication() {
        let items = vec![
            (
                "Group".into(),
                "A set with closure, assoc, id, inv".into(),
                "Ch1".into(),
            ),
            ("GROUP".into(), "Another def".into(), "Ch2".into()),
        ];
        let g = build_glossary(&items);
        assert_eq!(g.entries.len(), 1);
        assert_eq!(g.entries["group"].first_seen, "Ch1");
    }
}
