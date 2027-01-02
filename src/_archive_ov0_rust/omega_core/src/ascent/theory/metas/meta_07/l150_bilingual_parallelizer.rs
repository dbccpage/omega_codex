//! --- yaml
//! title: L150 Bilingual Parallelizer
//! file_name: l150_bilingual_parallelizer.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L150 — Bilingual Format Parallelizer (RU-TEXTBOOK)
//!
//! **Operator:** Interleaves English and Russian parallel text blocks.
//!
//! ```text
//! build_bilingual: (Doc<EN>, Doc<RU>) → Doc<Bilingual>
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BilingualDocument {
    pub parallel_paragraphs: Vec<(String, String)>,
}

pub fn align_paragraphs(en_doc: &str, ru_doc: &str) -> BilingualDocument {
    let en_lines: Vec<&str> = en_doc.lines().filter(|l| !l.trim().is_empty()).collect();
    let ru_lines: Vec<&str> = ru_doc.lines().filter(|l| !l.trim().is_empty()).collect();

    let mut pairs = Vec::new();
    let max = en_lines.len().max(ru_lines.len());

    {
        let mut __iter = (0..max).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let en_str = en_lines.get(i).unwrap_or(&"").to_string();
                    let ru_str = ru_lines.get(i).unwrap_or(&"").to_string();
                    pairs.push((en_str, ru_str));
                }
                None => break,
            }
        }
    }

    BilingualDocument {
        parallel_paragraphs: pairs,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bilingual_alignment() {
        let en = "Hello.\nWorld.";
        let ru = "Привет.\nМир.";
        let doc = align_paragraphs(en, ru);
        assert_eq!(doc.parallel_paragraphs.len(), 2);
        assert_eq!(doc.parallel_paragraphs[0].1, "Привет.");
    }
}
