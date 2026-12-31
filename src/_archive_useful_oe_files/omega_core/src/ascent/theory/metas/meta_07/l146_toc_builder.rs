//! --- yaml
//! title: L146 Toc Builder
//! file_name: l146_toc_builder.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L146 — TOC Builder (RU-TEXTBOOK)
//!
//! **Operator:** Extracts section headers and builds a hierarchical Table of Contents.
//!
//! ```text
//! build_toc: (Document) → TOC
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TocEntry {
    pub level: usize,
    pub title: String,
}

pub fn build_toc(markdown: &str) -> Vec<TocEntry> {
    let mut toc = Vec::new();
    {
        let mut __iter = (markdown.lines()).into_iter();
        loop {
            match __iter.next() {
                Some(line) => {
                    let trimmed = line.trim_start();
                    if trimmed.starts_with('#') {
                        let level = trimmed.chars().take_while(|&c| c == '#').count();
                        let title = trimmed[level..].trim().to_string();
                        if !title.is_empty() {
                            toc.push(TocEntry { level, title });
                        }
                    }
                }
                None => break,
            }
        }
    }
    toc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_toc_builder() {
        let doc = "# Chapter 1\nSome text.\n## Section 1.1\nMore text.";
        let toc = build_toc(doc);
        assert_eq!(toc.len(), 2);
        assert_eq!(toc[0].level, 1);
        assert_eq!(toc[1].level, 2);
        assert_eq!(toc[1].title, "Section 1.1");
    }
}
