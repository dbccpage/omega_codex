//! MSS-N Stage 024: Topos Subobject Monic Factorization and Classifier Pullback Verifier.
//!
//! `AuthorityEffect: None`.
//!
//! Verifies whether a candidate subobject morphism `m: S -> X` and characteristic
//! morphism `chi: X -> Omega` form an exact pullback square with `true: 1 -> Omega`
//! over pure boundary packets.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stage024Receipt {
    pub stage: u32,
    pub status: String,
    pub monic_certified: bool,
    pub commutativity_certified: bool,
    pub pullback_certified: bool,
    pub subobject_size: usize,
    pub ambient_size: usize,
    pub truth_values_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stage024Candidate {
    pub subobject_elements: BTreeSet<String>,
    pub ambient_elements: BTreeSet<String>,
    /// Monomorphism `m: S -> X`
    pub monic_map: BTreeMap<String, String>,
    pub truth_values: BTreeSet<String>,
    pub true_value: String,
    /// Characteristic morphism `chi: X -> Omega`
    pub char_map: BTreeMap<String, String>,
}

impl Stage024Candidate {
    pub fn new(
        subobject: Vec<&str>,
        ambient: Vec<&str>,
        monic: Vec<(&str, &str)>,
        truth_values: Vec<&str>,
        true_val: &str,
        char_map: Vec<(&str, &str)>,
    ) -> Self {
        Self {
            subobject_elements: subobject.into_iter().map(String::from).collect(),
            ambient_elements: ambient.into_iter().map(String::from).collect(),
            monic_map: monic
                .into_iter()
                .map(|(s, x)| (s.to_string(), x.to_string()))
                .collect(),
            truth_values: truth_values.into_iter().map(String::from).collect(),
            true_value: true_val.to_string(),
            char_map: char_map
                .into_iter()
                .map(|(x, t)| (x.to_string(), t.to_string()))
                .collect(),
        }
    }

    /// Parse a boundary packet representation of a Stage 024 candidate.
    pub fn parse_boundary_packet(packet: &str) -> Result<Self, AlephError> {
        let p = packet.trim();
        if !p.starts_with("<stage024") || !p.ends_with('>') {
            return Err(AlephError::MalformedInput(format!(
                "MALFORMED_PACKET: Packet must start with '<stage024' and end with '>': {p}"
            )));
        }

        let inner = p[9..p.len() - 1].trim();
        let blocks = split_top_level_blocks(inner)?;
        let mut sub_elems = None;
        let mut amb_elems = None;
        let mut m_pairs = None;
        let mut truth_vals = None;
        let mut true_val = None;
        let mut chi_pairs = None;

        for (tag, body) in blocks {
            match tag.as_str() {
                "sub" => {
                    sub_elems = Some(extract_leaf_tokens(&body));
                }
                "amb" => {
                    amb_elems = Some(extract_leaf_tokens(&body));
                }
                "m" => {
                    m_pairs = Some(extract_pair_tokens(&body)?);
                }
                "truth" => {
                    truth_vals = Some(extract_leaf_tokens(&body));
                }
                "true" => {
                    let tokens = extract_leaf_tokens(&body);
                    if tokens.len() != 1 {
                        return Err(AlephError::MalformedInput(
                            "MALFORMED_PACKET: Must declare exactly one item inside <true<val>>"
                                .to_string(),
                        ));
                    }
                    true_val = Some(tokens[0].clone());
                }
                "chi" => {
                    chi_pairs = Some(extract_pair_tokens(&body)?);
                }
                unknown => {
                    return Err(AlephError::MalformedInput(format!(
                        "MALFORMED_PACKET: Unrecognized stage024 section: <{unknown}"
                    )));
                }
            }
        }

        let sub_list = sub_elems.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <sub...> section".to_string())
        })?;
        let amb_list = amb_elems.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <amb...> section".to_string())
        })?;
        let m_list = m_pairs.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <m...> section".to_string())
        })?;
        let truth_list = truth_vals.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <truth...> section".to_string())
        })?;
        let true_element = true_val.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <true...> section".to_string())
        })?;
        let chi_list = chi_pairs.ok_or_else(|| {
            AlephError::MalformedInput("MALFORMED_PACKET: Missing <chi...> section".to_string())
        })?;

        Ok(Self {
            subobject_elements: sub_list.into_iter().collect(),
            ambient_elements: amb_list.into_iter().collect(),
            monic_map: m_list.into_iter().collect(),
            truth_values: truth_list.into_iter().collect(),
            true_value: true_element,
            char_map: chi_list.into_iter().collect(),
        })
    }

    /// Execute fail-closed Stage 024 pullback verification.
    pub fn verify(&self) -> Result<Stage024Receipt, AlephError> {
        // 1. Verify totality of monic map m: S -> X
        for s in &self.subobject_elements {
            match self.monic_map.get(s) {
                Some(x) => {
                    if !self.ambient_elements.contains(x) {
                        return Err(AlephError::DomainDefect {
                            code: "ERR_SUBOBJECT_MONO_DEFECT".to_string(),
                            detail: format!(
                                "Morphism m({s}) = {x} lands outside ambient set X"
                            ),
                        });
                    }
                }
                None => {
                    return Err(AlephError::DomainDefect {
                        code: "ERR_SUBOBJECT_MONO_DEFECT".to_string(),
                        detail: format!(
                            "Morphism m is not total on S: missing value for {s}"
                        ),
                    });
                }
            }
        }

        // 2. Monic Property: m must be strictly injective
        let mut seen_targets = BTreeMap::new();
        for (s, x) in &self.monic_map {
            if let Some(prev_s) = seen_targets.insert(x, s) {
                return Err(AlephError::DomainDefect {
                    code: "ERR_SUBOBJECT_MONO_DEFECT".to_string(),
                    detail: format!(
                        "Morphism m is not monic: fibers collide m({prev_s}) = m({s}) = {x}"
                    ),
                });
            }
        }

        // 3. Totality of characteristic morphism chi: X -> Omega
        for x in &self.ambient_elements {
            match self.char_map.get(x) {
                Some(t) => {
                    if !self.truth_values.contains(t) {
                        return Err(AlephError::DomainDefect {
                            code: "R024_LABEL_MISMATCH".to_string(),
                            detail: format!(
                                "chi({x}) = {t} lands outside truth object Omega"
                            ),
                        });
                    }
                }
                None => {
                    return Err(AlephError::DomainDefect {
                        code: "R024_LABEL_MISMATCH".to_string(),
                        detail: format!(
                            "Characteristic map chi is not total: missing value for {x}"
                        ),
                    });
                }
            }
        }

        // 4. Commutativity: for all s in S, chi(m(s)) == true
        for s in &self.subobject_elements {
            let x = self.monic_map.get(s).ok_or_else(|| AlephError::InternalInvariant(
                format!("missing monic target for {s}"),
            ))?;
            let t = self.char_map.get(x).ok_or_else(|| AlephError::InternalInvariant(
                format!("missing char value for {x}"),
            ))?;
            if t != &self.true_value {
                return Err(AlephError::DomainDefect {
                    code: "R024_LABEL_MISMATCH".to_string(),
                    detail: format!(
                        "Diagram does not commute: chi(m({s})) = chi({x}) = {t} != true ({})",
                        self.true_value
                    ),
                });
            }
        }

        // 5. Pullback Universal Property: {x in X | chi(x) = true} == im(m)
        let image_m: BTreeSet<&String> = self.monic_map.values().collect();
        for x in &self.ambient_elements {
            let t = self.char_map.get(x).ok_or_else(|| AlephError::InternalInvariant(
                format!("missing char value for {x}"),
            ))?;
            let is_true = t == &self.true_value;
            let in_image = image_m.contains(x);

            if is_true && !in_image {
                return Err(AlephError::DomainDefect {
                    code: "R024_NOT_PULLBACK".to_string(),
                    detail: format!(
                        "Pullback failure: chi({x}) = true, but {x} is not in the image of m"
                    ),
                });
            }
            if !is_true && in_image {
                return Err(AlephError::DomainDefect {
                    code: "R024_NOT_PULLBACK".to_string(),
                    detail: format!(
                        "Pullback failure: {x} is in the image of m, but chi({x}) = {t} != true"
                    ),
                });
            }
        }

        Ok(Stage024Receipt {
            stage: 24,
            status: "PASS".to_string(),
            monic_certified: true,
            commutativity_certified: true,
            pullback_certified: true,
            subobject_size: self.subobject_elements.len(),
            ambient_size: self.ambient_elements.len(),
            truth_values_count: self.truth_values.len(),
        })
    }
}

fn split_top_level_blocks(s: &str) -> Result<Vec<(String, String)>, AlephError> {
    let mut blocks = Vec::new();
    let mut depth: i32 = 0;
    let mut start_idx = 0;

    for (idx, c) in s.char_indices() {
        if c == '<' {
            if depth == 0 {
                start_idx = idx;
            }
            depth += 1;
        } else if c == '>' {
            depth -= 1;
            if depth < 0 {
                return Err(AlephError::MalformedInput(
                    "MALFORMED_PACKET: Unbalanced closing bracket '>' in packet".to_string(),
                ));
            }
            if depth == 0 {
                let full_block = &s[start_idx..=idx];
                let inside = &full_block[1..full_block.len() - 1];
                let tag_end = inside
                    .find(|ch: char| ch == '<' || ch.is_whitespace())
                    .unwrap_or(inside.len());
                let tag = inside[..tag_end].trim().to_string();
                let body = inside[tag_end..].trim().to_string();
                blocks.push((tag, body));
            }
        }
    }

    if depth != 0 {
        return Err(AlephError::MalformedInput(
            "MALFORMED_PACKET: Unbalanced angle brackets in packet".to_string(),
        ));
    }

    Ok(blocks)
}

fn extract_leaf_tokens(s: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut in_leaf = false;
    let mut current = String::new();

    for c in s.chars() {
        if c == '<' {
            in_leaf = true;
            current.clear();
        } else if c == '>' {
            if in_leaf && !current.is_empty() {
                tokens.push(current.trim().to_string());
            }
            in_leaf = false;
            current.clear();
        } else if in_leaf {
            current.push(c);
        }
    }
    tokens
}

fn extract_pair_tokens(s: &str) -> Result<Vec<(String, String)>, AlephError> {
    let mut pairs = Vec::new();
    let mut depth: i32 = 0;
    let mut pair_start = 0;

    for (idx, c) in s.char_indices() {
        if c == '<' {
            if depth == 0 {
                pair_start = idx;
            }
            depth += 1;
        } else if c == '>' {
            depth -= 1;
            if depth < 0 {
                return Err(AlephError::MalformedInput(
                    "MALFORMED_PACKET: Unbalanced closing bracket inside pairs section".to_string(),
                ));
            }
            if depth == 0 {
                let pair_block = &s[pair_start..=idx];
                let tokens = extract_leaf_tokens(pair_block);
                if tokens.len() == 2 {
                    pairs.push((tokens[0].clone(), tokens[1].clone()));
                } else {
                    return Err(AlephError::MalformedInput(format!(
                        "MALFORMED_PACKET: Expected pair <<a<b>>, got: {pair_block}"
                    )));
                }
            }
        }
    }

    if depth != 0 {
        return Err(AlephError::MalformedInput(
            "MALFORMED_PACKET: Unbalanced brackets inside relation/pairs section".to_string(),
        ));
    }

    Ok(pairs)
}
