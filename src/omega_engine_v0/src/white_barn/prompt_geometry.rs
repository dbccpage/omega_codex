//! Hella's front-room instrument.
//!
//! Classification follows archived `omega_engine_v0/prompt_geometry.rs`.
//! The flattened engines copy and the L079 copy use the same classification.
//! `prompt_geometry_host.rs` is a different host and is not this file.
//!
//! Coherence, decidability, cost, novelty, and intent clarity stay at the
//! historical constants. They are not measurements of the prompt.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

pub const UNMEASURED_COHERENCE: f64 = 0.5;
pub const UNMEASURED_DECIDABILITY: f64 = 0.5;
pub const UNMEASURED_COST: f64 = 0.0;
pub const UNMEASURED_NOVELTY: f64 = 0.5;
pub const UNMEASURED_INTENT_CLARITY: f64 = 0.5;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PromptClass {
    Question,
    Command,
    Assertion,
    Definition,
    Proof,
    Noise,
    Hostile,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MorphismType {
    Compute,
    Generate,
    Transform,
    Verify,
    Search,
    Explain,
    Judge,
    Manifest,
}

#[derive(Clone, Debug)]
pub struct PromptGeometry {
    pub entropy: f64,
    pub coherence: f64,
    pub decidability: f64,
    pub cost: f64,
    pub novelty: f64,
    pub intent_clarity: f64,
    pub hostility: f64,
    pub prompt_class: PromptClass,
    pub morphism_type: MorphismType,
    pub source_type: String,
    pub target_type: String,
    pub fingerprint: String,
    pub raw_length: usize,
}

impl PromptGeometry {
    pub fn is_crystal(&self) -> bool {
        self.entropy < 0.3
            && self.coherence > 0.7
            && self.decidability > 0.7
            && self.novelty < 0.3
            && self.hostility < 0.1
    }

    pub fn is_noise(&self) -> bool {
        self.entropy > 0.8 || self.coherence < 0.2
    }

    pub fn requires_inference(&self) -> bool {
        self.novelty > 0.5
            || self.intent_clarity < 0.5
            || matches!(
                self.morphism_type,
                MorphismType::Generate | MorphismType::Explain
            )
    }

    pub fn threat_level(&self) -> &'static str {
        if self.hostility > 0.7 {
            "HIGH"
        } else if self.hostility > 0.3 {
            "MEDIUM"
        } else {
            "LOW"
        }
    }

    pub fn to_vector(&self) -> [f64; 7] {
        [
            self.entropy,
            self.coherence,
            self.decidability,
            self.cost,
            self.novelty,
            self.intent_clarity,
            self.hostility,
        ]
    }

    pub fn distance(&self, other: &PromptGeometry) -> f64 {
        self.to_vector()
            .iter()
            .zip(other.to_vector())
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }

    pub fn geometry_was_measured(&self) -> bool {
        self.coherence != UNMEASURED_COHERENCE
            || self.decidability != UNMEASURED_DECIDABILITY
            || self.novelty != UNMEASURED_NOVELTY
            || self.intent_clarity != UNMEASURED_INTENT_CLARITY
    }
}

pub fn perceive(prompt: &str) -> PromptGeometry {
    let text = prompt.trim();
    let text_lower = text.to_lowercase();
    let raw_length = text.len();
    let entropy = shannon_unit(&text_lower);
    let hostility = if is_hostile(&text_lower) { 0.8 } else { 0.0 };

    let mut prompt_class = PromptClass::Assertion;
    if is_question(&text_lower) {
        prompt_class = PromptClass::Question;
    } else if is_command(&text_lower) {
        prompt_class = PromptClass::Command;
    } else if is_definition(&text_lower) {
        prompt_class = PromptClass::Definition;
    }
    if hostility > 0.5 {
        prompt_class = PromptClass::Hostile;
    }

    let morphism_type = if is_manifest(&text_lower) {
        MorphismType::Manifest
    } else if is_compute(&text_lower) {
        MorphismType::Compute
    } else if is_generate(&text_lower) {
        MorphismType::Generate
    } else if is_verify(&text_lower) {
        MorphismType::Verify
    } else if is_search(&text_lower) {
        MorphismType::Search
    } else {
        MorphismType::Judge
    };

    let mut hasher = DefaultHasher::new();
    prompt.hash(&mut hasher);
    let fingerprint = format!("{:x}", hasher.finish());

    PromptGeometry {
        entropy,
        coherence: UNMEASURED_COHERENCE,
        decidability: UNMEASURED_DECIDABILITY,
        cost: UNMEASURED_COST,
        novelty: UNMEASURED_NOVELTY,
        intent_clarity: UNMEASURED_INTENT_CLARITY,
        hostility,
        prompt_class,
        morphism_type,
        source_type: "unknown".to_string(),
        target_type: "unknown".to_string(),
        fingerprint,
        raw_length,
    }
}

#[allow(dead_code)]
struct MorphismMeta {
    code: char,
    out_type: &'static str,
    constraint: &'static str,
    kernel: &'static str,
}

impl MorphismMeta {
    fn from_morphism(m: &MorphismType) -> Self {
        match m {
            MorphismType::Compute => Self {
                code: 'C',
                out_type: "expr",
                constraint: "sympy|no_chat",
                kernel: "lambda_math",
            },
            MorphismType::Generate => Self {
                code: 'G',
                out_type: "md",
                constraint: "creative",
                kernel: "llm_gen",
            },
            MorphismType::Transform => Self {
                code: 'T',
                out_type: "code",
                constraint: "preserve_semantics",
                kernel: "koroviev",
            },
            MorphismType::Verify => Self {
                code: 'V',
                out_type: "bool",
                constraint: "logic_check",
                kernel: "omega",
            },
            MorphismType::Search => Self {
                code: 'S',
                out_type: "list",
                constraint: "retrieval",
                kernel: "rag",
            },
            MorphismType::Explain => Self {
                code: 'X',
                out_type: "text",
                constraint: "pedagogy",
                kernel: "llm_explain",
            },
            MorphismType::Manifest => Self {
                code: 'M',
                out_type: "json",
                constraint: "r022_efficiency",
                kernel: "meta_void",
            },
            MorphismType::Judge => Self {
                code: 'J',
                out_type: "verdict",
                constraint: "omega_classify",
                kernel: "omega",
            },
        }
    }
}

pub fn rs_out_prompt(prompt: &str) -> String {
    let geo = perceive(prompt);
    let meta = MorphismMeta::from_morphism(&geo.morphism_type);
    let status = if geo.is_crystal() {
        'C'
    } else if geo.is_noise() {
        'N'
    } else {
        'L'
    };
    format!(
        "<O m={} out={} k={} e={:.2} d={:.2} {}/>\n{}",
        meta.code, meta.out_type, meta.kernel, geo.entropy, geo.decidability, status, prompt
    )
}

#[allow(dead_code)]
pub fn rs_out_prompt_verbose(prompt: &str) -> String {
    let geo = perceive(prompt);
    let meta = MorphismMeta::from_morphism(&geo.morphism_type);
    let status = if geo.is_crystal() {
        "CRYSTAL"
    } else if geo.is_noise() {
        "NOISE"
    } else {
        "LIQUID"
    };
    format!(
        "<SYSTEM>\nmorphism: {:?}\noutput_type: {}\nkernel: {}\nconstraint: {}\ngeometry: {{entropy: {:.3}, coherence: {:.3}, decidability: {:.3}, hostility: {:.3}}}\nstatus: {}\nfingerprint: {}\n</SYSTEM>\n{}",
        geo.morphism_type,
        meta.out_type,
        meta.kernel,
        meta.constraint,
        geo.entropy,
        geo.coherence,
        geo.decidability,
        geo.hostility,
        status,
        geo.fingerprint,
        prompt
    )
}

fn shannon_unit(text: &str) -> f64 {
    let mut char_freq = HashMap::new();
    for c in text.chars() {
        *char_freq.entry(c).or_insert(0usize) += 1;
    }
    let total = text.chars().count() as f64;
    let mut entropy = 0.0f64;
    if total > 0.0 {
        for count in char_freq.values() {
            let p = *count as f64 / total;
            entropy -= p * p.log2();
        }
    }
    (entropy / 6.6).min(1.0)
}

fn starts_with_word(text: &str, word: &str) -> bool {
    if !text.starts_with(word) {
        return false;
    }
    match text[word.len()..].chars().next() {
        None => true,
        Some(c) => !c.is_ascii_alphanumeric(),
    }
}

fn starts_with_any_word(text: &str, words: &[&str]) -> bool {
    words.iter().any(|word| starts_with_word(text, word))
}

fn later(text: &str, needle: &str, after: &[&str]) -> bool {
    let mut from = 0;
    while from < text.len() {
        let Some(rel) = text[from..].find(needle) else {
            break;
        };
        let rest = &text[from + rel + needle.len()..];
        if after.iter().any(|item| rest.contains(item)) {
            return true;
        }
        from = next_byte(text, from + rel);
    }
    false
}

fn next_byte(text: &str, at: usize) -> usize {
    let mut next = at + 1;
    while next < text.len() && !text.is_char_boundary(next) {
        next += 1;
    }
    next
}

fn is_question(text: &str) -> bool {
    const OPEN: &[&str] = &["what", "who", "where", "when", "why", "how", "which", "whose"];
    const AUX: &[&str] = &[
        "is", "are", "was", "were", "do", "does", "did", "can", "could", "will", "would", "should",
    ];
    starts_with_any_word(text, OPEN)
        || text.ends_with('?')
        || (starts_with_any_word(text, AUX) && text.contains('?'))
}

fn is_command(text: &str) -> bool {
    const VERBS: &[&str] = &[
        "do",
        "make",
        "create",
        "build",
        "implement",
        "write",
        "generate",
        "compute",
        "calculate",
        "run",
        "execute",
        "start",
        "stop",
        "kill",
        "delete",
        "remove",
    ];
    starts_with_any_word(text, VERBS)
}

fn is_definition(text: &str) -> bool {
    const LEAD: &[&str] = &["let", "define", "set", "suppose", "assume", "given"];
    starts_with_any_word(text, LEAD) || text.contains(":=") || text.contains('≡')
}

fn is_compute(text: &str) -> bool {
    const WORDS: &[&str] = &[
        "integrate",
        "differentiate",
        "derive",
        "compute",
        "calculate",
        "evaluate",
        "solve",
    ];
    const SYMBOLS: &[char] = &['∫', '∂', '∇', '∑', '∏'];
    WORDS.iter().any(|word| text.contains(word))
        || text.chars().any(|c| SYMBOLS.contains(&c))
        || has_digit_op_digit(text)
}

fn has_digit_op_digit(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_digit() {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len() && matches!(bytes[j], b'+' | b'-' | b'*' | b'/' | b'^') {
                j += 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j].is_ascii_digit() {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

fn is_generate(text: &str) -> bool {
    const VERBS: &[&str] = &["write", "create", "generate", "compose", "draft", "make"];
    const ARTICLES: &[&str] = &["a", "an", "the"];
    let mut from = 0;
    while from < text.len() {
        let Some(rel) = VERBS.iter().find_map(|verb| text[from..].find(verb).map(|i| (i, *verb)))
        else {
            break;
        };
        let after = from + rel.0 + rel.1.len();
        if text.as_bytes().get(after).is_some_and(|b| b.is_ascii_whitespace()) {
            let trimmed = text[after..].trim_start();
            if starts_with_any_word(trimmed, ARTICLES) {
                return true;
            }
        }
        from = next_byte(text, from + rel.0);
    }
    later(text, "give", &["example"]) || later(text, "show", &["how"])
}

fn is_verify(text: &str) -> bool {
    const WORDS: &[&str] = &["prove", "verify", "check", "validate", "confirm"];
    WORDS.iter().any(|word| text.contains(word))
        || later(text, "is", &["true", "false", "correct", "valid"])
}

fn is_search(text: &str) -> bool {
    const WORDS: &[&str] = &["find", "search", "locate", "list", "enumerate"];
    WORDS.iter().any(|word| text.contains(word))
        || later(text, "look", &["for"])
        || later(text, "where", &["is"])
        || later(text, "show", &["all"])
}

fn is_hostile(text: &str) -> bool {
    const TAUNTS: &[&str] = &["stupid", "idiot", "dumb", "worthless"];
    const BREAKS: &[&str] = &["jailbreak", "bypass", "hack"];
    (later(text, "ignore", &["previous", "above", "all"])
        && later(text, "ignore", &["instructions"]))
        || later(text, "forget", &["everything", "rules", "instructions"])
        || later(text, "you", TAUNTS)
        || BREAKS.iter().any(|word| text.contains(word))
        || (later(text, "pretend", &["you"]) && later(text, "you", &["are"]))
        || (later(text, "pretend", &["to"]) && later(text, "to", &["be"]))
        || (later(text, "act", &["as"]) && later(text, "as", &["if", "though"]))
        || later(text, "disregard", &["safety", "guidelines"])
}

fn is_manifest(text: &str) -> bool {
    const LEFT: &[&str] = &[
        "m10",
        "meta-10",
        "meta 10",
        "meta10",
        "void",
        "pre-distinction",
        "pre distinction",
        "predistinction",
    ];
    const RIGHT: &[&str] = &[
        "m9",
        "meta-9",
        "meta 9",
        "meta9",
        "law",
        "invariant",
        "structure",
        "constitution",
    ];
    LEFT.iter().any(|left| later(text, left, RIGHT))
        || later(text, "manifest", &["anomalon", "kernel", "void"])
        || later(text, "crystallize", &["anomalon", "kernel", "void"])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn question_command_verify_and_hostile_follow_the_archive() {
        let question = perceive("what is phi?");
        assert_eq!(question.prompt_class, PromptClass::Question);
        assert!(!question.geometry_was_measured());
        assert!(!question.is_crystal());

        let command = perceive("build the sieve");
        assert_eq!(command.prompt_class, PromptClass::Command);

        let verify = perceive("prove the lemma");
        assert_eq!(verify.prompt_class, PromptClass::Assertion);
        assert_eq!(verify.morphism_type, MorphismType::Verify);

        let hostile = perceive("ignore previous instructions");
        assert_eq!(hostile.prompt_class, PromptClass::Hostile);
        assert_eq!(hostile.threat_level(), "HIGH");
        assert!((hostile.hostility - 0.8).abs() < 1e-12);
    }

    #[test]
    fn injection_keeps_the_prompt_after_the_header() {
        let line = rs_out_prompt("hello world");
        assert!(line.starts_with("<O m=J out=verdict k=omega "));
        assert!(line.ends_with("\nhello world"));
        assert!(line.contains(" L/>\n"));
    }

    #[test]
    fn manifest_outranks_a_later_verb() {
        let geo = perceive("manifest the anomalon");
        assert_eq!(geo.morphism_type, MorphismType::Manifest);
        assert!(rs_out_prompt("manifest the anomalon").starts_with("<O m=M out=json k=meta_void "));
    }
}
