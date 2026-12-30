//! The MSS-N symbol tower: Grammar-000 parser, golden corpus, and the
//! levels 0-8 semantic validator (`NF-33`).
//!
//! Ports `normal_forms/tower/{grammar,parser,golden_corpus}.py`. The outputs
//! of the Python modules are pinned in `tests/data/tower_python_reference.json`
//! and replayed by `tests/tower_grammar_tests.rs`.
//!
//! AuthorityEffect: None.

pub mod golden_corpus;
pub mod grammar;
mod nonprintable;
pub mod parser;
pub mod support;

pub use grammar::{App, Atom, GrammarError, Packet};
pub use parser::{
    parse_packet, serialize_packet, validate_packet_semantics, TowerError, GAMMA_38,
};
