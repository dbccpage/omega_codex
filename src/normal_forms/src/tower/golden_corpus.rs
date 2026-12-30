//! The canonical Grammar-000 corpus, transcribed verbatim.
//!
//! Ports `normal_forms/tower/golden_corpus.py`. Every string here is copied
//! unchanged from the Python module, which itself transcribes the source spec
//! `mss_n_grammar_000.md`.
//!
//! * [`VALID`] / [`INVALID`]: doc section 17, the canonical MSS-1 test corpus.
//! * [`MSS0_FORBIDDEN`]: doc section 3.3. All three are verbatim members of
//!   [`VALID`]; they are forbidden at MSS-0 by level activation, not by syntax.
//! * [`CANONICAL_SEQUENCE`]: doc section 19, the first canonical sequence.
//! * [`DEFICIT_RECEIPT_2D`]: doc section 11, the exact 2D Regge deficit fixture.

/// Section 17: the valid members of the canonical MSS-1 corpus.
pub const VALID: [&str; 11] = [
    "<>",
    "op<<0><><0><1>>",
    "<0>",
    "<1>",
    "<101>",
    "op<<1><0>>",
    "op<<10><0><1>>",
    "op<<11>op<<1><0>>op<<1><1>>op<<10><0><1>>>",
    "op<<100><>op<<10><0><1>>>",
    "op<<101><10><0><1><10>>",
    "op<<111>op<<101><10><0><1><10>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><1><10><1>>>",
];

/// Section 17: each invalid packet text with the doc's own one-line reason.
pub const INVALID: [(&str, &str); 6] = [
    ("<a,b>", "comma"),
    ("a>b", "arrow"),
    ("op<0,1>", "comma"),
    ("op<<1>0>", "unwrapped child"),
    ("op<<10><0><1>", "unclosed application"),
    (
        "op<<101><2><0><1><10>>",
        "inactive decimal glyph 2 in strict MSS1 data mode",
    ),
];

/// Section 3.3: forbidden MSS-0 imports (all verbatim members of [`VALID`]).
pub const MSS0_FORBIDDEN: [&str; 3] = ["op<<1><0>>", "op<<10><0><1>>", "op<<101><10><0><1><10>>"];

/// Section 19: the first canonical sequence.
pub const CANONICAL_SEQUENCE: [&str; 9] = [
    "<>",
    "op<<0><><0><1>>",
    "op<<11>op<<1><0>>op<<1><1>>op<<10><0><1>>>",
    "op<<11>op<<1><0>>op<<1><1>>op<<100><>op<<10><0><1>>>>",
    "op<<101><0><0>>",
    "op<<101><1><0><1>>",
    "op<<101><10><0><1><10>>",
    "op<<101><11><0><1><10><11>>",
    concat!(
        "op<<111>op<<101><11><0><1><10><11>>op<<110><0><1><1>>op<<110><0><10><1>>",
        "op<<110><0><11><1>>op<<110><1><10><1>>op<<110><1><11><1>>op<<110><10><11><1>>>"
    ),
];

/// Section 11: five equilateral 2-simplices glued around vertex `<0>`.
pub const DEFICIT_RECEIPT_2D: &str = "op<<1010><10>op<<1><0>><110><101><1>>";
/// Full turn of the deficit fixture, in sixths.
pub const DEFICIT_2D_FULL_TURN_SIXTHS: u32 = 6;
/// Angle sum of the deficit fixture, in sixths.
pub const DEFICIT_2D_ANGLE_SUM_SIXTHS: u32 = 5;
/// Deficit of the fixture, in sixths.
pub const DEFICIT_2D_DEFICIT_SIXTHS: u32 = 1;

/// Section 1.2: the 36-glyph payload alphabet Sigma36.
pub const SIGMA_36: &str = "0123456789abcdefghijklmnopqrstuvwxyz";

/// Membership in Sigma36.
pub fn in_sigma_36(ch: char) -> bool {
    ch.is_ascii_digit() || ch.is_ascii_lowercase()
}

/// Membership in Gamma38 (Sigma36 plus `<` and `>`).
pub fn in_gamma_38(ch: char) -> bool {
    in_sigma_36(ch) || ch == '<' || ch == '>'
}
