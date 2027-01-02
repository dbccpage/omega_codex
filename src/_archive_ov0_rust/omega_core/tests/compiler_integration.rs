//! Integration tests for the AutoP (.atp) compiler frontend.
//!
//! Covers the full Phase 1 (lex) → Phase 2 (parse) pipeline using the
//! `tests/fixtures/natural.atp` fixture. A clean parse with no errors is
//! the "Diamond verdict" — the module is topologically sound at the AST level.

use anomalon_core::compiler::lexer::{tokenize, SpannedToken, Token};
use anomalon_core::compiler::parser::{parse, AtpModule, Declaration};

// ─── fixture ────────────────────────────────────────────────────────────────

static NATURAL_ATP: &str = include_str!("fixtures/natural.atp");

/// Lex the fixture and assert no lex errors were produced.
fn lex_clean(source: &str) -> Vec<SpannedToken> {
    let tokens = tokenize(source);
    let errors: Vec<_> = tokens.iter().filter(|t| t.token.is_err()).collect();
    assert!(
        errors.is_empty(),
        "Lexer produced {} error token(s); spans: {:?}",
        errors.len(),
        errors.iter().map(|t| t.span.clone()).collect::<Vec<_>>(),
    );
    tokens
}

// ─── Phase 1: Lexer ─────────────────────────────────────────────────────────

#[test]
fn test_lex_natural_atp_no_errors() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        !tokens.is_empty(),
        "Lexer produced zero tokens for natural.atp"
    );
}

#[test]
fn test_lex_produces_manifold_keyword() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        tokens.iter().any(|t| t.token == Ok(Token::Manifold)),
        "Expected at least one Manifold token"
    );
}

#[test]
fn test_lex_produces_morphism_keyword() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        tokens.iter().any(|t| t.token == Ok(Token::Morphism)),
        "Expected at least one Morphism token"
    );
}

#[test]
fn test_lex_produces_sheaf_keyword() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        tokens.iter().any(|t| t.token == Ok(Token::Sheaf)),
        "Expected at least one Sheaf token"
    );
}

#[test]
fn test_lex_produces_adjunction_keyword() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        tokens.iter().any(|t| t.token == Ok(Token::Adjunction)),
        "Expected at least one Adjunction token"
    );
}

#[test]
fn test_lex_produces_tensor_keyword() {
    let tokens = lex_clean(NATURAL_ATP);
    assert!(
        tokens.iter().any(|t| t.token == Ok(Token::Tensor)),
        "Expected at least one Tensor token"
    );
}

// ─── Phase 2: Parser — Diamond Verdict ──────────────────────────────────────

/// Parse the fixture and return the module. Panic on any parse error.
/// Clean lex + clean parse = Diamond verdict (topologically sound).
fn parse_natural() -> AtpModule {
    let tokens = lex_clean(NATURAL_ATP);
    parse(&tokens).unwrap_or_else(|e| {
        panic!(
            "Parser failed on natural.atp — not a Diamond verdict.\n\
             Error: {}\n\
             Span: {:?}",
            e.message, e.span
        )
    })
}

#[test]
fn test_parse_natural_atp_diamond_verdict() {
    let module = parse_natural();
    assert!(
        !module.declarations.is_empty(),
        "AtpModule has zero declarations — fixture may be empty or parse is wrong"
    );
}

#[test]
fn test_parse_contains_manifold_declaration() {
    let module = parse_natural();
    assert!(
        module
            .declarations
            .iter()
            .any(|d| matches!(d, Declaration::Manifold(_))),
        "Expected at least one Manifold declaration in natural.atp"
    );
}

#[test]
fn test_parse_contains_morphism_declaration() {
    let module = parse_natural();
    assert!(
        module
            .declarations
            .iter()
            .any(|d| matches!(d, Declaration::Morphism(_))),
        "Expected at least one Morphism declaration in natural.atp"
    );
}

#[test]
fn test_parse_contains_sheaf_declaration() {
    let module = parse_natural();
    assert!(
        module
            .declarations
            .iter()
            .any(|d| matches!(d, Declaration::Sheaf(_))),
        "Expected at least one Sheaf declaration in natural.atp"
    );
}

#[test]
fn test_parse_contains_adjunction_declaration() {
    let module = parse_natural();
    assert!(
        module
            .declarations
            .iter()
            .any(|d| matches!(d, Declaration::Adjunction(_))),
        "Expected at least one Adjunction declaration in natural.atp"
    );
}

#[test]
fn test_parse_contains_tensor_declaration() {
    let module = parse_natural();
    assert!(
        module
            .declarations
            .iter()
            .any(|d| matches!(d, Declaration::Tensor(_))),
        "Expected at least one Tensor declaration in natural.atp"
    );
}

#[test]
fn test_parse_manifold_name_and_dim() {
    let module = parse_natural();
    let m = module.declarations.iter().find_map(|d| match d {
        Declaration::Manifold(m) if m.name == "Natural" => Some(m),
        _ => None,
    });
    let m = m.expect("Did not find 'Natural' manifold declaration in natural.atp");
    assert_eq!(m.dim_bound, 1, "Natural manifold should have Dim(1)");
}

#[test]
fn test_parse_morphism_name() {
    let module = parse_natural();
    let found = module
        .declarations
        .iter()
        .any(|d| matches!(d, Declaration::Morphism(m) if m.name == "add"));
    assert!(
        found,
        "Did not find 'add' morphism declaration in natural.atp"
    );
}

#[test]
fn test_parse_sheaf_type_param() {
    let module = parse_natural();
    let s = module.declarations.iter().find_map(|d| match d {
        Declaration::Sheaf(s) if s.name == "Stack" => Some(s),
        _ => None,
    });
    let s = s.expect("Did not find 'Stack' sheaf declaration in natural.atp");
    assert_eq!(
        s.type_params,
        vec!["T"],
        "Stack sheaf should have type param T"
    );
}

#[test]
fn test_parse_adjunction_name() {
    let module = parse_natural();
    let found = module
        .declarations
        .iter()
        .any(|d| matches!(d, Declaration::Adjunction(a) if a.name == "FileIO"));
    assert!(
        found,
        "Did not find 'FileIO' adjunction declaration in natural.atp"
    );
}

#[test]
fn test_parse_inline_minimal_manifold() {
    // Inline fixture: minimal manifold — no file system dependency.
    let src = "manifold Sphere : Dim(2) where\n  proof closed : forall x, dim(x) = 2\n";
    let tokens = tokenize(src);
    let errors: Vec<_> = tokens.iter().filter(|t| t.token.is_err()).collect();
    assert!(errors.is_empty(), "Inline lexer errors: {:?}", errors);
    let module = parse(&tokens).expect("Minimal manifold should parse cleanly (Diamond verdict)");
    assert_eq!(module.declarations.len(), 1);
    assert!(
        matches!(&module.declarations[0], Declaration::Manifold(m) if m.name == "Sphere" && m.dim_bound == 2),
        "Expected Manifold(Sphere, Dim(2)), got {:?}",
        module.declarations[0]
    );
}

#[test]
fn test_parse_invalid_atp_returns_error() {
    // Boundary: unrecognised top-level keyword must produce a ParseError (not Diamond).
    let src = "unknown_keyword foo : bar\n";
    let tokens = tokenize(src);
    let result = parse(&tokens);
    let err = result.expect_err("Expected parse error for invalid .atp source, got Ok");
    assert!(
        !err.message.is_empty(),
        "ParseError message should not be empty"
    );
    assert!(
        err.span.is_some(),
        "ParseError should include a span for the invalid token"
    );
}
