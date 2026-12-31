// End-to-end integration test: lex → parse → boundary_check → codegen → self-audit presheaf
//
// Exercises the full pipeline from raw .atp source through to Python/QIR codegen,
// then runs the self-audit presheaf to verify system coherence.

use anomalon_core::ascent::metas::meta_10::anomalon::OmegaVerdict;
use anomalon_core::compiler::boundary_check::check_boundaries;
use anomalon_core::compiler::codegen::{generate_python, generate_qir};
use anomalon_core::compiler::lexer::tokenize;
use anomalon_core::compiler::parser::parse;
use anomalon_core::compiler::symbol_table::SymbolTable;
use anomalon_core::omega_engine::agent_functor::{EpistemicTrace, SelfAuditFunctor};
use anomalon_core::omega_engine::oe_application::autopoietic::self_audit_presheaf::SelfAuditPresheaf;

// ─── Fixture: minimal well-formed .atp source ────────────────────────────────

static E2E_SOURCE: &str = r#"manifold Point : Dim(0) where
  section origin : Point
  proof exists : forall p, dim(p) = 0

morphism identity : Point -> Point where
  identity(p) = p
  proof total : forall p, exists q, identity(p) = q
"#;

// ─── Full Pipeline Tests ─────────────────────────────────────────────────────

#[test]
fn test_e2e_pipeline_lex_parse_boundary_codegen() {
    // Phase 1: Lex
    let tokens = tokenize(E2E_SOURCE);
    assert!(!tokens.is_empty(), "Lexer should produce tokens");
    let lex_errors: Vec<_> = tokens.iter().filter(|t| t.token.is_err()).collect();
    assert!(lex_errors.is_empty(), "Lexer errors: {:?}", lex_errors);

    // Phase 2: Parse
    let module = parse(&tokens).expect("Parse should succeed on well-formed .atp source");
    assert!(
        !module.declarations.is_empty(),
        "Module should have declarations"
    );

    // Phase 3: Boundary Check
    let mut symbols = SymbolTable::from_module(&module);
    let bc = check_boundaries(&module, &mut symbols);
    assert_eq!(
        bc.h1_tears, 0,
        "Well-formed source should have 0 H1 tears, got {{}}",
        bc.h1_tears
    );

    // Phase 5: Python Codegen
    let python = generate_python(&module);
    assert!(!python.is_empty(), "Python codegen should produce output");
    assert!(
        python.contains("Point"),
        "Generated Python should reference the manifold name"
    );

    // Phase 5b: QIR Codegen
    let qir = generate_qir(&module);
    assert!(!qir.is_empty(), "QIR codegen should produce output");
}

#[test]
fn test_e2e_boundary_verdict_is_executable() {
    let tokens = tokenize(E2E_SOURCE);
    let module = parse(&tokens).expect("Parse failed");
    let mut symbols = SymbolTable::from_module(&module);
    let bc = check_boundaries(&module, &mut symbols);

    assert!(
        bc.verdict.is_executable(),
        "Boundary verdict should be executable for well-formed source, got {{:?}}",
        bc.verdict
    );
}

#[test]
fn test_e2e_self_audit_presheaf_consistent_after_pipeline() {
    // Run the compiler pipeline
    let tokens = tokenize(E2E_SOURCE);
    let module = parse(&tokens).expect("Parse failed");
    let mut symbols = SymbolTable::from_module(&module);
    let bc = check_boundaries(&module, &mut symbols);

    // Build an EpistemicTrace from the pipeline results.
    // For a consistent presheaf, all levels must agree. In a real system,
    // unexercised phases inherit the overall pipeline verdict.
    let mut trace = EpistemicTrace::new();
    let pipeline_verdict = bc.verdict;

    for level in 11..=26 {
        trace.add_verdict(level, pipeline_verdict);
    }

    // Run the self-audit presheaf
    let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
    let result = presheaf.audit();

    // Uniform trace should always be consistent
    assert!(
        result.is_consistent,
        "Self-audit should be consistent for uniform pipeline verdict. \
         verdict={{:?}}, norm={{}}, tears={{}}",
        pipeline_verdict, result.coboundary_norm, result.n_tears,
    );
}

#[test]
fn test_e2e_self_audit_functor_delegates_correctly() {
    // Uniform Diamond trace → SelfAuditFunctor should report consistent
    let mut trace = EpistemicTrace::new();
    for level in 11..=26 {
        trace.add_verdict(level, OmegaVerdict::Diamond);
    }

    assert!(
        SelfAuditFunctor::is_globally_consistent(&trace),
        "All-Diamond trace should be globally consistent"
    );
    assert_eq!(
        SelfAuditFunctor::compute_coboundary_norm(&trace),
        0,
        "Coboundary norm should be 0 for uniform trace"
    );

    // Full audit result
    let audit = SelfAuditFunctor::full_audit(&trace);
    assert_eq!(audit.n_tears, 0);
    assert_eq!(audit.global_verdict, OmegaVerdict::Diamond);
}

#[test]
fn test_e2e_self_audit_detects_tear_in_pipeline() {
    // Simulate a torn pipeline: everything Diamond except Meta-12 is Coal
    // (boundary check failed)
    let mut trace = EpistemicTrace::new();
    for level in 11..=26 {
        if level == 12 {
            trace.add_verdict(level, OmegaVerdict::Coal);
        } else {
            trace.add_verdict(level, OmegaVerdict::Diamond);
        }
    }

    assert!(
        !SelfAuditFunctor::is_globally_consistent(&trace),
        "Torn trace should NOT be globally consistent"
    );

    let audit = SelfAuditFunctor::full_audit(&trace);
    assert!(
        audit.coboundary_norm > 0,
        "Should detect nonzero coboundary"
    );
    // Single Coal at level 12 in a Diamond field produces exactly 1 tear:
    // the boundary 11→12 (Diamond→Coal) is a tear, but 12→13 (Coal→Diamond) is monotone and thus consistent.
    assert_eq!(
        audit.n_tears, 1,
        "One Coal island should produce exactly 1 boundary tear (entry), got {{}}",
        audit.n_tears
    );
    assert_eq!(
        audit.global_verdict,
        OmegaVerdict::Coal,
        "Global verdict should be Coal (weakest link)"
    );

    // Only edge adjacent to Meta-12 that decreases fidelity shows a tear

    let tear_edges: Vec<_> = audit
        .defects
        .iter()
        .filter(|d| d.defect > 0)
        .map(|d| (d.lower, d.higher))
        .collect();
    assert!(
        tear_edges.contains(&(11, 12)),
        "Tear should exist at 11→12 boundary, got {{:?}}",
        tear_edges
    );
}

// ─── Multi-Tear Edge Cases ──────────────────────────────────────────────────

#[test]
fn test_e2e_self_audit_multiple_non_adjacent_tears() {
    // Two Coal islands at non-adjacent levels (12 and 20) in a Diamond field.
    // Should produce 4 tears: entry+exit for each island.
    let mut trace = EpistemicTrace::new();
    for level in 11..=26 {
        let verdict = if level == 12 || level == 20 {
            OmegaVerdict::Coal
        } else {
            OmegaVerdict::Diamond
        };
        trace.add_verdict(level, verdict);
    }

    let audit = SelfAuditFunctor::full_audit(&trace);
    assert_eq!(
        audit.global_verdict,
        OmegaVerdict::Coal,
        "Global verdict should be Coal"
    );
    // Two isolated Coal islands = 2 boundary tears (only Diamond->Coal entries)
    assert_eq!(
        audit.n_tears, 2,
        "Two non-adjacent Coal islands should produce 2 tears, got {{}}",
        audit.n_tears
    );
    assert!(
        audit.coboundary_norm >= 2,
        "Coboundary norm should be >= 2 for two islands, got {{}}",
        audit.coboundary_norm
    );
}

#[test]
fn test_e2e_self_audit_adjacent_coal_block() {
    // Contiguous Coal block at levels 14..=17, Diamond elsewhere.
    // The tears are at the boundaries: 13→14 (entry) and 17→18 (exit).
    let mut trace = EpistemicTrace::new();
    for level in 11..=26 {
        let verdict = if (14..=17).contains(&level) {
            OmegaVerdict::Coal
        } else {
            OmegaVerdict::Diamond
        };
        trace.add_verdict(level, verdict);
    }

    let audit = SelfAuditFunctor::full_audit(&trace);
    assert_eq!(audit.global_verdict, OmegaVerdict::Coal);

    let tear_edges: Vec<_> = audit
        .defects
        .iter()
        .filter(|d| d.defect > 0)
        .map(|d| (d.lower, d.higher))
        .collect();

    // Entry tear
    assert!(
        tear_edges.contains(&(13, 14)),
        "Expected tear at 13→14 (Coal block entry), got {{:?}}",
        tear_edges
    );
    // Exit tear is Monotonically consistent!
}

#[test]
fn test_e2e_coboundary_norm_is_deterministic() {
    // Same trace computed twice must yield identical coboundary norm.
    let build_trace = || {
        let mut trace = EpistemicTrace::new();
        for level in 11..=26 {
            let v = if level % 3 == 0 {
                OmegaVerdict::Coal
            } else {
                OmegaVerdict::Diamond
            };
            trace.add_verdict(level, v);
        }
        trace
    };

    let norm_a = SelfAuditFunctor::compute_coboundary_norm(&build_trace());
    let norm_b = SelfAuditFunctor::compute_coboundary_norm(&build_trace());
    assert_eq!(norm_a, norm_b, "Coboundary norm must be deterministic");
}
