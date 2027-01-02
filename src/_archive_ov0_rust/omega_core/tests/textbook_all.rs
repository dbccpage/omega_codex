// Integration test: AutoP Textbook — all 20 lambda examples must compile to Diamond.
//
// Sprint 308: AutoP Textbook — Lambda Examples L001-L020
//
// Exercises the full pipeline (tokenize → parse → check_boundaries) for each
// `.atp` file in the textbook directory. Every file must achieve Diamond verdict.
// If ANY file produces non-Diamond, the test fails with per-file diagnostics.

use anomalon_core::ascent::metas::meta_10::anomalon::OmegaVerdict;
use anomalon_core::compiler::boundary_check::check_boundaries;
use anomalon_core::compiler::lexer::tokenize;
use anomalon_core::compiler::parser::parse;
use anomalon_core::compiler::symbol_table::SymbolTable;

/// Textbook directory relative to the crate root (omega_core/).
const TEXTBOOK_DIR: &str = "../docs/autop/textbook";

/// Expected textbook files in order. Each entry is (filename, lambda_id).
const EXPECTED_FILES: &[(&str, &str)] = &[
    ("l001_power_series.atp", "L001"),
    ("l002_integral_test.atp", "L002"),
    ("l003_comparison.atp", "L003"),
    ("l004_alternating_series.atp", "L004"),
    ("l005_differentiation.atp", "L005"),
    ("l006_asymptotic_extraction.atp", "L006"),
    ("l007_closed_form.atp", "L007"),
    ("l008_fourier_analysis.atp", "L008"),
    ("l009_complex_analysis.atp", "L009"),
    ("l010_summability.atp", "L010"),
    ("l011_multivariable_calculus.atp", "L011"),
    ("l012_pde.atp", "L012"),
    ("l013_linear_algebra.atp", "L013"),
    ("l014_optimization.atp", "L014"),
    ("l015_measure_probability.atp", "L015"),
    ("l016_special_functions.atp", "L016"),
    ("l017_numerical_methods.atp", "L017"),
    ("l018_dynamical_systems.atp", "L018"),
    ("l019_variational_calculus.atp", "L019"),
    ("l020_combinatorics.atp", "L020"),
    ("l021_higher_category_theory.atp", "L021"),
    ("l022_topology.atp", "L022"),
    ("l023_algebraic_topology.atp", "L023"),
    ("l024_differential_geometry.atp", "L024"),
    ("l025_lie_groups.atp", "L025"),
    ("l026_representation_theory.atp", "L026"),
    ("l027_homological_algebra.atp", "L027"),
    ("l028_commutative_algebra.atp", "L028"),
    ("l029_algebraic_geometry.atp", "L029"),
    ("l030_number_theory.atp", "L030"),
    ("l031_functional_analysis.atp", "L031"),
    ("l032_operator_algebras.atp", "L032"),
    ("l033_stochastic_processes.atp", "L033"),
    ("l034_information_theory.atp", "L034"),
    ("l035_quantum_mechanics.atp", "L035"),
    ("l036_combinatorics.atp", "L036"),
    ("l037_graph_theory.atp", "L037"),
    ("l038_number_theory.atp", "L038"),
    ("l039_representation_theory.atp", "L039"),
    ("l040_homological_algebra.atp", "L040"),
    ("l041_neural_networks.atp", "L041"),
    ("l042_attention_mechanisms.atp", "L042"),
    ("l043_ml_optimization.atp", "L043"),
    ("l044_reinforcement_learning.atp", "L044"),
    ("l045_bayesian_inference.atp", "L045"),
    ("l046_statistical_learning_theory.atp", "L046"),
    ("l047_optimization_ml.atp", "L047"),
    ("l048_neural_network_theory.atp", "L048"),
    ("l049_dynamical_systems.atp", "L049"),
    ("l050_control_theory.atp", "L050"),
    ("l302_kernel_of_kernels.atp", "L302"),
    ("l901_lambda_constitution.atp", "L901"),
];

/// Compile a single .atp source through the full pipeline and return the verdict.
fn compile_and_check(source: &str, filename: &str) -> (OmegaVerdict, usize) {
    // Phase 1: Lex
    let tokens = tokenize(source);
    let lex_errors: Vec<_> = tokens.iter().filter(|t| t.token.is_err()).collect();
    assert!(
        lex_errors.is_empty(),
        "[{}] Lexer produced {} error(s): {:?}",
        filename,
        lex_errors.len(),
        lex_errors
            .iter()
            .map(|t| t.span.clone())
            .collect::<Vec<_>>()
    );

    // Phase 2: Parse
    let module = parse(&tokens).unwrap_or_else(|e| {
        panic!(
            "[{}] Parse failed: {} (span: {:?})",
            filename, e.message, e.span
        )
    });

    // Phase 3: Boundary Check
    let mut symbols = SymbolTable::from_module(&module);
    let result = check_boundaries(&module, &mut symbols);
    if !result.obstructions.is_empty() {
        println!("[{}] Obstructions:", filename);
        for obs in &result.obstructions {
            println!("  {}", obs.message);
        }
    }
    (result.verdict, result.obstructions.len())
}

#[test]
fn test_textbook_all_files_diamond() {
    let mut failures: Vec<String> = Vec::new();
    let mut successes = 0;

    for (filename, lambda_id) in EXPECTED_FILES {
        let path = format!("{}/{}", TEXTBOOK_DIR, filename);
        let source = match std::fs::read_to_string(&path) {
            Ok(s) => s,
            Err(e) => {
                failures.push(format!(
                    "{} ({}): FILE NOT FOUND — {}",
                    lambda_id, filename, e
                ));
                continue;
            }
        };

        let (verdict, obstruction_count) = compile_and_check(&source, filename);

        if verdict == OmegaVerdict::Diamond {
            successes += 1;
            eprintln!(
                "  [PASS] {} ({}) — Diamond (0 obstructions)",
                lambda_id, filename
            );
        } else {
            let msg = format!(
                "{} ({}): verdict = {:?}, obstructions = {}",
                lambda_id, filename, verdict, obstruction_count
            );
            failures.push(msg.clone());
            eprintln!("  [FAIL] {}", msg);
        }
    }

    eprintln!(
        "\n  Textbook results: {}/{} Diamond, {} failures",
        successes,
        EXPECTED_FILES.len(),
        failures.len()
    );

    assert!(
        failures.is_empty(),
        "\n{} textbook file(s) did NOT achieve Diamond verdict:\n  - {}",
        failures.len(),
        failures.join("\n  - ")
    );
}

/// Verify that the textbook directory contains all expected files.
#[test]
fn test_textbook_directory_completeness() {
    let dir = std::path::Path::new(TEXTBOOK_DIR);
    assert!(
        dir.exists(),
        "Textbook directory does not exist: {}",
        TEXTBOOK_DIR
    );

    for (filename, lambda_id) in EXPECTED_FILES {
        let path = dir.join(filename);
        assert!(
            path.exists(),
            "Missing textbook file for {}: {}",
            lambda_id,
            path.display()
        );
    }
}

/// Verify that every .atp file in the textbook directory is accounted for.
/// This catches orphaned files not in the expected list.
#[test]
fn test_textbook_no_orphaned_files() {
    let dir = std::path::Path::new(TEXTBOOK_DIR);
    if !dir.exists() {
        return; // Covered by completeness test
    }

    let expected_set: std::collections::HashSet<&str> =
        EXPECTED_FILES.iter().map(|(f, _)| *f).collect();

    let entries: Vec<_> = std::fs::read_dir(dir)
        .expect("Failed to read textbook directory")
        .filter_map(|e| e.ok())
        .filter(|e| e.path().extension().map_or(false, |ext| ext == "atp"))
        .collect();

    for entry in &entries {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        assert!(
            expected_set.contains(name_str.as_ref()),
            "Orphaned .atp file not in EXPECTED_FILES: {{}}",
            name_str
        );
    }
}

// ─── Per-Tier Smoke Tests ────────────────────────────────────────────────────
// These provide quick feedback on individual tiers without running the full suite.

#[test]
fn test_textbook_tier1_l001_to_l007() {
    for (filename, lambda_id) in &EXPECTED_FILES[0..7] {
        let path = format!("{}/{}", TEXTBOOK_DIR, filename);
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("[{{}}] Cannot read {{}}: {{}}", lambda_id, path, e));
        let (verdict, _) = compile_and_check(&source, filename);
        assert_eq!(
            verdict,
            OmegaVerdict::Diamond,
            "[{{}}] {{}} did not achieve Diamond",
            lambda_id,
            filename
        );
    }
}

#[test]
fn test_textbook_tier2_l008_to_l010() {
    for (filename, lambda_id) in &EXPECTED_FILES[7..10] {
        let path = format!("{}/{}", TEXTBOOK_DIR, filename);
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("[{{}}] Cannot read {{}}: {{}}", lambda_id, path, e));
        let (verdict, _) = compile_and_check(&source, filename);
        assert_eq!(
            verdict,
            OmegaVerdict::Diamond,
            "[{{}}] {{}} did not achieve Diamond",
            lambda_id,
            filename
        );
    }
}

#[test]
fn test_textbook_tier3_l011_to_l015() {
    for (filename, lambda_id) in &EXPECTED_FILES[10..15] {
        let path = format!("{}/{}", TEXTBOOK_DIR, filename);
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("[{{}}] Cannot read {{}}: {{}}", lambda_id, path, e));
        let (verdict, _) = compile_and_check(&source, filename);
        assert_eq!(
            verdict,
            OmegaVerdict::Diamond,
            "[{{}}] {{}} did not achieve Diamond",
            lambda_id,
            filename
        );
    }
}

#[test]
fn test_textbook_tier4_l016_to_l020() {
    for (filename, lambda_id) in &EXPECTED_FILES[15..20] {
        let path = format!("{}/{}", TEXTBOOK_DIR, filename);
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("[{{}}] Cannot read {{}}: {{}}", lambda_id, path, e));
        let (verdict, _) = compile_and_check(&source, filename);
        assert_eq!(
            verdict,
            OmegaVerdict::Diamond,
            "[{{}}] {{}} did not achieve Diamond",
            lambda_id,
            filename
        );
    }
}
