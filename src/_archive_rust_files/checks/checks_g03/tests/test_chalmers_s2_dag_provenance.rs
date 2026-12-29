//! Regression tests for Slice 2 (`chalmers-s2-dag-edge-bucket-sync`):
//! 1. `derives` edges require consumed Lean declarations rather than unused compilation imports.
//! 2. Split obligations (`OWE-10710`..`OWE-10712`, `OWE-11005`) are ready in `next_owed::frontier`,
//!    and `DER-16574.holds_on` matches its 6 declared module-header terms.

use checks_g03::next_owed::frontier;
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use std::collections::BTreeSet;

fn strip_lean_comments_and_imports(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut no_block = String::with_capacity(src.len());
    let mut i = 0;
    let mut depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            let ch = src[i..].chars().next().unwrap();
            no_block.push(ch);
            i += ch.len_utf8();
        } else {
            if bytes[i] == b'\n' {
                no_block.push('\n');
            }
            i += 1;
        }
    }
    let mut out = String::with_capacity(no_block.len());
    for line in no_block.lines() {
        let code_part = match line.find("--") {
            Some(pos) => &line[..pos],
            None => line,
        };
        let trimmed = code_part.trim_start();
        if trimmed.starts_with("import ") || trimmed.starts_with("open ") || trimmed.starts_with("namespace ") {
            continue;
        }
        out.push_str(code_part);
        out.push('\n');
    }
    out
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '\''
}

fn extract_declared_names(cleaned: &str) -> BTreeSet<String> {
    let mut defs = BTreeSet::new();
    let decl_kw = ["def", "theorem", "lemma", "structure", "inductive", "abbrev"];
    for line in cleaned.lines() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        for (idx, tok) in tokens.iter().enumerate() {
            if decl_kw.contains(tok) {
                if let Some(raw_name) = tokens.get(idx + 1) {
                    let ident: String = raw_name
                        .chars()
                        .take_while(|c| is_ident_char(*c))
                        .collect();
                    if !ident.is_empty() {
                        defs.insert(ident.clone());
                        if let Some(leaf) = ident.rsplit('.').next() {
                            defs.insert(leaf.to_string());
                        }
                    }
                }
            }
        }
    }
    defs
}

fn extract_word_tokens(cleaned: &str) -> BTreeSet<String> {
    let mut tokens = BTreeSet::new();
    let mut cur = String::new();
    for ch in cleaned.chars() {
        if is_ident_char(ch) {
            cur.push(ch);
        } else if !cur.is_empty() {
            tokens.insert(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        tokens.insert(cur);
    }
    tokens
}

fn consumed_external_decls(source_lean: &str, target_lean: &str) -> BTreeSet<String> {
    let src_clean = strip_lean_comments_and_imports(source_lean);
    let tgt_clean = strip_lean_comments_and_imports(target_lean);
    let src_defs = extract_declared_names(&src_clean);
    let tgt_local_defs = extract_declared_names(&tgt_clean);
    let tgt_tokens = extract_word_tokens(&tgt_clean);

    src_defs
        .into_iter()
        .filter(|name| !tgt_local_defs.contains(name) && tgt_tokens.contains(name))
        .collect()
}

fn reject_unused_import_derives_edge(
    from_id: &str,
    to_id: &str,
    source_lean: &str,
    target_lean: &str,
) -> Result<BTreeSet<String>, String> {
    let consumed = consumed_external_decls(source_lean, target_lean);
    if consumed.is_empty() {
        return Err(format!(
            "Refused derives edge {from_id} -> {to_id}: target imports module without consuming any external declaration"
        ));
    }
    Ok(consumed)
}

#[test]
fn derives_edge_requires_consumed_declaration_not_mere_import() -> Result<(), String> {
    // Negative control: imported provider whose only shared identifier (`dot4`) is a separate local def.
    let unused_provider = "\
        def helperAlpha (x : Int) : Int := x + 1\n\
        def dot4 (u v : Int) : Int := u * v\n";
    let consumer_only_local_dot4 = "\
        import FakeProvider\n\
        -- helperAlpha mentioned in comment only\n\
        def dot4 (a b : Int) : Int := a + b\n\
        theorem main_thm : dot4 1 2 = 3 := rfl\n";
    let err = reject_unused_import_derives_edge(
        "DER-UNUSED",
        "DER-TARGET",
        unused_provider,
        consumer_only_local_dot4,
    )
    .expect_err("unused-import derives edge must be rejected");
    assert!(err.contains("without consuming any external declaration"));

    // Positive control against real Lean modules for DER-16574.
    let src = Source::repo();
    let target = src.read_text("fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean")?;
    let fh = src.read_text("fm/lean/Math/WitnessedDifference/FiniteHermitianization.lean")?;
    let cms = src.read_text("fm/lean/CayleyMengerSchlafli.lean")?;
    let fgo = src.read_text("fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean")?;
    let ncs = src.read_text("fm/lean/Math/WitnessedDifference/NonabelianCurvatureShadow.lean")?;

    assert!(
        !consumed_external_decls(&fh, &target).is_empty(),
        "TFQ-0617 (FiniteHermitianization) must have consumed declarations in MetricInducedReggeHolonomy"
    );
    assert!(
        !consumed_external_decls(&cms, &target).is_empty(),
        "DER-15010 (CayleyMengerSchlafli) must have consumed declarations in MetricInducedReggeHolonomy"
    );
    let fgo_used = consumed_external_decls(&fgo, &target);
    assert!(
        fgo_used.is_empty(),
        "DER-12710 (FiniteGravityObstructions) should have zero consumed external declarations, found: {fgo_used:?}"
    );
    let ncs_used = consumed_external_decls(&ncs, &target);
    assert!(
        ncs_used.is_empty(),
        "DER-14701 (NonabelianCurvatureShadow) should have zero consumed external declarations, found: {ncs_used:?}"
    );

    // Live DAG edge check: spurious arithmetic and unused-import edges absent; consumed edges present.
    let dag = src.read_text("dag/derivation_dag.json").and_then(|t| J::parse(&t))?;
    let edges = dag.g("edges").as_arr().ok_or("missing edges array")?;
    let edge_set: BTreeSet<(String, String, String)> = edges
        .iter()
        .filter_map(|e| {
            Some((
                e.g("from").as_str()?.to_string(),
                e.g("to").as_str()?.to_string(),
                e.g("kind").as_str()?.to_string(),
            ))
        })
        .collect();

    for forbidden in [
        ("DER-16565", "DER-16573", "derives"),
        ("DER-16566", "DER-16573", "derives"),
        ("DER-16568", "DER-16574", "derives"),
        ("DER-16565", "DER-16575", "derives"),
        ("DER-16569", "DER-16575", "derives"),
        ("DER-12710", "DER-16574", "derives"),
        ("DER-14701", "DER-16574", "derives"),
    ] {
        assert!(
            !edge_set.contains(&(forbidden.0.into(), forbidden.1.into(), forbidden.2.into())),
            "forbidden edge still present in DAG: {forbidden:?}"
        );
    }

    for required in [
        ("TFQ-0617", "DER-16574", "derives"),
        ("DER-15010", "DER-16574", "derives"),
        ("DER-13002", "DER-16575", "derives"),
        ("DER-15009", "DER-16575", "derives"),
    ] {
        assert!(
            edge_set.contains(&(required.0.into(), required.1.into(), required.2.into())),
            "required declaration-consumed edge missing from DAG: {required:?}"
        );
    }

    Ok(())
}

#[test]
fn slice2_split_obligations_are_ready_in_next_owed_frontier_and_der16574_terms_match() -> Result<(), String> {
    let src = Source::repo();
    let dag = src.read_text("dag/derivation_dag.json").and_then(|t| J::parse(&t))?;
    let spine = src.read_text("dag/codex_spine.json").and_then(|t| J::parse(&t))?;

    let nodes = dag.g("nodes").as_arr().ok_or("missing nodes array")?;
    let der74 = nodes
        .iter()
        .find(|n| n.g("id").as_str() == Some("DER-16574"))
        .ok_or("missing DER-16574")?;
    let holds_on: BTreeSet<String> = der74
        .g("holds_on")
        .as_arr()
        .ok_or("missing DER-16574.holds_on")?
        .iter()
        .filter_map(|v| v.as_str().map(str::to_string))
        .collect();
    let expected: BTreeSet<String> = [
        "S0_lean_core_host",
        "metric_simplex_edge_table_terms",
        "lorentzian_interval_terms",
        "pythagorean_normal_rotation_terms",
        "hinge_orientation_gluing_terms",
        "clock_phase_calibration_terms",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    assert_eq!(holds_on, expected);

    let fr = frontier(&dag, &spine)?;
    let ready_ids: BTreeSet<String> = fr
        .ready
        .values()
        .flat_map(|rows| rows.iter().map(|r| r.id.clone()))
        .collect();
    for oid in ["OWE-10710", "OWE-10711", "OWE-10712", "OWE-11005"] {
        assert!(
            ready_ids.contains(oid),
            "split obligation {oid} is blocked instead of ready in next_owed frontier"
        );
    }
    Ok(())
}
