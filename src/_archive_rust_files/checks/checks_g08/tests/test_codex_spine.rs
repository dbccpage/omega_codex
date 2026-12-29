//! The Codex spine page stays in step with the DAG and its own data file.
use checks_g08::codex_spine as gen;
use checks_g08::pyjson::J;
use codex_check_common::repo_path;

fn loaded() -> (J, J) {
    gen::load().unwrap()
}

#[test]
fn test_spine_file_has_no_defects() {
    let (spine, dag) = loaded();
    assert_eq!(gen::problems(&spine, &dag), Vec::<String>::new());
}

#[test]
fn test_seven_rungs_each_with_an_exit_test() {
    let (spine, _) = loaded();
    let rungs = spine["rungs"].as_arr().unwrap();
    let keys: Vec<&str> = rungs.iter().map(|r| r["key"].as_str().unwrap()).collect();
    assert_eq!(keys, ["R1", "R2", "R3", "R4", "R5", "R6", "R7"]);
    for r in rungs {
        for field in ["exit_test", "forced", "admitted", "missing"] {
            assert!(!r[field].as_str().unwrap().trim().is_empty(), "{:?} {field}", r["key"]);
        }
    }
}

/// Node ids of the form DER-n, OWE-n, IMG-n, TFQ-n standing as whole words in `text`.
fn node_ids(text: &str) -> Vec<String> {
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    for prefix in ["DER-", "OWE-", "IMG-", "TFQ-"] {
        for (i, _) in text.match_indices(prefix) {
            if text[..i].chars().next_back().is_some_and(is_word) {
                continue;
            }
            let rest = &text[i + prefix.len()..];
            let digits = rest.chars().take_while(|c| c.is_ascii_digit()).count();
            if digits > 0 && !rest[digits..].chars().next().is_some_and(is_word) {
                out.push(format!("{prefix}{}", &rest[..digits]));
            }
        }
    }
    out
}

#[test]
fn test_every_node_id_named_in_a_rung_text_exists() {
    assert_eq!(node_ids("see DER-12, xDER-3, OWE-7a and (TFQ-0537)."), ["DER-12", "TFQ-0537"]);
    let (spine, dag) = loaded();
    let known: Vec<&str> = dag["nodes"].as_arr().unwrap().iter().map(|n| n["id"].as_str().unwrap()).collect();
    for r in spine["rungs"].as_arr().unwrap() {
        let text = ["forced", "admitted", "missing"].map(|f| r[f].as_str().unwrap()).join(" ");
        for node in node_ids(&text) {
            assert!(known.contains(&node.as_str()), "{:?} {node}", r["key"]);
        }
    }
}

#[test]
fn test_page_is_current() {
    let (spine, dag) = loaded();
    let page = std::fs::read_to_string(repo_path(gen::PAGE)).unwrap().replace("\r\n", "\n");
    assert!(
        page == gen::render(&spine, &dag).unwrap(),
        "dag/derivations/08_spine/codex_spine.md is out of date; run generate_codex_spine"
    );
}

#[test]
fn test_unsorted_node_is_listed_not_refused() {
    let (spine, mut dag) = loaded();
    let extra = checks_g08::jobj! { "id" => "DER-99999", "bucket" => "DERIVED" };
    dag.get_mut("nodes").unwrap().as_arr_mut().unwrap().push(extra);
    assert_eq!(gen::problems(&spine, &dag), Vec::<String>::new());
    let page = gen::render(&spine, &dag).unwrap();
    assert!(page.split("## Unsorted").nth(1).unwrap().contains("DER-99999"));
}

#[test]
fn test_assignment_to_a_missing_node_is_a_defect() {
    let (mut spine, dag) = loaded();
    spine.get_mut("assignments").unwrap().set("DER-99999", "R1");
    assert!(!gen::problems(&spine, &dag).is_empty());
}

#[test]
fn test_check_mode_passes() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_generate_codex_spine")).arg("--check").output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
