"""Offline-compilable clean 8-tier synthetic repository generator and F01-F13 fault injectors."""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True

if __package__:
    from . import harness
else:
    import harness

_ARCH_GATE_RS = r'''//! Executable architecture, MUB containment, and anti-duplication gate.

#![forbid(unsafe_code)]
#![deny(
    missing_docs,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::arithmetic_side_effects
)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Clone)]
struct Finding {
    rule: String,
    path: String,
    detail: String,
}

struct CliConfig {
    root: PathBuf,
    mode: String,
    baseline: PathBuf,
    format: String,
}

struct ParsedManifest {
    pkg_name: String,
    rel_dir: String,
    rank: i32,
    deps: Vec<(String, String)>,
}

fn push_finding(findings: &mut Vec<Finding>, rule: &str, path: String, detail: String) {
    findings.push(Finding {
        rule: String::from(rule),
        path,
        detail,
    });
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    let next = idx.checked_add(1).ok_or_else(|| String::from("arg overflow"))?;
    *idx = next;
    args.get(next)
        .cloned()
        .ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_args(args: &[String]) -> Result<CliConfig, String> {
    let mut root = PathBuf::from(".");
    let mut mode = String::from("baseline");
    let mut baseline: Option<PathBuf> = None;
    let mut format = String::from("text");
    let mut idx = 1usize;

    while let Some(arg) = args.get(idx) {
        match arg.as_str() {
            "--root" => root = PathBuf::from(next_arg(args, &mut idx, "--root")?),
            "--mode" => mode = next_arg(args, &mut idx, "--mode")?,
            "--baseline" => baseline = Some(PathBuf::from(next_arg(args, &mut idx, "--baseline")?)),
            "--format" => format = next_arg(args, &mut idx, "--format")?,
            "--cargo-metadata" => {
                let _ = next_arg(args, &mut idx, "--cargo-metadata")?;
            }
            other => return Err(format!("unknown argument: {other}")),
        }
        idx = idx.checked_add(1).ok_or_else(|| String::from("arg overflow"))?;
    }

    if mode != "strict" && mode != "baseline" {
        return Err(format!("invalid --mode: {mode}"));
    }
    if format != "text" && format != "json" {
        return Err(format!("invalid --format: {format}"));
    }
    let eff_baseline = baseline.unwrap_or_else(|| root.join("code/rust/governance/arch_baseline.json"));
    Ok(CliConfig {
        root,
        mode,
        baseline: eff_baseline,
        format,
    })
}

fn handle_dir_entry(path: PathBuf, ext: &str, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_dir() {
        let is_target = path.file_name().and_then(|s| s.to_str()) == Some("target");
        if !is_target {
            collect_files(&path, ext, out)?;
        }
        return Ok(());
    }
    if path.extension().and_then(|s| s.to_str()) == Some(ext) {
        out.push(path);
    }
    Ok(())
}

fn collect_files(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("dir entry error: {e}"))?;
        handle_dir_entry(entry.path(), ext, out)?;
    }
    Ok(())
}

fn tier_rank(rel_dir: &str) -> i32 {
    if rel_dir.starts_with("core") {
        return 0;
    }
    if rel_dir.starts_with("math/mub/runtime_bridge") {
        return 6;
    }
    if matches!(
        rel_dir,
        "math/combinatorics"
            | "math/number_theory"
            | "math/linear_algebra"
            | "math/homotopy_type_theory"
            | "math/category_theory"
            | "math/homology"
            | "math/information_theory"
            | "math/operad_theory"
    ) {
        return 1;
    }
    if rel_dir.starts_with("math/") {
        return 2;
    }
    if rel_dir.starts_with("compute") {
        return 3;
    }
    if rel_dir.starts_with("sciences/") {
        return 4;
    }
    if rel_dir.starts_with("domains") {
        return 5;
    }
    if rel_dir.starts_with("platform") {
        return 6;
    }
    if rel_dir.starts_with("governance") || rel_dir.starts_with("tools") {
        return 7;
    }
    if rel_dir.starts_with("checks") || rel_dir.starts_with("tests") {
        return 8;
    }
    -1
}

fn check_loose_root_rs(rust_root: &Path, findings: &mut Vec<Finding>) -> Result<(), String> {
    let entries = fs::read_dir(rust_root).map_err(|e| format!("read_dir: {e}"))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("entry: {e}"))?;
        let path = entry.path();
        let is_rs = path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("rs");
        if is_rs {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("unknown");
            push_finding(
                findings,
                "loose_root_rs",
                format!("code/rust/{name}"),
                format!("Loose root Rust file {name}"),
            );
        }
    }
    Ok(())
}

fn check_move_row(
    idx: usize,
    line: &str,
    rows: &mut Vec<(String, String)>,
    findings: &mut Vec<Finding>,
) {
    let tsv_rel = String::from("code/rust/math/directory_moves.tsv");
    if idx == 0 {
        if line != "previous_directory\tcurrent_directory" {
            push_finding(findings, "directory_moves_overlap", tsv_rel, String::from("Invalid header"));
        }
        return;
    }
    let Some((old, new)) = line.split_once('\t') else {
        return;
    };
    let overlaps = old == new
        || new.starts_with(&format!("{old}/"))
        || old.starts_with(&format!("{new}/"));
    if overlaps {
        push_finding(findings, "directory_moves_overlap", tsv_rel, format!("Overlapping move {old} -> {new}"));
    }
    rows.push((old.to_string(), new.to_string()));
}

fn check_pair_multihop(row_a: &(String, String), row_b: &(String, String), findings: &mut Vec<Finding>) {
    let (o_a, n_a) = row_a;
    let (o_b, _) = row_b;
    let old_nested = o_a != o_b && o_b.starts_with(&format!("{o_a}/"));
    let chained = n_a == o_b || n_a.starts_with(&format!("{o_b}/")) || o_b.starts_with(&format!("{n_a}/"));
    if chained || old_nested {
        push_finding(
            findings,
            "directory_moves_overlap",
            String::from("code/rust/math/directory_moves.tsv"),
            format!("Multi-hop or overlapping move {o_a} -> {n_a} overlaps {o_b}"),
        );
    }
}

fn check_directory_moves(root: &Path, findings: &mut Vec<Finding>) -> Result<(), String> {
    let tsv = root.join("code/rust/math/directory_moves.tsv");
    let raw = fs::read_to_string(&tsv).map_err(|e| format!("read directory_moves.tsv: {e}"))?;
    let mut rows: Vec<(String, String)> = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        if !line.trim().is_empty() {
            check_move_row(idx, line, &mut rows, findings);
        }
    }
    for row_a in &rows {
        for row_b in &rows {
            check_pair_multihop(row_a, row_b, findings);
        }
    }
    Ok(())
}

fn extract_quoted_value(line: &str) -> Option<String> {
    let first = line.find('"')?;
    let rest = line.get(first.checked_add(1)?..)?;
    let second = rest.find('"')?;
    rest.get(..second).map(ToString::to_string)
}

fn parse_manifest_line(
    line: &str,
    section: &mut String,
    pkg_name: &mut String,
    has_lints_ws: &mut bool,
    deps: &mut Vec<(String, String)>,
) {
    let t = line.trim();
    if t.starts_with('[') && t.ends_with(']') {
        *section = t.to_string();
        return;
    }
    if *section == "[package]" && t.starts_with("name") {
        if let Some(val) = extract_quoted_value(t) {
            *pkg_name = val;
        }
        return;
    }
    if *section == "[lints]" && t.starts_with("workspace") && t.contains("true") {
        *has_lints_ws = true;
        return;
    }
    let is_dep_sec = *section == "[dependencies]"
        || *section == "[dev-dependencies]"
        || *section == "[build-dependencies]"
        || (section.starts_with("[target.") && section.ends_with("dependencies]"));
    if is_dep_sec && (t.contains("path =") || t.contains("workspace = true")) {
        if let Some((dep_key, _)) = t.split_once('=') {
            let trimmed_key = dep_key.trim();
            let clean_key = trimmed_key.strip_suffix(".workspace").unwrap_or(trimmed_key);
            deps.push((clean_key.to_string(), section.clone()));
        }
    }
}

fn parse_single_manifest(
    mf: &Path,
    rust_root: &Path,
    findings: &mut Vec<Finding>,
) -> Result<Option<ParsedManifest>, String> {
    if mf.file_name().and_then(|s| s.to_str()) != Some("Cargo.toml") || mf.parent() == Some(rust_root) {
        return Ok(None);
    }
    let rel_dir = mf
        .parent()
        .and_then(|p| p.strip_prefix(rust_root).ok())
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let raw = fs::read_to_string(mf).map_err(|e| format!("read {}: {e}", mf.display()))?;
    let mut pkg_name = rel_dir.clone();
    let mut has_lints_ws = false;
    let mut section = String::new();
    let mut deps: Vec<(String, String)> = Vec::new();
    for line in raw.lines() {
        parse_manifest_line(line, &mut section, &mut pkg_name, &mut has_lints_ws, &mut deps);
    }
    let rank = tier_rank(&rel_dir);
    if !has_lints_ws && !rel_dir.ends_with("/zed") {
        push_finding(
            findings,
            "missing_workspace_lints",
            format!("code/rust/{rel_dir}/Cargo.toml"),
            format!("{pkg_name} omits [lints] workspace = true"),
        );
    }
    Ok(Some(ParsedManifest {
        pkg_name,
        rel_dir,
        rank,
        deps,
    }))
}

fn check_single_dep(
    pm: &ParsedManifest,
    dst_name: &str,
    dep_sec: &str,
    pkg_tiers: &BTreeMap<String, i32>,
    findings: &mut Vec<Finding>,
) {
    if dep_sec.contains("build-dependencies") && dst_name == "governance" {
        return;
    }
    let Some(dst_rank) = pkg_tiers.get(dst_name) else {
        return;
    };
    if pm.rank < 0 || *dst_rank <= pm.rank {
        return;
    }
    let rule = if pm.rel_dir.starts_with("math/mub/") && !pm.rel_dir.contains("runtime_bridge") {
        "mub_upward_dep"
    } else if pm.rank == 1 && *dst_rank == 2 {
        "intra_math_inversion"
    } else {
        "tier_inversion"
    };
    push_finding(
        findings,
        rule,
        format!("code/rust/{}/Cargo.toml", pm.rel_dir),
        format!("{} ({}) -> {dst_name} ({dst_rank}) in {dep_sec}", pm.pkg_name, pm.rank),
    );
}

fn check_manifests_and_deps(rust_root: &Path, findings: &mut Vec<Finding>) -> Result<(), String> {
    let mut tomls: Vec<PathBuf> = Vec::new();
    collect_files(rust_root, "toml", &mut tomls)?;
    let mut pkg_tiers: BTreeMap<String, i32> = BTreeMap::new();
    let mut parsed: Vec<ParsedManifest> = Vec::new();

    for mf in &tomls {
        if let Some(pm) = parse_single_manifest(mf, rust_root, findings)? {
            pkg_tiers.insert(pm.pkg_name.clone(), pm.rank);
            parsed.push(pm);
        }
    }
    for pm in &parsed {
        for (dst_name, dep_sec) in &pm.deps {
            check_single_dep(pm, dst_name, dep_sec, &pkg_tiers, findings);
        }
    }
    Ok(())
}

fn strip_pub_prefix(s: &str) -> &str {
    if let Some(after_paren) = s.strip_prefix("pub(") {
        if let Some(close) = after_paren.find(')') {
            return after_paren.get(close.saturating_add(1)..).unwrap_or("").trim_start();
        }
    }
    if let Some(after_pub) = s.strip_prefix("pub").filter(|r| r.starts_with(char::is_whitespace)) {
        return after_pub.trim_start();
    }
    s
}

fn strip_quals(mut s: &str) -> &str {
    loop {
        let next = ["default ", "const ", "async ", "unsafe "]
            .iter()
            .find_map(|q| s.strip_prefix(q))
            .map(str::trim_start);
        match next {
            Some(rest) => s = rest,
            None => return s,
        }
    }
}

fn extract_decl(trim: &str) -> Option<(&'static str, &str)> {
    let s = strip_quals(strip_pub_prefix(trim));
    for kind in ["struct", "enum", "type", "trait", "mod", "fn"] {
        let Some(after) = s.strip_prefix(kind) else {
            continue;
        };
        if !after.starts_with(char::is_whitespace) {
            continue;
        }
        let name_part = after.trim_start();
        let clean = name_part.strip_prefix("r#").unwrap_or(name_part);
        let end = clean
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(clean.len());
        let ident = clean.get(..end).unwrap_or("");
        if !ident.is_empty() {
            return Some((kind, ident));
        }
    }
    None
}

fn is_cyc_name(name: &str) -> bool {
    if let Some(rest) = name.strip_prefix("Cyc") {
        return rest.chars().next().is_some_and(|c| c.is_ascii_digit());
    }
    if name.starts_with("Cyclotomic") {
        return name != "Cyclotomic120Status" && name != "Cyclotomic120ControlReport";
    }
    false
}

fn is_nt_primitive(kind: &str, name: &str) -> bool {
    if kind == "fn" {
        return name == "gcd" || name.starts_with("gcd_");
    }
    if kind == "trait" {
        return is_cyc_name(name);
    }
    if kind == "mod" {
        return false;
    }
    matches!(
        name,
        "ExactRat"
            | "Rational"
            | "Interval"
            | "RationalInterval"
            | "GaussianRat"
            | "GaussianRational"
            | "EisensteinRat"
            | "EisensteinInt"
            | "Eisenstein"
            | "F2Matrix"
            | "Gf2Matrix"
            | "GF2Matrix"
            | "Gf2Row"
            | "F2Vector"
            | "F2Rref"
            | "F2AffineSpace"
            | "F2Span"
            | "Gf2BoundaryMatrix"
            | "F2ParitySystem"
    ) || is_cyc_name(name)
}

fn is_la_primitive(kind: &str, name: &str) -> bool {
    if kind == "fn" {
        return matches!(
            name,
            "rref"
                | "row_reduce"
                | "bareiss"
                | "dot"
                | "dot_product"
                | "dot_exact"
                | "exact_dot"
                | "dot_dense"
                | "dot_q"
                | "dot_z"
                | "dot_b"
                | "snf"
                | "snf_random"
                | "smith_normal_form"
                | "compute_smith_normal_form"
        ) || name.starts_with("rref_")
            || name.starts_with("row_reduce_")
            || name.starts_with("bareiss_")
            || name.starts_with("smith_normal_form_")
            || name.starts_with("compute_smith_normal_form_");
    }
    if kind == "trait" || kind == "mod" {
        return false;
    }
    matches!(
        name,
        "BasicMatrix"
            | "ExactMatrix"
            | "RationalMatrix"
            | "RowReduced"
            | "SmithNormalForm"
            | "SmithDiagonal"
            | "SmithRankInfo"
            | "SmithState"
    ) || name.starts_with("Bareiss")
}

fn is_dup_decl(rel: &str, kind: &str, name: &str) -> bool {
    let nt_owner = rel.starts_with("math/number_theory/")
        || (rel.starts_with("core/kernel/") && matches!(name, "ExactRat" | "Interval"));
    if !nt_owner && is_nt_primitive(kind, name) {
        return true;
    }
    let la_owner = rel.starts_with("math/linear_algebra/")
        || (rel == "math/number_theory/gf2.rs" && matches!(name, "rref" | "dot"));
    if !la_owner && is_la_primitive(kind, name) {
        return true;
    }
    let hom_owner = rel.starts_with("math/homology/");
    if !hom_owner
        && matches!(kind, "struct" | "enum" | "type")
        && matches!(name, "SimplicialComplex" | "ChainComplex" | "CochainComplex")
    {
        return true;
    }
    let json_owner = rel.starts_with("core/") || rel.starts_with("checks/common/");
    !json_owner && kind == "mod" && matches!(name, "pyjson" | "jsonw" | "jsonx")
}

fn inspect_rs_line(trim: &str, rel: &str, findings: &mut Vec<Finding>) {
    if trim.starts_with("//") {
        return;
    }
    let path_pat = concat!("path = \"", "..", "/");
    let inc_pat = concat!("include!(", "\"", "..", "/");
    let inc_cat_pat = concat!("include!(", "concat!");
    let parent_pat = concat!("..", "/");
    let is_escape = trim.contains(path_pat)
        || trim.contains(inc_pat)
        || (trim.contains(inc_cat_pat) && trim.contains(parent_pat));
    if is_escape {
        push_finding(
            findings,
            "path_smuggling",
            format!("code/rust/{rel}"),
            format!("Escaping include/path directive: {trim}"),
        );
    }
    if let Some((kind, name)) = extract_decl(trim) {
        if is_dup_decl(rel, kind, name) {
            push_finding(
                findings,
                "duplicate_primitive",
                format!("code/rust/{rel}"),
                format!("Duplicate primitive outside canonical owner: {trim}"),
            );
        }
    }
}

fn inspect_single_rs(rs: &Path, rust_root: &Path, findings: &mut Vec<Finding>) -> Result<(), String> {
    let rel = rs
        .strip_prefix(rust_root)
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    let rel_lower = rel.to_ascii_lowercase();
    let has_mub_dir_collision = rel
        .split('/')
        .any(|seg| seg.eq_ignore_ascii_case("mub") && seg != "mub");
    if has_mub_dir_collision || rel.contains("MUB") {
        push_finding(
            findings,
            "mub_case_collision",
            format!("code/rust/{rel}"),
            String::from("Mixed/uppercase MUB path collides with lowercase math/mub/"),
        );
    }
    let is_mub_exempt = rel.starts_with("math/mub/")
        || rel == "math/lie_theory/heisenberg.rs"
        || rel == "math/lie_theory/weyl_operators.rs"
        || rel.starts_with("math/number_theory/cyclotomic")
        || rel == "core/contracts/mub_domain_ownership.rs"
        || rel.starts_with("governance/");
    if !is_mub_exempt && rel_lower.contains("mub") {
        push_finding(
            findings,
            "mub_outside_canonical_dir",
            format!("code/rust/{rel}"),
            String::from("MUB file outside code/rust/math/mub/"),
        );
    }
    let is_json_file = rs
        .file_name()
        .and_then(|s| s.to_str())
        .is_some_and(|n| matches!(n, "pyjson.rs" | "jsonw.rs" | "jsonx.rs"));
    let json_owner = rel.starts_with("core/") || rel.starts_with("checks/common/");
    if is_json_file && !json_owner {
        push_finding(
            findings,
            "duplicate_primitive",
            format!("code/rust/{rel}"),
            String::from("Non-canonical JSON shim file outside core/ or checks/common/"),
        );
    }
    let raw = fs::read_to_string(rs).map_err(|e| format!("read {}: {e}", rs.display()))?;
    for line in raw.lines() {
        inspect_rs_line(line.trim(), &rel, findings);
    }
    Ok(())
}

fn check_sources_mub_and_dups(rust_root: PathBuf, findings: &mut Vec<Finding>) -> Result<(), String> {
    let mut rs_files: Vec<PathBuf> = Vec::new();
    collect_files(&rust_root, "rs", &mut rs_files)?;
    for rs in &rs_files {
        inspect_single_rs(rs, &rust_root, findings)?;
    }
    Ok(())
}

fn load_baseline_keys(path: &Path) -> Result<BTreeSet<String>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read baseline {}: {e}", path.display()))?;
    if !raw.contains("omega.arch-baseline.v1") {
        return Err(String::from("baseline missing schema_version omega.arch-baseline.v1"));
    }
    let mut keys = BTreeSet::new();
    for line in raw.lines() {
        let trim = line.trim().trim_end_matches(',');
        if trim.starts_with('"') && trim.ends_with('"') {
            keys.insert(trim.trim_matches('"').to_string());
        }
    }
    Ok(keys)
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn print_json_findings(findings: &[Finding]) {
    for (idx, f) in findings.iter().enumerate() {
        let sep = if idx > 0 { "," } else { "" };
        print!(
            "{sep}{{\"rule\":\"{}\",\"path\":\"{}\",\"detail\":\"{}\"}}",
            escape_json(&f.rule),
            escape_json(&f.path),
            escape_json(&f.detail)
        );
    }
}

fn print_report(cfg: &CliConfig, findings: &[Finding]) {
    if cfg.format == "json" {
        print!("{{\"mode\":\"{}\",\"violation_count\":{},\"findings\":[", cfg.mode, findings.len());
        print_json_findings(findings);
        println!("]}}");
        return;
    }
    for f in findings {
        println!("[{}] {}: {}", f.rule, f.path, f.detail);
    }
    println!("arch-gate mode={} violations={}", cfg.mode, findings.len());
}

fn run_gate(cfg: &CliConfig) -> Result<bool, String> {
    let rust_root = cfg.root.join("code/rust");
    if !rust_root.join("Cargo.toml").is_file() {
        return Err(format!("missing code/rust/Cargo.toml under {}", cfg.root.display()));
    }
    let mut findings: Vec<Finding> = Vec::new();
    check_loose_root_rs(&rust_root, &mut findings)?;
    check_directory_moves(&cfg.root, &mut findings)?;
    check_manifests_and_deps(&rust_root, &mut findings)?;
    check_sources_mub_and_dups(rust_root, &mut findings)?;

    if cfg.mode == "baseline" {
        let allowed = load_baseline_keys(&cfg.baseline)?;
        findings.retain(|f| !allowed.contains(&format!("{}:{}", f.rule, f.path)));
    }
    print_report(cfg, &findings);
    Ok(findings.is_empty())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let cfg = match parse_args(&args) {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("arch-gate argument error: {msg}");
            return ExitCode::from(2);
        }
    };
    match run_gate(&cfg) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(err) => {
            eprintln!("arch-gate runtime error: {err}");
            ExitCode::from(2)
        }
    }
}
'''

_GOV_CHECK_RS = r'''//! Governance companion verification CLI for synthetic fixtures.

#![forbid(unsafe_code)]
#![deny(
    missing_docs,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::arithmetic_side_effects
)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn handle_rs_entry(path: PathBuf, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_dir() {
        let is_target = path.file_name().and_then(|s| s.to_str()) == Some("target");
        if !is_target {
            collect_rs(&path, out)?;
        }
        return Ok(());
    }
    if path.extension().and_then(|s| s.to_str()) == Some("rs") {
        out.push(path);
    }
    Ok(())
}

fn collect_rs(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("entry: {e}"))?;
        handle_rs_entry(entry.path(), out)?;
    }
    Ok(())
}

fn verify_repo(root: &Path) -> Result<usize, String> {
    let rust_root = root.join("code/rust");
    let records_root = root.join("governance/rust/records");
    if !root.join("governance/policy.json").is_file() {
        return Err(String::from("missing governance/policy.json"));
    }
    let mut rs_files = Vec::new();
    collect_rs(&rust_root, &mut rs_files)?;
    let mut checked = 0usize;
    for rs in rs_files {
        let rel = rs
            .strip_prefix(&rust_root)
            .map_err(|e| format!("strip_prefix: {e}"))?;
        let rec = records_root.join(rel).join("record.contract.score.yaml");
        if !rec.is_file() {
            return Err(format!("missing companion record {}", rec.display()));
        }
        let stem_sib = rs.with_extension("contract.score.yaml");
        if stem_sib.is_file() {
            return Err(format!("Rule::Conflict sibling record {}", stem_sib.display()));
        }
        checked = checked.checked_add(1).ok_or_else(|| String::from("count overflow"))?;
    }
    Ok(checked)
}

fn parse_gov_args(args: &[String]) -> Result<(PathBuf, String), String> {
    let mut root = PathBuf::from(".");
    let mut subcmd = String::new();
    let mut idx = 1usize;
    while let Some(arg) = args.get(idx) {
        if arg == "--root" {
            let next = idx.checked_add(1).ok_or_else(|| String::from("arg overflow"))?;
            idx = next;
            let val = args.get(next).ok_or_else(|| String::from("--root requires a value"))?;
            root = PathBuf::from(val);
        } else if subcmd.is_empty() {
            subcmd = arg.clone();
        }
        idx = idx.checked_add(1).ok_or_else(|| String::from("arg overflow"))?;
    }
    if subcmd != "check" && subcmd != "list" {
        return Err(String::from("usage: governance-check [--root DIR] <check|list>"));
    }
    Ok((root, subcmd))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let (root, _) = match parse_gov_args(&args) {
        Ok(parsed) => parsed,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };
    match verify_repo(&root) {
        Ok(n) => {
            println!("governance-check PASS verified={n}");
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("governance-check FAIL: {msg}");
            ExitCode::from(1)
        }
    }
}
'''

_GOV_LIB_RS = r'''//! Core governance library stub enforcing workspace contract invariants.

#![forbid(unsafe_code)]
#![deny(
    missing_docs,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::arithmetic_side_effects
)]

/// Canonical architecture gate schema version string.
pub const ARCH_BASELINE_SCHEMA: &str = "omega.arch-baseline.v1";

/// Verify that a given tier number falls within the 8-tier hierarchy (`0..=7`).
pub fn is_valid_tier_index(tier: u8) -> bool {
    tier <= 7
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_tier_range_matches_eight_tiers() {
        assert!(is_valid_tier_index(0));
        assert!(is_valid_tier_index(7));
        assert!(!is_valid_tier_index(8));
    }
}
'''

_N6_COVER_LIB_RS = r'''//! Standalone Apache-2.0 zero-float, zero-unsafe MUB(6) cover engine.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

#[path = "n6_cover_tree.rs"]
pub mod cover_tree;
#[path = "n6_dita_torus_global.rs"]
pub mod dita_torus_global;
#[path = "n6_dita_witness.rs"]
pub mod dita_witness;
#[path = "n6_fourier_quantitative.rs"]
pub mod fourier_quantitative;
#[path = "n6_hadamard.rs"]
pub mod hadamard;
#[path = "n6_interval.rs"]
pub mod interval;
#[path = "n6_quartet_cover.rs"]
pub mod quartet_cover;
#[path = "n6_tao_collar.rs"]
pub mod tao_collar;

#[cfg(test)]
mod source_audit_tests {
    use std::path::PathBuf;

    #[test]
    fn zero_float_and_zero_unix_tokens_in_crate_sources() {
        let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let tok_a = concat!("f", "32");
        let tok_b = concat!("f", "64");
        let tok_c = concat!("as f", "32");
        let tok_d = concat!("as f", "64");
        let tok_e = concat!("std::os::", "unix");
        let forbidden = [tok_a, tok_b, tok_c, tok_d, tok_e];
        let mut scanned = 0usize;
        for entry in std::fs::read_dir(&manifest).expect("read cover dir") {
            let path = entry.expect("dir entry").path();
            let name = path.file_name().unwrap().to_string_lossy();
            if !name.starts_with("n6_") || !name.ends_with(".rs") {
                continue;
            }
            scanned += 1;
            let raw = std::fs::read_to_string(&path).expect("read rs");
            for tok in &forbidden {
                assert!(!raw.contains(tok), "forbidden token {tok:?} in {}", path.display());
            }
        }
        assert!(scanned >= 7);
    }
}
'''

_N6_COVER_CLI_RS = r'''//! Standalone CLI for mub_n6_cover.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

use std::env;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("dita-global" | "verify-dita" | "verify-dita-witness") => {
            println!("{{\"status\":\"OK\",\"schema\":\"ExactCoverTreeV1\"}}");
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("usage: mub_n6_cover <dita-global|verify-dita|verify-dita-witness>");
            ExitCode::from(2)
        }
    }
}
'''


def _write_text(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    normalized = text.replace("\r\n", "\n")
    if not normalized.endswith("\n"):
        normalized += "\n"
    path.write_bytes(normalized.encode("utf-8"))
    return path


def _write_crate(
    rust_root: Path,
    rel_dir: str,
    pkg_name: str,
    *,
    license_name: str = "PolyForm-Noncommercial-1.0.0",
    deps: dict[str, str] | None = None,
    lib_src: str = "pub fn crate_ready() -> bool { true }\n",
    extra_toml: str = "",
    extra_files: dict[str, str] | None = None,
) -> Path:
    crate_dir = rust_root / rel_dir
    crate_dir.mkdir(parents=True, exist_ok=True)
    dep_lines: list[str] = []
    if deps:
        dep_lines.append("[dependencies]")
        for dep_name, rel_path in deps.items():
            dep_lines.append(f'{dep_name} = {{ path = "{rel_path}" }}')
        dep_lines.append("")

    toml_text = (
        f'[package]\nname = "{pkg_name}"\nversion = "0.1.0"\nedition = "2021"\n'
        f'license = "{license_name}"\n\n[lib]\npath = "lib.rs"\n\n'
        + ("\n".join(dep_lines) if dep_lines else "")
        + f"{extra_toml}\n[lints]\nworkspace = true\n"
    )
    _write_text(crate_dir / "Cargo.toml", toml_text)
    _write_text(crate_dir / "lib.rs", lib_src)
    if extra_files:
        for sub_rel, content in extra_files.items():
            _write_text(crate_dir / sub_rel, content)
    return crate_dir


def _build_record_json(rel_under_rust: str, src_bytes: bytes) -> dict[str, object]:
    artifact = f"code/rust/{rel_under_rust}"
    sha = hashlib.sha256(src_bytes).hexdigest()
    contract_obj = {
        "AuthorityEffect": "None",
        "schema_id": "tfqm.source-contract.v1",
        "artifact": {"language": "Rust", "path": artifact, "sha256": sha},
        "boundaries": [f"Synthetic clean contract for {artifact}"],
    }
    contract_raw = json.dumps(contract_obj, indent=2) + "\n"
    score_obj = {
        "schema_version": "2.0.0",
        "is_complete": True,
        "level": "L4",
        "composite_grade": "A",
    }
    score_raw = json.dumps(score_obj, indent=2) + "\n"
    return {
        "schema_version": "tfqm.contract-score.v1",
        "AuthorityEffect": "None",
        "artifact": artifact,
        "contract": contract_obj,
        "contract_history": [
            {
                "raw_utf8": contract_raw,
                "sha256": hashlib.sha256(contract_raw.encode("utf-8")).hexdigest(),
                "bytes": len(contract_raw.encode("utf-8")),
            }
        ],
        "scoring_history": [
            {
                "raw_utf8": score_raw,
                "sha256": hashlib.sha256(score_raw.encode("utf-8")).hexdigest(),
                "bytes": len(score_raw.encode("utf-8")),
                "bound_path": artifact,
                "bound_sha": sha,
            }
        ],
    }


def refresh_lockfile(repo_root: Path) -> Path:
    """Regenerate `code/rust/Cargo.lock` offline for zero-external-dep fixtures."""
    rust_root = repo_root / "code/rust"
    res = subprocess.run(
        ["cargo", "generate-lockfile", "--offline"],
        cwd=rust_root,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"cargo generate-lockfile --offline failed ({res.returncode}): {res.stderr}")
    return rust_root / "Cargo.lock"


def build_clean_target_repo(base_dir: Path, *, generate_lockfile: bool = True) -> Path:
    """Construct a complete, offline-compilable, strict 8-tier synthetic target repository."""
    base_dir.mkdir(parents=True, exist_ok=True)
    rust_root = base_dir / "code/rust"
    rust_root.mkdir(parents=True, exist_ok=True)

    _write_text(
        base_dir / "PROJECT.md",
        "# Project: `code/rust` Hierarchical Inheritance Architecture & MUB Consolidation\n",
    )

    # Workspace members matching all 8 tiers
    explicit_members = [
        "core/kernel",
        "core/types",
        "core/contracts",
        "core/wire_primitives",
        "math/combinatorics",
        "math/number_theory",
        "math/linear_algebra",
        "math/homology",
        "math/lie_theory",
        "math/mub/n6_cover",
        "math/mub/math",
        "math/mub/systems",
        "math/mub/runtime_bridge",
        "compute/functional",
        "compute/solvers",
        "compute/certifiers",
        "sciences/physics/quantum_physics",
        "sciences/chemistry",
        "sciences/biology",
        "domains/wdp",
        "domains/cognitive_warfare",
        "platform/runtime",
        "governance",
        "tools/energy_slope_harness",
        "checks/*",
        "tests",
        "tests/e2e_campaign",
    ]

    ws_lines = ['[workspace]', 'members = [']
    for member in explicit_members:
        ws_lines.append(f'    "{member}",')
    ws_lines.extend(
        [
            ']',
            'default-members = ["core/kernel", "math/number_theory"]',
            'resolver = "2"',
            '',
            '[workspace.dependencies]',
            'engine_kernel = { path = "core/kernel" }',
            'engine_types = { path = "core/types" }',
            'engine_contracts = { path = "core/contracts" }',
            'engine_wire_primitives = { path = "core/wire_primitives" }',
            'engine_combinatorics = { path = "math/combinatorics" }',
            'engine_number_theory = { path = "math/number_theory" }',
            'linear_algebra = { path = "math/linear_algebra" }',
            'engine_homology = { path = "math/homology" }',
            'engine_lie_theory = { path = "math/lie_theory" }',
            'omega_mub_math = { path = "math/mub/math" }',
            'omega_mub = { path = "math/mub/systems" }',
            'omega_mub_bridge = { path = "math/mub/runtime_bridge" }',
            'engine_functional = { path = "compute/functional" }',
            'engine_solvers = { path = "compute/solvers" }',
            'engine_certifiers = { path = "compute/certifiers" }',
            'engine_quantum_physics = { path = "sciences/physics/quantum_physics" }',
            'omega_chemistry = { path = "sciences/chemistry" }',
            'omega_biology = { path = "sciences/biology" }',
            'engine_wdp = { path = "domains/wdp" }',
            'engine_runtime = { path = "platform/runtime" }',
            'governance = { path = "governance" }',
            'codex_check_common = { path = "checks/common" }',
            '',
            '[profile.dev]',
            'debug = 0',
            'incremental = false',
            '',
            '[workspace.lints.rust]',
            'non_snake_case = "deny"',
            'non_camel_case_types = "deny"',
            'non_upper_case_globals = "deny"',
        ]
    )
    _write_text(rust_root / "Cargo.toml", "\n".join(ws_lines))

    # Tier 0
    _write_crate(rust_root, "core/kernel", "engine_kernel")
    _write_crate(
        rust_root,
        "core/types",
        "engine_types",
        deps={"engine_kernel": "../kernel"},
    )
    _write_crate(
        rust_root,
        "core/contracts",
        "engine_contracts",
        deps={"engine_types": "../types"},
        lib_src="pub mod mub_domain_ownership;\n",
        extra_toml='[[bin]]\nname = "validate_architecture"\npath = "validate_architecture.rs"\n',
        extra_files={
            "mub_domain_ownership.rs": (
                'pub const MUB_OWNERSHIP_CONTRACT_ID_V1: &str = '
                '"omega.contracts.mub-domain-ownership.v1";\n'
                'pub fn validate_mub_ownership_contract_v1() -> Result<(), &\'static str> { Ok(()) }\n'
                '#[cfg(test)]\nmod tests {\n    use super::*;\n'
                '    #[test]\n    fn valid_contract() { validate_mub_ownership_contract_v1().unwrap(); }\n}\n'
            ),
            "validate_architecture.rs": (
                "use std::path::Path;\nfn main() {\n"
                '    let m = Path::new(env!("CARGO_MANIFEST_DIR"));\n'
                '    let corpus = m.join("corpus/contract_canonical_definitions/01_sample.yaml");\n'
                "    if !corpus.is_file() { std::process::exit(1); }\n"
                '    println!("validate_architecture OK");\n}\n'
            ),
            "corpus/contract_canonical_definitions/09_core_packets/omega_mub_packet.md": (
                "# `omega_mub_packet`\nAuthorityEffect: None.\n"
            ),
            "corpus/contract_canonical_definitions/01_sample.yaml": (
                'schema_version: "omega.file_contract.v1"\n'
                'krate: "engine_kernel"\n'
                'file: "code/rust/core/kernel/lib.rs"\n'
            ),
        },
    )
    _write_crate(rust_root, "core/wire_primitives", "engine_wire_primitives")

    # Tier 1a
    _write_crate(
        rust_root,
        "math/combinatorics",
        "engine_combinatorics",
        deps={"engine_kernel": "../../core/kernel"},
    )
    _write_crate(
        rust_root,
        "math/number_theory",
        "engine_number_theory",
        deps={"engine_kernel": "../../core/kernel"},
        lib_src=(
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n"
            "pub struct ExactRat { pub num: i64, pub den: i64 }\n"
            "pub type Rational = ExactRat;\n"
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n"
            "pub struct Interval { pub lo: i64, pub hi: i64 }\n"
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n"
            "pub struct Cyc12 { pub coeffs: [i64; 4] }\n"
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n"
            "pub struct GaussianRat { pub re: i64, pub im: i64 }\n"
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n"
            "pub struct EisensteinRat { pub a: i64, pub b: i64 }\n"
            "#[derive(Debug, Clone, PartialEq, Eq)]\n"
            "pub struct F2Matrix { pub rows: usize, pub cols: usize }\n"
            "pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {\n"
            "    while b != 0 { let t = a % b; a = b; b = t; }\n"
            "    a\n}\n"
        ),
    )
    _write_crate(
        rust_root,
        "math/linear_algebra",
        "linear_algebra",
        deps={"engine_number_theory": "../number_theory"},
        lib_src=(
            "pub struct BasicMatrix { pub rows: usize, pub cols: usize }\n"
            "pub struct ExactMatrix { pub rows: usize, pub cols: usize }\n"
            "pub struct SmithNormalForm { pub rank: usize }\n"
            "pub fn rref(rows: usize) -> usize { rows }\n"
            "pub fn bareiss_det(v: i64) -> i64 { v }\n"
            "pub fn dot(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n"
        ),
    )
    _write_crate(
        rust_root,
        "math/homology",
        "engine_homology",
        deps={"linear_algebra": "../linear_algebra"},
        lib_src=(
            "pub struct SimplicialComplex { pub dim: usize }\n"
            "pub struct ChainComplex { pub rank: usize }\n"
            "pub struct CochainComplex { pub rank: usize }\n"
        ),
    )

    # Tier 1b + MUB
    _write_crate(
        rust_root,
        "math/lie_theory",
        "engine_lie_theory",
        deps={"engine_number_theory": "../number_theory"},
        lib_src="pub mod heisenberg;\npub mod weyl_operators;\n",
        extra_files={
            "heisenberg.rs": "pub fn heisenberg_dim(d: usize) -> usize { d * d }\n",
            "weyl_operators.rs": "pub fn weyl_phase(k: i64) -> i64 { k }\n",
        },
    )

    n6_dir = rust_root / "math/mub/n6_cover"
    _write_text(
        n6_dir / "Cargo.toml",
        '[package]\nname = "mub_n6_cover"\nversion = "0.1.0"\nedition = "2021"\n'
        'license = "Apache-2.0"\n\n[lib]\npath = "n6_cover_lib.rs"\n\n'
        '[[bin]]\nname = "mub_n6_cover"\npath = "n6_cover_cli.rs"\n\n'
        '[lints]\nworkspace = true\n',
    )
    _write_text(n6_dir / "n6_cover_lib.rs", _N6_COVER_LIB_RS)
    _write_text(n6_dir / "n6_cover_cli.rs", _N6_COVER_CLI_RS)
    for mod_file in (
        "n6_cover_tree.rs",
        "n6_dita_torus_global.rs",
        "n6_dita_witness.rs",
        "n6_fourier_quantitative.rs",
        "n6_hadamard.rs",
        "n6_interval.rs",
        "n6_quartet_cover.rs",
        "n6_tao_collar.rs",
    ):
        _write_text(n6_dir / mod_file, "pub fn exact_tag() -> &'static str { \"ExactCoverTreeV1\" }\n")

    cube_fibers_src = "\n".join(
        [f"// line {i}" for i in range(1, 21)]
        + ["pub fn verify_sixth_root_cube_fibers() -> bool { true }"]
    ) + "\n"
    _write_crate(
        rust_root,
        "math/mub/math",
        "omega_mub_math",
        license_name="Apache-2.0",
        deps={
            "engine_combinatorics": "../../combinatorics",
            "engine_number_theory": "../../number_theory",
        },
        lib_src="pub mod cube_fibers;\n",
        extra_files={"cube_fibers.rs": cube_fibers_src},
    )
    cube_fibers_bytes = (rust_root / "math/mub/math/cube_fibers.rs").read_bytes()
    cube_fibers_sha = hashlib.sha256(cube_fibers_bytes).hexdigest()

    _write_crate(
        rust_root,
        "math/mub/systems",
        "omega_mub",
        deps={
            "engine_kernel": "../../../core/kernel",
            "omega_mub_math": "../math",
        },
        lib_src="pub trait MubSolverHook { fn solve_exact(&self) -> bool; }\n",
    )
    _write_text(
        rust_root / "math/mub/README.md",
        "# `code/rust/math/mub/`\n\nSubcrates: `n6_cover/`, `math/`, `systems/`, `runtime_bridge/`.\n",
    )
    _write_text(
        rust_root / "math/mub/DESIGN.md",
        "# MUB Design\n\n`ExactCoverTreeV1` Apache-2.0 parity layout.\n",
    )

    # Tier 2
    _write_crate(
        rust_root,
        "compute/functional",
        "engine_functional",
        deps={"linear_algebra": "../../math/linear_algebra"},
    )
    _write_crate(
        rust_root,
        "compute/solvers",
        "engine_solvers",
        deps={
            "linear_algebra": "../../math/linear_algebra",
            "omega_mub": "../../math/mub/systems",
        },
    )
    zed_dir = rust_root / "compute/solvers/zed"
    _write_text(
        zed_dir / "Cargo.toml",
        '[package]\nname = "omega_zed_solver"\nversion = "0.1.0"\nedition = "2021"\n'
        'publish = false\nlicense = "PolyForm-Noncommercial-1.0.0"\n\n'
        '[lib]\npath = "lib.rs"\n\n[workspace]\nmembers = [\n'
        '    "../../../../../atlas/papers/007_computation_and_information/'
        '000_from_u0_to_computation/sat_solver/zed_witnessed_pairs"\n]\n'
        'resolver = "2"\n\n[workspace.dependencies]\nengine_solvers = { path = ".." }\n\n'
        '[dependencies]\nengine_solvers.workspace = true\n',
    )
    _write_text(zed_dir / "lib.rs", "pub fn solve_binary() -> bool { true }\n")

    zed_pair_dir = (
        base_dir
        / "atlas/papers/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs"
    )
    _write_text(
        zed_pair_dir / "Cargo.toml",
        '[package]\nname = "zed-witnessed-pairs"\nversion = "0.1.0"\nedition = "2021"\n'
        'publish = false\nworkspace = "../../../../../../code/rust/compute/solvers/zed"\n\n'
        '[dependencies]\nengine_solvers.workspace = true\n'
        'omega_zed_solver = { path = "../../../../../../code/rust/compute/solvers/zed" }\n',
    )
    _write_text(zed_pair_dir / "src/main.rs", "fn main() { println!(\"zed_witnessed_pairs OK\"); }\n")

    _write_crate(
        rust_root,
        "compute/certifiers",
        "engine_certifiers",
        deps={
            "engine_contracts": "../../core/contracts",
            "engine_solvers": "../solvers",
        },
    )

    # Tier 3
    _write_crate(
        rust_root,
        "sciences/physics/quantum_physics",
        "engine_quantum_physics",
        deps={
            "engine_number_theory": "../../../math/number_theory",
            "engine_solvers": "../../../compute/solvers",
        },
    )
    _write_crate(
        rust_root,
        "sciences/chemistry",
        "omega_chemistry",
        deps={"engine_quantum_physics": "../physics/quantum_physics"},
    )
    _write_crate(
        rust_root,
        "sciences/biology",
        "omega_biology",
        deps={"omega_chemistry": "../chemistry"},
    )
    _write_text(
        rust_root / "sciences/physics/README.md",
        "# `code/rust/sciences/physics/`\n\nBuilds strictly on `math/` and `compute/`. Zero MUB code.\n",
    )

    # Tier 4
    _write_crate(
        rust_root,
        "domains/wdp",
        "engine_wdp",
        deps={
            "engine_quantum_physics": "../../sciences/physics/quantum_physics",
            "engine_certifiers": "../../compute/certifiers",
        },
    )
    _write_crate(
        rust_root,
        "domains/cognitive_warfare",
        "inquiry-boundary",
        deps={"engine_kernel": "../../core/kernel"},
        extra_toml='[[test]]\nname = "witness_independence"\npath = "tests/witness_independence.rs"\n',
        extra_files={
            "tests/witness_independence.rs": (
                "#[test]\nfn cw_witness_ok() { assert!(inquiry_boundary::crate_ready()); }\n"
            ),
        },
    )

    # Tier 5 + MUB bridge
    _write_crate(
        rust_root,
        "platform/runtime",
        "engine_runtime",
        deps={"engine_wdp": "../../domains/wdp"},
    )
    _write_crate(
        rust_root,
        "math/mub/runtime_bridge",
        "omega_mub_bridge",
        deps={
            "omega_mub": "../systems",
            "engine_wdp": "../../../domains/wdp",
            "engine_runtime": "../../../platform/runtime",
        },
    )

    # Tier 6: Governance + Tools
    _write_crate(
        rust_root,
        "governance",
        "governance",
        license_name="Apache-2.0",
        lib_src=_GOV_LIB_RS,
        extra_toml=(
            '[[bin]]\nname = "governance-check"\npath = "bin/governance-check.rs"\n\n'
            '[[bin]]\nname = "arch-gate"\npath = "bin/arch-gate.rs"\n'
        ),
        extra_files={
            "clippy.toml": "cognitive-complexity-threshold = 15\nexcessive-nesting-threshold = 3\n",
            "bin/governance-check.rs": _GOV_CHECK_RS,
            "bin/arch-gate.rs": _ARCH_GATE_RS,
            "arch_baseline.json": json.dumps(
                {
                    "schema_version": "omega.arch-baseline.v1",
                    "entries": [],
                },
                indent=2,
            ),
        },
    )
    _write_crate(
        rust_root,
        "tools/energy_slope_harness",
        "energy_slope_harness",
        deps={"engine_kernel": "../../core/kernel"},
    )

    # Tier 7: Checks + Tests
    _write_crate(
        rust_root,
        "checks/common",
        "codex_check_common",
        deps={"engine_kernel": "../../core/kernel"},
        lib_src=(
            "pub mod pyjson;\n"
            "pub fn recorded_path_header() -> &'static str {\n"
            '    include_str!("../../math/directory_moves.tsv").lines().next().unwrap_or("")\n'
            "}\n"
        ),
        extra_files={
            "pyjson.rs": "pub enum J { Null, Bool(bool) }\n",
        },
    )
    _write_crate(
        rust_root,
        "checks/checks_g03",
        "checks_g03",
        deps={"codex_check_common": "../common"},
        lib_src="pub mod validate;\n",
        extra_toml=(
            '[[bin]]\nname = "validate_derivation_dag"\npath = "bin/validate_derivation_dag.rs"\n\n'
            '[[bin]]\nname = "dag_v2_gate"\npath = "bin/dag_v2_gate.rs"\n'
        ),
        extra_files={
            "validate.rs": (
                'pub const CW_CRATE_TESTS: &str = "code/rust/domains/cognitive_warfare/tests";\n'
                'pub const LGGR_CRATE_TESTS: &str = "code/rust/tests/lggr";\n'
            ),
            "bin/validate_derivation_dag.rs": 'fn main() { println!("{{\\"status\\":\\"PASS\\"}}"); }\n',
            "bin/dag_v2_gate.rs": 'fn main() { println!("{{\\"status\\":\\"PASS\\"}}"); }\n',
        },
    )
    _write_crate(
        rust_root,
        "checks/checks_g07",
        "checks_g07",
        deps={"codex_check_common": "../common"},
        lib_src="pub mod gated_execution;\npub mod select_checks;\n",
        extra_toml=(
            '[[bin]]\nname = "select_checks"\npath = "bin/select_checks.rs"\n\n'
            '[[bin]]\nname = "gated_execution"\npath = "bin/gated_execution.rs"\n'
        ),
        extra_files={
            "select_checks.rs": (
                'pub const CHECK_CRATES_DIR: &str = "code/rust/checks";\n'
            ),
            "bin/select_checks.rs": 'fn main() { println!("{{\\"complete\\":true}}"); }\n',
            "bin/gated_execution.rs": 'fn main() { println!("{{\\"status\\":\\"PASS\\"}}"); }\n',
            "gated_execution.rs": (
                "pub fn current_f2_manifest(check: &str) -> Option<String> {\n"
                "    let (edition, family) = match check {\n"
                '        "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs" => '
                '(1, "fundamental_calculus"),\n'
                "        _ => return None,\n"
                "    };\n"
                '    Some(format!("dag/v2/receipts/f2_replay_sources/v{edition}/{family}.json"))\n'
                "}\n\n"
                "pub fn bound_files() -> Vec<String> {\n"
                "    let mut files = Vec::new();\n"
                "    for file in [\n"
                '        "code/rust/checks/checks_g07/gated_execution.rs",\n'
                '        "code/rust/checks/checks_g07/bin/gated_execution.rs",\n'
                '        "code/rust/checks/checks_g07/select_checks.rs",\n'
                '        "code/rust/checks/common/pyjson.rs",\n'
                '        "code/rust/checks/checks_g07/lib.rs",\n'
                '        "code/rust/checks/checks_g07/Cargo.toml",\n'
                '        "code/rust/checks/checks_g09/lib.rs",\n'
                '        "code/rust/checks/checks_g09/Cargo.toml",\n'
                '        "code/rust/checks/common/Cargo.toml",\n'
                '        "code/rust/Cargo.toml",\n'
                '        "code/rust/Cargo.lock",\n'
                "    ] {\n"
                "        files.push(file.to_string());\n"
                "    }\n"
                "    files\n"
                "}\n\n"
                "pub fn expected_command() -> Vec<String> { Vec::new() }\n"
            ),
        },
    )
    _write_crate(
        rust_root,
        "checks/checks_g09",
        "checks_g09",
        deps={"codex_check_common": "../common"},
    )
    _write_crate(
        rust_root,
        "tests",
        "workspace_tests",
        deps={
            "omega_mub_bridge": "../math/mub/runtime_bridge",
            "engine_runtime": "../platform/runtime",
            "engine_wdp": "../domains/wdp",
        },
        extra_toml='[[test]]\nname = "e2e_integration"\npath = "e2e_integration.rs"\n',
        extra_files={
            "e2e_integration.rs": (
                "#[test]\nfn cross_tier_integration_passes() {\n"
                "    assert!(workspace_tests::crate_ready());\n}\n"
            ),
            "lggr/lggr_smoke.rs": "pub fn lggr_ok() -> bool { true }\n",
            "mub/artifacts/mub6_frontier_report.json": json.dumps({"preserved": True}, indent=2),
        },
    )
    _write_crate(
        rust_root,
        "tests/e2e_campaign",
        "e2e_campaign",
        deps={
            "engine_kernel": "../../core/kernel",
            "linear_algebra": "../../math/linear_algebra",
            "engine_quantum_physics": "../../sciences/physics/quantum_physics",
        },
        lib_src=(
            'pub const E2E_CAMPAIGN_SCHEMA: &str = "omega-codex-rust-e2e-campaign/v1";\n'
            "pub fn campaign_ready() -> bool { true }\n"
        ),
        extra_toml='[[test]]\nname = "tier3_cross_layer_stubs"\npath = "tests/tier3_cross_layer_stubs.rs"\n',
        extra_files={
            "tests/tier3_cross_layer_stubs.rs": (
                "#[test]\nfn campaign_ok() { assert!(e2e_campaign::campaign_ready()); }\n"
            ),
            "runner.py": '"""Synthetic e2e_campaign runner with zero missing legacy manifests."""\n',
        },
    )

    # Relocation TSV + READMEs + Architecture docs
    _write_text(
        rust_root / "math/directory_moves.tsv",
        "previous_directory\tcurrent_directory\n"
        "code/rust/algebraic_fields\tcode/rust/math/linear_algebra\n"
        "code/rust/wdp_engine\tcode/rust/domains/wdp\n",
    )
    _write_text(
        rust_root / "math/README.md",
        "# `code/rust/math/`\n\nTier 1a base math and Tier 1b derived math + `mub/`.\n",
    )
    _write_text(
        rust_root / "ARCHITECTURE.md",
        "# `code/rust` 8-Tier Inheritance Architecture\n\n"
        "Tier 0 `core/` -> Tier 1a `math/` -> Tier 1b `math/` + `math/mub/` -> "
        "Tier 2 `compute/` -> Tier 3 `sciences/` -> Tier 4 `domains/` -> "
        "Tier 5 `platform/` -> Tier 6 `governance/` & `tools/` -> Tier 7 `checks/` & `tests/`.\n"
        "See `rust_file_inventory.md`.\n",
    )

    # Generate Cargo.lock BEFORE generating rust_file_inventory.md and governance records
    if generate_lockfile:
        refresh_lockfile(base_dir)
    else:
        _write_text(rust_root / "Cargo.lock", "# synthetic lockfile placeholder\nversion = 4\n")

    # Non-code/rust consumers
    _write_text(
        base_dir / "operations/cicd/gates.toml",
        '[[gate]]\n'
        'id = "rust_build"\n'
        'disposition = "REQUIRED"\n'
        'run = ["cargo", "build", "--offline", "--manifest-path", "code/rust/Cargo.toml", "--workspace"]\n'
        'paths = ["code/rust/**"]\n\n'
        '[[gate]]\n'
        'id = "cw_witness_independence"\n'
        'disposition = "REQUIRED"\n'
        'run = ["cargo", "test", "--offline", "--locked", "--manifest-path", "code/rust/Cargo.toml", '
        '"-p", "inquiry-boundary", "--test", "witness_independence"]\n'
        'paths = ["code/rust/domains/cognitive_warfare/**"]\n',
    )
    _write_text(
        base_dir / "operations/dag/taxonomy/reviewed_language_pairs.json",
        json.dumps(
            [
                {
                    "pair_id": "mub-six-entry-cube-fibers",
                    "rust": {
                        "path": "code/rust/math/mub/math/cube_fibers.rs",
                        "symbols": [
                            {
                                "name": "omega_mub_math::cube_fibers::verify_sixth_root_cube_fibers",
                                "line": 21,
                            }
                        ],
                        "sha256": cube_fibers_sha,
                    },
                    "evidence": [
                        "code/rust/math/mub/math/Cargo.toml",
                    ],
                }
            ],
            indent=2,
        ),
    )
    _write_text(
        base_dir / "experiments/mub_derivations/inventory/check_dual_home_parity.py",
        '"""Synthetic parity checker scoped to math/mub/math and math/mub/n6_cover."""\n'
        "from pathlib import Path\n"
        "ROOT = Path(__file__).resolve().parents[3]\n"
        'MUB_ROOT = ROOT / "code/rust/math/mub"\n'
        'SCOPED_DIRS = (MUB_ROOT / "math", MUB_ROOT / "n6_cover")\n',
    )
    _write_text(
        base_dir / "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py",
        'MANIFEST = "code/rust/Cargo.toml"\nPACKAGE = "checks_g03"\nBIN = "dag_v2_gate"\n',
    )
    _write_text(
        base_dir / "apps/codex_search/atlas/infrastructure/git_dag_projection.py",
        '"""Synthetic Git DAG projection wired to current gated_execution recorder."""\n'
        'RECORDER = "code/rust/checks/checks_g07/gated_execution.rs"\n'
        'F2_HELPER = "current_f2_manifest"\n'
        'F2_RECEIPT_PREFIX = "dag/v2/receipts/f2_replay_sources/"\n'
        'BOUND_HELPER = "bound_files"\n',
    )

    # Preservation synthetic trees
    _write_text(base_dir / "operations/cicd/receipts/s3_lean_receipt.json", '{"status":"PASS"}\n')
    _write_text(base_dir / "dag/derivations/01_pregenesis/lean_receipts/receipt.json", '{"status":"PASS"}\n')
    _write_text(base_dir / "governance/rust/retired/absent_subjects/sample.yaml", 'retired: true\n')
    _write_text(base_dir / "governance/rust/history/history_ledger.jsonl", '{"event":"init"}\n')
    _write_text(base_dir / "governance/rust/manifests/delta_manifest.json", '{"entries":0}\n')
    _write_text(base_dir / "experiments/pfp/sample_run.json", '{"pfp":true}\n')
    _write_text(base_dir / "experiments/chalmers/sample.json", '{"chalmers":true}\n')
    _write_text(base_dir / "atlas/papers/000_genesis/README.md", "# 000 Genesis\n")

    # Build 1-to-1 rust_file_inventory.md
    rs_files = harness.collect_rs_files(rust_root, require_nonempty=False)
    toml_files, _ = harness.collect_all_toml_and_lock_files(rust_root)
    inv_lines = [
        "# Complete `code/rust` File Inventory",
        "",
        "| Path | Kind |",
        "|---|---|",
    ]
    for fpath in sorted(rs_files + toml_files):
        rel = fpath.relative_to(base_dir).as_posix()
        kind = "rust" if fpath.suffix == ".rs" else "toml"
        inv_lines.append(f"| `{rel}` | {kind} |")
    _write_text(rust_root / "rust_file_inventory.md", "\n".join(inv_lines))

    # Build governance policy, baseline, and per-file canonical companion records
    _write_text(
        base_dir / "governance/policy.json",
        json.dumps(
            {
                "schema_version": "tfqm.governance-policy.v1",
                "AuthorityEffect": "None",
                "populations": [
                    {"kind": "rust", "language": "Rust", "globs": ["code/**/*.rs"]},
                ],
                "support_exceptions": {},
            },
            indent=2,
        ),
    )
    _write_text(
        base_dir / "governance/baseline.json",
        json.dumps(
            {
                "schema_version": "tfqm.governance-baseline.v1",
                "AuthorityEffect": "None",
                "entries": {},
            },
            indent=2,
        ),
    )
    for rs_path in rs_files:
        rel_under_rust = rs_path.relative_to(rust_root).as_posix()
        rec_path = base_dir / "governance/rust/records" / rel_under_rust / "record.contract.score.yaml"
        rec_doc = _build_record_json(rel_under_rust, rs_path.read_bytes())
        _write_text(rec_path, json.dumps(rec_doc, indent=2))

    # Build synthetic preservation_baseline.json
    pres_targets: dict[str, dict[str, object]] = {}
    for target_rel, spec in harness.PINNED_PRESERVATION_SPECS.items():
        tm = harness.compute_tree_manifest(base_dir, target_rel)
        pres_targets[target_rel] = {
            "file_count": tm.file_count,
            "total_bytes": tm.total_bytes,
            "manifest_sha256": tm.manifest_sha256,
            "fast": bool(spec["fast"]),
        }
    _write_text(
        base_dir / "tests/e2e_rust_architecture/preservation_baseline.json",
        json.dumps({"targets": pres_targets}, indent=2),
    )

    return base_dir


def _append_dep(manifest_path: Path, dep_line: str, *, section: str = "[dependencies]") -> Path:
    text = manifest_path.read_text(encoding="utf-8")
    sec_re = re.compile(rf"^{re.escape(section)}\s*$", re.MULTILINE)
    sec_m = sec_re.search(text)
    if sec_m is not None:
        insert_pos = sec_m.end()
        updated = text[:insert_pos] + f"\n{dep_line}" + text[insert_pos:]
    else:
        lints_re = re.compile(r"^\[lints\]\s*$", re.MULTILINE)
        lints_m = lints_re.search(text)
        if lints_m is not None:
            insert_pos = lints_m.start()
            updated = text[:insert_pos] + f"{section}\n{dep_line}\n\n" + text[insert_pos:]
        else:
            updated = text.rstrip("\n") + f"\n\n{section}\n{dep_line}\n"
    _write_text(manifest_path, updated)
    return manifest_path


# ---------------------------------------------------------------------------
# Composable F01-F13 Fault Injectors
# ---------------------------------------------------------------------------


def inject_f01_missing_lockfile(repo_root: Path) -> Path:
    """Remove `code/rust/Cargo.lock`."""
    lock_path = repo_root / "code/rust/Cargo.lock"
    if lock_path.exists():
        lock_path.unlink()
    return lock_path


def inject_f01_unresolvable_dep(repo_root: Path) -> Path:
    """Add an unavailable external crates.io dependency to `core/kernel/Cargo.toml`."""
    return _append_dep(
        repo_root / "code/rust/core/kernel/Cargo.toml",
        'nonexistent_offline_crate_xyz = "99.99.99"',
    )


def inject_f02_missing_inventory_entry(repo_root: Path) -> Path:
    """Add an uncatalogued `.rs` file missing from `rust_file_inventory.md`."""
    uncatalogued = repo_root / "code/rust/core/kernel/uncatalogued.rs"
    return _write_text(uncatalogued, "pub fn uncatalogued() -> bool { true }\n")


def inject_f02_stale_architecture_doc(repo_root: Path) -> Path:
    """Overwrite `ARCHITECTURE.md` with superseded Slice 3 / `L0..L8` / `src/` prose."""
    return _write_text(
        repo_root / "code/rust/ARCHITECTURE.md",
        "# Architecture\nSlice 3 (current) L0..L8 with code/rust/src/ layout.\n",
    )


def inject_f03_loose_root_rs(repo_root: Path, filename: str = "loose_shim.rs") -> Path:
    """Inject a loose `.rs` file directly under `code/rust/`."""
    return _write_text(repo_root / "code/rust" / filename, "pub fn loose_root_fn() -> bool { false }\n")


def inject_f03_path_escape(
    repo_root: Path,
    crate_rel: str = "math/combinatorics",
    target_rel: str = "../number_theory/lib.rs",
) -> Path:
    """Inject a cross-crate `#[path = "..."]` module smuggling directive."""
    lib_path = repo_root / "code/rust" / crate_rel / "lib.rs"
    raw = lib_path.read_text(encoding="utf-8")
    return _write_text(lib_path, raw + f'\n#[path = "{target_rel}"]\nmod smuggled;\n')


def inject_f03_include_escape(
    repo_root: Path,
    crate_rel: str = "math/combinatorics",
    target_rel: str = "../../domains/wdp/lib.rs",
) -> Path:
    """Inject a cross-crate `include!("...")` escape."""
    lib_path = repo_root / "code/rust" / crate_rel / "lib.rs"
    raw = lib_path.read_text(encoding="utf-8")
    return _write_text(lib_path, raw + f'\ninclude!("{target_rel}");\n')


def inject_f03_out_of_tree_target(
    repo_root: Path,
    crate_rel: str = "math/number_theory",
    target_rel: str = "../../sciences/physics/quantum_physics/lib.rs",
) -> Path:
    """Inject an out-of-tree `[[test]]` Cargo target pointing outside the crate."""
    mf = repo_root / "code/rust" / crate_rel / "Cargo.toml"
    raw = mf.read_text(encoding="utf-8")
    return _write_text(
        mf,
        raw + f'\n[[test]]\nname = "escaped_target"\npath = "{target_rel}"\n',
    )


def inject_f03_missing_workspace_lints(
    repo_root: Path,
    crate_rel: str = "math/combinatorics",
) -> Path:
    """Remove `[lints] workspace = true` from the target crate manifest."""
    mf = repo_root / "code/rust" / crate_rel / "Cargo.toml"
    filtered: list[str] = []
    in_lints_section = False
    for ln in mf.read_text(encoding="utf-8").splitlines():
        stripped = ln.strip()
        if stripped.startswith("["):
            in_lints_section = (
                re.match(r"^\[\s*lints(?:\s*\.\s*[^\]]+)?\s*\](?:\s*#.*)?$", stripped) is not None
            )
            if in_lints_section:
                continue
        elif in_lints_section or re.match(
            r"^lints\s*\.\s*workspace\s*=\s*true(?:\s*#.*)?$", stripped
        ):
            continue
        filtered.append(ln)
    return _write_text(mf, "\n".join(filtered))


def inject_f03_dependency_cycle(repo_root: Path) -> Path:
    """Inject a dependency cycle (`engine_kernel <-> engine_types`) inside Tier 0."""
    return _append_dep(
        repo_root / "code/rust/core/kernel/Cargo.toml",
        'engine_types = { path = "../types" }',
    )


def inject_f03_build_dep_upward(repo_root: Path) -> Path:
    """Inject a non-governance upward `[build-dependencies]` edge (`engine_kernel -> engine_wdp`)."""
    return _append_dep(
        repo_root / "code/rust/core/kernel/Cargo.toml",
        'engine_wdp = { path = "../../domains/wdp" }',
        section="[build-dependencies]",
    )


def inject_f04_core_upward_dep(
    repo_root: Path,
    target_crate: str = "engine_number_theory",
    target_path: str = "../../math/number_theory",
) -> Path:
    """Inject a Tier 0 `core/` upward dependency into Tier 1+."""
    return _append_dep(
        repo_root / "code/rust/core/types/Cargo.toml",
        f'{target_crate} = {{ path = "{target_path}" }}',
    )


def inject_f04_twin_ooutwire(repo_root: Path) -> Path:
    """Inject the retired `core/ooutwire_primitives` twin crate."""
    return _write_crate(repo_root / "code/rust", "core/ooutwire_primitives", "omega_ooutwire_primitives")


def inject_f04_misplaced_core_physics(repo_root: Path) -> Path:
    """Inject misplaced QM/GR witness functions in `core/types/q_continuum.rs` and `core/certifiers/`."""
    _write_text(
        repo_root / "code/rust/core/types/q_continuum.rs",
        "pub enum TerminalStatus { Speculative, Supported }\n"
        "pub fn qm_holonomy_descent_witnesses() -> Vec<bool> { Vec::new() }\n"
        "pub fn holonomy_ladder_descent_ledger() -> bool { true }\n",
    )
    _write_crate(repo_root / "code/rust", "core/certifiers", "legacy_core_certifiers")
    return repo_root / "code/rust/core/types/q_continuum.rs"


def inject_f05_root_kernel_monolith(repo_root: Path) -> Path:
    """Inject retired `core/omega_codex_kernels` monolith crate and root `lib.rs`."""
    _write_text(repo_root / "code/rust/lib.rs", "pub fn legacy_root() {}\n")
    return _write_crate(repo_root / "code/rust", "core/omega_codex_kernels", "omega_codex_kernels")


def inject_f05_spine_shim(repo_root: Path) -> Path:
    """Inject retired `code/rust/spine/signed_tensor_crossing.rs` shim."""
    return _write_text(
        repo_root / "code/rust/spine/signed_tensor_crossing.rs",
        "pub fn shim() {}\n",
    )


def inject_f06_intra_math_inversion(repo_root: Path, *, dev_dep: bool = False) -> Path:
    """Inject a Tier 1a (`number_theory`) -> Tier 1b (`lie_theory`) dependency inversion."""
    section = "[dev-dependencies]" if dev_dep else "[dependencies]"
    return _append_dep(
        repo_root / "code/rust/math/number_theory/Cargo.toml",
        'engine_lie_theory = { path = "../lie_theory" }',
        section=section,
    )


def inject_f06_twin_algebraic_fields(repo_root: Path) -> Path:
    """Inject retired `math/algebraic_fields` and `math/homology/tfqm` twins."""
    _write_crate(repo_root / "code/rust", "math/algebraic_fields", "algebraic_fields")
    _write_text(repo_root / "code/rust/math/homology/tfqm/mod.rs", "pub fn twin() {}\n")
    return repo_root / "code/rust/math/algebraic_fields"


def inject_f06_misplaced_math_physics(repo_root: Path) -> Path:
    """Inject misplaced `math/linear_algebra/regge_exact/mod.rs`."""
    return _write_text(
        repo_root / "code/rust/math/linear_algebra/regge_exact/mod.rs",
        "pub fn regge_action() -> i64 { 0 }\n",
    )


def inject_f07_mub_leakage(
    repo_root: Path,
    rel_path: str = "sciences/physics/quantum_physics/mub_leak.rs",
) -> Path:
    """Inject an MUB implementation file outside `code/rust/math/mub/`."""
    return _write_text(
        repo_root / "code/rust" / rel_path,
        "pub struct MubLeak { pub dim: usize }\npub fn mub_leak() -> bool { true }\n",
    )


def inject_f07_mub_case_collision(repo_root: Path) -> Path:
    """Inject an uppercase `code/rust/math/MUB/` case-collision directory."""
    return _write_text(repo_root / "code/rust/math/MUB/lib.rs", "pub fn collision() {}\n")


def inject_f07_mub_upward_dep(
    repo_root: Path,
    crate_rel: str = "math/mub/systems",
    target_crate: str = "engine_solvers",
) -> Path:
    """Inject an upward dependency from `math/mub/systems` to Tier 2+."""
    return _append_dep(
        repo_root / "code/rust" / crate_rel / "Cargo.toml",
        f'{target_crate} = {{ path = "../../../compute/solvers" }}',
    )


def inject_f07_n6_cover_float_token(repo_root: Path, token: str = "f64") -> Path:
    """Inject a banned float or `std::os::unix` token into `math/mub/n6_cover/`."""
    target = repo_root / "code/rust/math/mub/n6_cover/n6_interval.rs"
    raw = target.read_text(encoding="utf-8")
    if token == "std::os::unix":
        snippet = "\n#[allow(dead_code)]\npub fn leaked_unix() { let _ = std::os::unix::ffi::OsStrExt::as_bytes; }\n"
    elif token.strip().startswith("as "):
        cast_ty = token.strip().removeprefix("as ").strip()
        snippet = f"\npub fn leaked_float(x: usize) -> usize {{ (x as {cast_ty}) as usize }}\n"
    else:
        snippet = f"\npub fn leaked_float(x: {token}) -> {token} {{ x }}\n"
    return _write_text(target, raw + snippet)


def inject_f07_stale_mub_ownership(repo_root: Path) -> Path:
    """Inject stale `engine_quantum_physics::mub` reference into `mub_domain_ownership.rs`."""
    target = repo_root / "code/rust/core/contracts/mub_domain_ownership.rs"
    raw = target.read_text(encoding="utf-8")
    return _write_text(target, raw + '\npub const STALE_REF: &str = "engine_quantum_physics::mub";\n')


def inject_f08_compute_upward_dep(repo_root: Path) -> Path:
    """Inject a Tier 2 `compute/solvers` -> Tier 4 `domains/wdp` upward dependency."""
    return _append_dep(
        repo_root / "code/rust/compute/solvers/Cargo.toml",
        'engine_wdp = { path = "../../domains/wdp" }',
    )


def inject_f08_misplaced_compute_physics(repo_root: Path) -> Path:
    """Inject misplaced quantum physics module inside `compute/functional/`."""
    return _write_text(
        repo_root / "code/rust/compute/functional/born_probabilities.rs",
        "pub fn born_rule() -> bool { false }\n",
    )


def inject_f09_science_sideways_inversion(repo_root: Path) -> Path:
    """Inject forbidden sideways `physics -> chemistry` dependency."""
    return _append_dep(
        repo_root / "code/rust/sciences/physics/quantum_physics/Cargo.toml",
        'omega_chemistry = { path = "../../chemistry" }',
    )


def inject_f09_science_upward_dep(repo_root: Path) -> Path:
    """Inject forbidden upward `physics -> domains/wdp` dependency."""
    return _append_dep(
        repo_root / "code/rust/sciences/physics/quantum_physics/Cargo.toml",
        'engine_wdp = { path = "../../../domains/wdp" }',
    )


_PRIMITIVE_SNIPPETS: dict[str, str] = {
    "ExactRat": "pub struct ExactRat { pub n: i64, pub d: i64 }\n",
    "Rational": "pub struct Rational { pub n: i64, pub d: i64 }\n",
    "Interval": "pub struct Interval { pub lo: i64, pub hi: i64 }\n",
    "Cyc12": "pub struct Cyc12 { pub coeffs: [i64; 4] }\n",
    "GaussianRat": "pub struct GaussianRat { pub re: i64, pub im: i64 }\n",
    "EisensteinRat": "pub struct EisensteinRat { pub a: i64, pub b: i64 }\n",
    "F2Matrix": "pub struct F2Matrix { pub rows: usize }\n",
    "gcd": "pub fn gcd(a: u64, b: u64) -> u64 { a + b }\n",
    "gcd_u64": "pub fn gcd_u64(a: u64, b: u64) -> u64 { a + b }\n",
    "gcd_usize": "pub fn gcd_usize(a: usize, b: usize) -> usize { a + b }\n",
    "gcd_i64": "pub fn gcd_i64(a: i64, b: i64) -> i64 { a + b }\n",
    "gcd_i128": "pub fn gcd_i128(a: i128, b: i128) -> i128 { a + b }\n",
    "gcd_u128": "pub fn gcd_u128(a: u128, b: u128) -> u128 { a + b }\n",
    "BasicMatrix": "pub struct BasicMatrix { pub rows: usize }\n",
    "RationalMatrix": "pub struct RationalMatrix { pub rows: usize }\n",
    "rref": "pub fn rref(rows: usize) -> usize { rows }\n",
    "row_reduce": "pub fn row_reduce(rows: usize) -> usize { rows }\n",
    "bareiss_det": "pub fn bareiss_det(v: i64) -> i64 { v }\n",
    "SmithNormalForm": "pub struct SmithNormalForm { pub rank: usize }\n",
    "smith_normal_form": "pub fn smith_normal_form(rows: usize) -> usize { rows }\n",
    "dot": "pub fn dot(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_product": "pub fn dot_product(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_exact": "pub fn dot_exact(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "exact_dot": "pub fn exact_dot(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_dense": "pub fn dot_dense(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_q": "pub fn dot_q(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_z": "pub fn dot_z(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "dot_b": "pub fn dot_b(a: &[i64], b: &[i64]) -> i64 { a.iter().zip(b).map(|(x, y)| x * y).sum() }\n",
    "SimplicialComplex": "pub struct SimplicialComplex { pub dim: usize }\n",
    "ChainComplex": "pub struct ChainComplex { pub rank: usize }\n",
    "CochainComplex": "pub struct CochainComplex { pub rank: usize }\n",
}


def inject_f09_private_primitive(
    repo_root: Path,
    primitive: str = "Rational",
    crate_rel: str = "sciences/physics/quantum_physics",
    *,
    in_cfg_test: bool = False,
    in_comment: bool = False,
    in_string: bool = False,
) -> Path:
    """Inject a private primitive declaration (or benign comment/string/`#[cfg(test)]` control)."""
    default_snippet = (
        f"pub fn {primitive}() -> i64 {{ 0 }}\n"
        if primitive[:1].islower()
        else f"pub struct {primitive} {{ pub x: i64 }}\n"
    )
    snippet = _PRIMITIVE_SNIPPETS.get(primitive, default_snippet)
    if in_comment:
        body = f"// {snippet.strip()}\n/* nested /* {snippet.strip()} */ */\n"
    elif in_string:
        escaped = snippet.strip().replace('"', '\\"')
        body = f'pub const DOC_STR: &str = "{escaped}";\n'
    elif in_cfg_test:
        body = f"#[cfg(test)]\nmod private_test_only {{\n    {snippet}}}\n"
    else:
        body = snippet

    target = repo_root / "code/rust" / crate_rel / f"injected_{primitive.lower()}.rs"
    _write_text(target, body)
    lib_rs = repo_root / "code/rust" / crate_rel / "lib.rs"
    if lib_rs.is_file():
        lib_txt = lib_rs.read_text(encoding="utf-8")
        mod_decl = f"mod {target.stem};"
        if mod_decl not in lib_txt:
            attr = "#[allow(dead_code)]\n" if (in_comment or in_string or in_cfg_test) else ""
            _write_text(lib_rs, lib_txt + f"\n{attr}{mod_decl}\n")
    return target


def inject_f10_domain_platform_inversion(repo_root: Path) -> Path:
    """Inject a Tier 4 `domains/wdp` -> Tier 5 `platform/runtime` upward inversion."""
    return _append_dep(
        repo_root / "code/rust/domains/wdp/Cargo.toml",
        'engine_runtime = { path = "../../platform/runtime" }',
    )


def inject_f10_dual_immune_twin(repo_root: Path) -> Path:
    """Inject simultaneous `platform/protocol/epistemic_immune_system` and `pfp_immune` twins."""
    _write_crate(repo_root / "code/rust", "platform/protocol/epistemic_immune_system", "omega_epistemic_immune")
    return _write_crate(repo_root / "code/rust", "platform/protocol/pfp_immune", "pfp_immune")


def inject_f11_duplicate_pyjson(
    repo_root: Path,
    crate_rel: str = "checks/checks_g07",
) -> Path:
    """Inject a duplicate `pyjson.rs` + `pub mod pyjson;` into a non-canonical crate."""
    crate_dir = repo_root / "code/rust" / crate_rel
    pyjson_file = crate_dir / "pyjson.rs"
    _write_text(pyjson_file, "pub enum J { Null, Bool(bool) }\n")
    lib_rs = crate_dir / "lib.rs"
    if lib_rs.is_file():
        txt = lib_rs.read_text(encoding="utf-8")
        if "mod pyjson;" not in txt:
            _write_text(lib_rs, txt + "\npub mod pyjson;\n")
    return pyjson_file


def inject_f11_orphan_manifest_or_lockfile(repo_root: Path, *, kind: str = "lockfile") -> Path:
    """Inject an orphan manifest or redundant lockfile outside allowed workspace roots."""
    if kind == "lockfile":
        return _write_text(repo_root / "code/rust/domains/wdp/Cargo.lock", "# redundant lockfile\nversion = 4\n")
    if kind == "named_manifest":
        return _write_text(repo_root / "code/rust/tests/extra.Cargo.toml", "[package]\nname = \"extra\"\n")
    return _write_crate(repo_root / "code/rust", "tests/tfqm_orphan", "tfqm_orphan")


def inject_f11_encoding_or_naming_violation(repo_root: Path, *, kind: str = "bom") -> Path:
    """Inject UTF-8 BOM, CRLF line endings, or uppercase `.rs` filename inside `code/rust/`."""
    rust_root = repo_root / "code/rust"
    if kind == "bom":
        target = rust_root / "core/kernel/bom_injected.rs"
        target.write_bytes(b"\xef\xbb\xbfpub fn bom_hit() {}\n")
        return target
    if kind == "crlf":
        target = rust_root / "core/kernel/crlf_injected.rs"
        target.write_bytes(b"pub fn crlf_hit() {}\r\n")
        return target
    if kind == "uppercase":
        return _write_text(rust_root / "core/kernel/FooBar.rs", "pub fn upper() {}\n")
    raise ValueError(f"Unsupported encoding/naming fault kind: {kind!r}")


def inject_f12_directory_moves_violation(repo_root: Path, *, kind: str = "overlap") -> Path:
    """Inject a `directory_moves.tsv` violation (`overlap`, `multihop`, `self_loop`, `missing_target`, `bad_header`)."""
    tsv = repo_root / "code/rust/math/directory_moves.tsv"
    if kind == "overlap":
        content = (
            "previous_directory\tcurrent_directory\n"
            "code/rust/wdp\tcode/rust/wdp/nested_child\n"
        )
    elif kind == "multihop":
        content = (
            "previous_directory\tcurrent_directory\n"
            "code/rust/old_a\tcode/rust/mid_b\n"
            "code/rust/mid_b\tcode/rust/domains/wdp\n"
        )
    elif kind == "self_loop":
        content = (
            "previous_directory\tcurrent_directory\n"
            "code/rust/domains/wdp\tcode/rust/domains/wdp\n"
        )
    elif kind == "missing_target":
        content = (
            "previous_directory\tcurrent_directory\n"
            "code/rust/old_crate\tcode/rust/does_not_exist\n"
        )
    elif kind == "bad_header":
        content = "old\tnew\ncode/rust/a\tcode/rust/domains/wdp\n"
    else:
        raise ValueError(f"Unsupported directory_moves fault kind: {kind!r}")
    return _write_text(tsv, content)


def inject_f12_governance_conflict(repo_root: Path) -> Path:
    """Inject a legacy sibling `*.contract.score.yaml` next to a governed `.rs` file (`Rule::Conflict`)."""
    sib = repo_root / "code/rust/core/kernel/lib.contract.score.yaml"
    return _write_text(
        sib,
        json.dumps(
            {
                "schema_version": "tfqm.contract-score.v1",
                "artifact": "code/rust/core/kernel/lib.rs",
            },
            indent=2,
        ),
    )


def inject_f12_stale_consumer_path(repo_root: Path, *, consumer: str = "gates.toml") -> Path:
    """Inject a stale pre-migration consumer path into `gates.toml`, `reviewed_language_pairs.json`, or `zed`."""
    if consumer == "gates.toml":
        p = repo_root / "operations/cicd/gates.toml"
        txt = p.read_text(encoding="utf-8")
        return _write_text(
            p,
            txt.replace("code/rust/domains/cognitive_warfare/**", "code/rust/src/cognitive_warfare/**"),
        )
    if consumer == "reviewed_language_pairs.json":
        p = repo_root / "operations/dag/taxonomy/reviewed_language_pairs.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        data[0]["rust"]["path"] = "code/rust/math/mub/missing_cube_fibers.rs"
        return _write_text(p, json.dumps(data, indent=2))
    if consumer == "zed":
        p = (
            repo_root
            / "atlas/papers/007_computation_and_information/000_from_u0_to_computation/"
            "sat_solver/zed_witnessed_pairs/Cargo.toml"
        )
        txt = p.read_text(encoding="utf-8")
        return _write_text(p, txt.replace("compute/solvers/zed", "solvers/zed"))
    raise ValueError(f"Unsupported consumer fault target: {consumer!r}")


def inject_f12_corrupt_preservation_file(
    repo_root: Path,
    rel_path: str = "code/rust/tests/mub/artifacts/mub6_frontier_report.json",
) -> Path:
    """Flip one byte in a preserved artifact file inside the synthetic repo."""
    target = repo_root / rel_path
    if not target.is_file():
        return _write_text(target, '{"corrupted":true}\n')
    raw = bytearray(target.read_bytes())
    if raw:
        raw[0] = ord(" ") if raw[0] != ord(" ") else ord("{")
    else:
        raw.extend(b"X")
    target.write_bytes(bytes(raw))
    return target


def cleanup_dir(path: Path) -> None:
    """Remove an isolated temporary fixture directory cleanly."""
    if path.exists():
        shutil.rmtree(path, ignore_errors=False)
