//! Counts the successor and a historical Rust slice. Numbers come from the
//! files and from `representative_report`. They are not a Kolmogorov claim.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::experiments::{
    complete_k4, experiment_receipts, representative_report, symmetry_cut,
};

const STEMS: &[&str] = &[
    "orbit_reduction.rs",
    "coend_sign.rs",
    "cohomological.rs",
    "kan_finite.rs",
    "fock_compress.rs",
    "gauge_operad.rs",
    "cptp_proof_engine.rs",
    "sbe.rs",
    "magic_gap.rs",
    "reactor.rs",
    "kolmogorov.rs",
    "habit_crystallizer.rs",
    "tower.rs",
];

const ENCODING: &str = "\
Encoding: UTF-8 Rust source. A line is one record whether it ends in LF or CRLF. \
A file is non-generated when no comment line and no hash line marks it with @generated, and it is not under target/. \
Historical files are those whose file name equals one of the charter mechanism stems or ends with __stem. \
A duplicated mathematical construction is an extra file whose newline-normalized text matches another scanned file. \
A macro is a trimmed line that starts with macro_rules!. The successor defines none and has no build script, so no macro-expanded copy is added. \
Identical public function names are not counted as duplicates. \
An executable operation is a trimmed line that starts with `pub fn `. \
External mathematical dependencies are non-std use-roots in historical files, and [dependencies] keys in the successor Cargo.toml. \
Adapter cost counts lines in successor sources other than main.rs and measure.rs whose text contains an external-crate or archive token. The measurement command's default historical path is not an adapter. \
Verified mathematical relationships are theorem declarations in the Lean file, counted only when the supplied log names _V0Sign, contains EXIT:0, and contains no error line. Historical Lean was not checked, so that side stays 0. \
Computation costs are operation counts returned by the running functions on K4 and the held-out repair. \
Exact Kolmogorov complexity is not claimed.";

struct Slice {
    files: usize,
    lines: usize,
    operations: usize,
    duplicate_extras: usize,
    external_deps: usize,
    macro_rules: usize,
}

fn matches_stem(name: &str) -> bool {
    STEMS.iter().any(|stem| name == *stem || name.ends_with(&format!("__{stem}")))
}

fn walk_rs(root: &Path, filter_stems: bool, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name == "target" || name == ".git" {
                continue;
            }
            walk_rs(&path, filter_stems, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if !filter_stems || matches_stem(name) {
                out.push(path);
            }
        }
    }
}

fn normalize(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn generated_stamp(raw: &str) -> bool {
    raw.lines().any(|line| {
        let trimmed = line.trim_start();
        let stamp = trimmed.starts_with("//")
            || trimmed.starts_with("/*")
            || trimmed.starts_with('#');
        stamp && trimmed.contains("@generated")
    })
}

fn operation_line(line: &str) -> bool {
    line.trim_start().starts_with("pub fn ")
}

fn macro_line(line: &str) -> bool {
    line.trim_start().starts_with("macro_rules!")
}

fn slice_of(files: &[std::path::PathBuf]) -> Slice {
    let mut hashes: BTreeMap<String, usize> = BTreeMap::new();
    let mut deps: BTreeMap<String, ()> = BTreeMap::new();
    let mut lines = 0usize;
    let mut operations = 0usize;
    let mut macro_rules = 0usize;
    let mut kept = 0usize;
    for path in files {
        let Ok(raw) = fs::read_to_string(path) else {
            continue;
        };
        if generated_stamp(&raw) {
            continue;
        }
        kept += 1;
        let text = normalize(&raw);
        *hashes.entry(text.clone()).or_insert(0) += 1;
        for line in text.lines() {
            lines += 1;
            let trimmed = line.trim_start();
            if operation_line(line) {
                operations += 1;
            }
            if macro_line(line) {
                macro_rules += 1;
            }
            if let Some(rest) = trimmed.strip_prefix("use ") {
                let root = rest.split([':', ' ', ';']).next().unwrap_or("");
                if !root.is_empty()
                    && !matches!(root, "std" | "core" | "alloc" | "crate" | "super" | "self")
                {
                    deps.insert(root.to_string(), ());
                }
            }
        }
    }
    let duplicate_extras = hashes.values().map(|c| c.saturating_sub(1)).sum();
    Slice {
        files: kept,
        lines,
        operations,
        duplicate_extras,
        external_deps: deps.len(),
        macro_rules,
    }
}

fn cargo_dep_count(cargo_toml: &Path) -> usize {
    let Ok(text) = fs::read_to_string(cargo_toml) else {
        return 0;
    };
    let mut in_deps = false;
    let mut count = 0usize;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_deps = trimmed == "[dependencies]";
            continue;
        }
        if in_deps && !trimmed.is_empty() && !trimmed.starts_with('#') && trimmed.contains('=') {
            count += 1;
        }
    }
    count
}

fn adapter_lines(files: &[std::path::PathBuf]) -> usize {
    let mut count = 0usize;
    for path in files {
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name == "main.rs" || name == "measure.rs" {
            continue;
        }
        let Ok(raw) = fs::read_to_string(path) else {
            continue;
        };
        for line in raw.lines() {
            if line.contains("omega_epistemic")
                || line.contains("nalgebra")
                || line.contains("pyo3")
                || line.contains("_ow")
            {
                count += 1;
            }
        }
    }
    count
}

fn test_count(tests_dir: &Path) -> usize {
    let mut files = Vec::new();
    walk_rs(tests_dir, false, &mut files);
    let mut count = 0usize;
    for path in files {
        let Ok(raw) = fs::read_to_string(path) else {
            continue;
        };
        count += raw.matches("#[test]").count();
    }
    count
}

fn verified_lean(lean_src: Option<&Path>, lean_log: Option<&str>) -> usize {
    let Some(log) = lean_log else {
        return 0;
    };
    let failed = log.lines().any(|line| line.contains("error:"))
        || !log.contains("_V0Sign")
        || !log.contains("EXIT:0");
    if failed {
        return 0;
    }
    let Some(path) = lean_src else {
        return 0;
    };
    let Ok(text) = fs::read_to_string(path) else {
        return 0;
    };
    text.lines()
        .filter(|line| line.trim_start().starts_with("theorem "))
        .count()
}

pub fn measure_report(
    historical: &Path,
    package_root: &Path,
    lean_log: Option<&str>,
) -> String {
    let mut historical_files = Vec::new();
    walk_rs(historical, true, &mut historical_files);
    let hist = slice_of(&historical_files);
    let src = package_root.join("src");
    let mut successor_files = Vec::new();
    walk_rs(&src, false, &mut successor_files);
    let succ = slice_of(&successor_files);
    let deps = cargo_dep_count(&package_root.join("Cargo.toml"));
    let adapters = adapter_lines(&successor_files);
    let tests = test_count(&package_root.join("tests"));
    let historical_tests = {
        let mut count = 0usize;
        for path in &historical_files {
            let Ok(raw) = fs::read_to_string(path) else {
                continue;
            };
            count += raw.matches("#[test]").count();
        }
        count
    };
    let lean_text = lean_log.and_then(|path| fs::read_to_string(path).ok());
    let lean = verified_lean(
        Some(&package_root.join("lean").join("_V0Sign.lean")),
        lean_text.as_deref(),
    );
    let cut = symmetry_cut(&complete_k4());
    let report = representative_report();
    let (basis_ops, naive_ops) = match &cut {
        Ok(cut) => (cut.basis_ops.to_string(), cut.naive_ops.to_string()),
        Err(_) => ("unavailable".to_string(), "unavailable".to_string()),
    };
    let (reuse, fresh) = match &report {
        Ok(r) => (
            r.held_out_reuse_ops.to_string(),
            r.uncrystallized_ops.to_string(),
        ),
        Err(_) => ("unavailable".to_string(), "unavailable".to_string()),
    };
    let _ = experiment_receipts();
    format!(
        "\
Rust source files\thistorical={}\treconstructed={}
Non-generated Rust source lines\thistorical={}\treconstructed={}
Distinct executable operations\thistorical={}\treconstructed={}
Duplicated mathematical constructions\thistorical={}\treconstructed={}
External mathematical dependencies\thistorical={}\treconstructed={}
Supported test cases\thistorical={historical_tests}\treconstructed={}
Verified mathematical relationships\thistorical=0\treconstructed={}
Computation cost on common fixtures\thistorical=naive_simple_cycle_ops:{}\treconstructed=basis_ops:{} held_out_reuse_ops:{} uncrystallized_ops:{}
Cost of reconstruction adapters\thistorical=0\treconstructed={}
macro_rules in successor\t{}
{ENCODING}
",
        hist.files,
        succ.files,
        hist.lines,
        succ.lines,
        hist.operations,
        succ.operations,
        hist.duplicate_extras,
        succ.duplicate_extras,
        hist.external_deps,
        deps,
        tests,
        lean,
        naive_ops,
        basis_ops,
        reuse,
        fresh,
        adapters,
        succ.macro_rules,
    )
}
