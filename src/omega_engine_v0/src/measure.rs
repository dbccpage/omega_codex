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
Verified mathematical relationships are theorem declarations in the Lean file, counted only when the supplied log names _V0Sign, contains EXIT:0, contains no error line, and contains the SHA-256 hex digest of the current lean/_V0Sign.lean bytes. A marker log without that digest counts 0. When the log is absent, verified stays 0. Historical Lean was not checked, so that side stays 0. \
Computation costs are a comparison inside the successor: naive simple-cycle search, fundamental-basis search, crystallized stacked repair, and the uncrystallized mask search, all run here. They are not evidence that a historical archive was compressed. Historical archive cost was not measured. \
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

fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut hash: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut message = data.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in message.chunks(64) {
        let mut words = [0u32; 64];
        for i in 0..16 {
            words[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = words[i - 15].rotate_right(7)
                ^ words[i - 15].rotate_right(18)
                ^ (words[i - 15] >> 3);
            let s1 = words[i - 2].rotate_right(17)
                ^ words[i - 2].rotate_right(19)
                ^ (words[i - 2] >> 10);
            words[i] = words[i - 16]
                .wrapping_add(s0)
                .wrapping_add(words[i - 7])
                .wrapping_add(s1);
        }
        let mut a = hash[0];
        let mut b = hash[1];
        let mut c = hash[2];
        let mut d = hash[3];
        let mut e = hash[4];
        let mut f = hash[5];
        let mut g = hash[6];
        let mut h = hash[7];
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(words[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        hash[0] = hash[0].wrapping_add(a);
        hash[1] = hash[1].wrapping_add(b);
        hash[2] = hash[2].wrapping_add(c);
        hash[3] = hash[3].wrapping_add(d);
        hash[4] = hash[4].wrapping_add(e);
        hash[5] = hash[5].wrapping_add(f);
        hash[6] = hash[6].wrapping_add(g);
        hash[7] = hash[7].wrapping_add(h);
    }
    let mut out = [0u8; 32];
    for (i, value) in hash.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&value.to_be_bytes());
    }
    out
}

/// Lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    sha256(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn verified_lean(lean_src: Option<&Path>, lean_log: Option<&str>) -> usize {
    let Some(log) = lean_log else {
        return 0;
    };
    let Some(path) = lean_src else {
        return 0;
    };
    let Ok(bytes) = fs::read(path) else {
        return 0;
    };
    let digest = sha256_hex(&bytes);
    let failed = log.lines().any(|line| line.contains("error:"))
        || !log.contains("_V0Sign")
        || !log.contains("EXIT:0")
        || !log.contains(&digest);
    if failed {
        return 0;
    }
    let Ok(text) = std::str::from_utf8(&bytes) else {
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
Computation cost on common fixtures\tsuccessor_internal_comparison naive_simple_cycle_ops:{} basis_ops:{} held_out_reuse_ops:{} uncrystallized_ops:{} historical_archive_not_measured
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
