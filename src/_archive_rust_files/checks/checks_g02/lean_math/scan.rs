//! Index the bytes of one regular Lean source in an immutable Git tree.
use super::{
    compile_reviewed, compiler_at, generate, git, lean, output, registered_locations_at,
    resolve_revision, sha256_hex, text, Group, Result, TempDir, REVIEWED,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::Path};

pub(super) fn blob_at(revision: &str, path: &str) -> Result<Option<String>> {
    let row = git(&[
        "ls-tree",
        "--full-tree",
        "-z",
        revision,
        "--",
        &format!(":(top,literal){path}"),
    ])?;
    if row.is_empty() {
        return Ok(None);
    }
    let (entry, name) = std::str::from_utf8(&row)?
        .trim_end_matches('\0')
        .split_once('\t')
        .ok_or("malformed Git tree entry")?;
    let fields: Vec<_> = entry.split(' ').collect();
    match fields.as_slice() {
        ["100644" | "100755", "blob", oid] if name == path => Ok(Some((*oid).into())),
        _ => Err(format!("expected a regular Git blob at {path}").into()),
    }
}

fn source_pin(revision: &str, source: &Path) -> Result<Value> {
    for parent in source.ancestors().skip(1) {
        let pin_path = parent.join("lean-toolchain");
        let path = pin_path
            .to_str()
            .ok_or("invalid toolchain path")?
            .replace('\\', "/");
        if let Some(oid) = blob_at(revision, &path)? {
            let pin = text(git(&["cat-file", "blob", &oid])?)?;
            return Ok(json!({"path": path, "pin": pin}));
        }
    }
    Err("missing root lean-toolchain".into())
}

fn translation(status: &str, reason: &str) -> Value {
    json!({"status": status, "reason": reason})
}

fn syntax_status(row: &Value) -> Result<Value> {
    let kind = row["kind"].as_str().ok_or("missing declaration kind")?;
    if kind == "Lean.Parser.Command.theorem" {
        return Ok(translation("proof", "theorem"));
    }
    if kind != "Lean.Parser.Command.definition" {
        return Ok(translation("unsupported", kind));
    }
    let modifiers = row["modifiers"]
        .as_array()
        .ok_or("missing declaration modifiers")?;
    for modifier in modifiers {
        if let Some(flag @ ("noncomputable" | "unsafe" | "partial" | "meta")) = modifier.as_str() {
            return Ok(translation("unsupported", flag));
        }
    }
    // A noncomputable section permits ordinary computable definitions as well.
    if row["section_modifiers"]
        .as_array()
        .ok_or("missing section modifiers")?
        .iter()
        .any(|m| m == "meta")
    {
        return Ok(translation("unsupported", "meta section"));
    }
    Ok(translation(
        "unreviewed",
        "outside the reviewed translation registry",
    ))
}

// Only run the compiler/exporter on the same reviewed source the generator accepts.
fn checked_statuses(
    dir: &Path,
    group: &Group,
    source: &[u8],
    rows: &[Value],
    catalog_revision: Option<&str>,
) -> Result<BTreeMap<String, Value>> {
    compile_reviewed(dir, group, source)?;
    let last = group
        .declarations
        .last()
        .ok_or("empty reviewed translation group")?;
    let checked = generate::translate(dir, group, last.0)?;
    let mut statuses = BTreeMap::new();
    let evidence = catalog_revision
        .map(|rev| super::catalog::mapping_evidence(rev, group, &checked))
        .transpose()?;
    for equation in checked.equations {
        let name = equation["name"].as_str().ok_or("missing exported name")?;
        if !rows
            .iter()
            .any(|row| row["name"] == name && row["kind"] == "Lean.Parser.Command.definition")
        {
            return Err(format!("reviewed definition missing from source index: {name}").into());
        }
        let mut status = json!({"status":"supported", "rust_function":equation["rust_function"]});
        if let Some(evidence) = &evidence {
            status["evidence"] = evidence.clone();
            status["export"] = equation.clone();
            status["rust_symbol"] = json!(format!(
                "{}::{}",
                group.rust_module,
                equation["rust_function"]
                    .as_str()
                    .ok_or("missing Rust function")?
            ));
        }
        statuses.insert(name.into(), status);
    }

    // Probe the other definitions against the very same elaborated equation fragment.
    // Names are passed as data. Only registered symbols can receive a supported status.
    let mut candidates = Vec::new();
    for row in rows {
        let name = row["name"].as_str().ok_or("missing source name")?;
        if !statuses.contains_key(name) && syntax_status(row)?["status"] == "unreviewed" {
            candidates.push(name);
        }
    }
    if !candidates.is_empty() {
        fs::write(dir.join("names.json"), serde_json::to_vec(&candidates)?)?;
        let driver = format!(
            "import Lean\nimport {}\n{}\n{}\n#eval probeDefinitions `{}\n",
            group.module,
            include_str!("Export.lean"),
            include_str!("Probe.lean"),
            group.module
        );
        fs::write(dir.join("Probe.lean"), driver)?;
        let out = String::from_utf8(output(lean(dir).arg("Probe.lean"))?)?;
        let results: Vec<Option<String>> = serde_json::from_str(&out)?;
        if results.len() != candidates.len() {
            return Err("incomplete equation probe".into());
        }
        for (name, error) in candidates.into_iter().zip(results) {
            if let Some(reason) = error {
                let mut status = translation("unsupported", &reason);
                if catalog_revision.is_some() {
                    status["equation_probe"] = json!("rejected");
                }
                statuses.insert(name.into(), status);
            } else if catalog_revision.is_some() {
                statuses.insert(
                    name.into(),
                    json!({"status":"unreviewed", "equation_probe":"accepted",
                    "reason":"equations accepted; no registered Rust mapping"}),
                );
            }
        }
    }
    Ok(statuses)
}

fn index(requested_revision: &str, path: &str) -> Result<Value> {
    if !path.ends_with(".lean")
        || path.contains('\\')
        || Path::new(path).is_absolute()
        || path.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return Err("expected a repository-relative .lean path with slash separators".into());
    }
    let revision = resolve_revision(requested_revision)?;
    let oid =
        blob_at(&revision, path)?.ok_or_else(|| format!("no tracked file {path} at {revision}"))?;
    let source = git(&["cat-file", "blob", &oid])?;
    std::str::from_utf8(&source)?;
    let package_pin = source_pin(&revision, Path::new(path))?;
    let scratch = TempDir::new("lean-math-index-")?;
    let dir = scratch.path().canonicalize()?;
    let compiler = compiler_at(&revision, &dir)?;
    fs::write(dir.join("Source.lean"), &source)?;
    fs::write(
        dir.join("Scan.lean"),
        include_str!("../../../../../governance/lean/math_ownership/Scan.lean"),
    )?;
    let raw = output(lean(&dir).args(["--run", "Scan.lean", "index", "Source.lean"]))?;
    let input = Source {
        revision: &revision,
        path,
        oid: &oid,
        bytes: &source,
        package_pin: &package_pin,
    };
    assemble(input, &compiler, &dir, serde_json::from_slice(&raw)?, false)
}

pub(super) struct Source<'a> {
    pub revision: &'a str,
    pub path: &'a str,
    pub oid: &'a str,
    pub bytes: &'a [u8],
    pub package_pin: &'a Value,
}

pub(super) fn assemble(
    input: Source<'_>,
    compiler: &super::Compiler,
    dir: &Path,
    mut parsed: Value,
    catalog: bool,
) -> Result<Value> {
    let Source {
        revision,
        path,
        oid,
        bytes,
        package_pin,
    } = input;
    let digest = sha256_hex(bytes);
    if parsed["path"] != "Source.lean"
        || !parsed["imports"].is_array()
        || !parsed["implicit_init"].is_boolean()
        || !parsed["diagnostics"].is_array()
    {
        return Err(format!(
            "incomplete parser response for {path}: {}",
            parsed["read_error"]
        )
        .into());
    }
    let errors = parsed["stock_parser_errors"]
        .as_u64()
        .ok_or("missing parser error count")?;
    let gaps = parsed["unindexed"]
        .as_array()
        .ok_or("missing unindexed commands")?;
    let complete = errors == 0 && gaps.is_empty();
    let parse = json!({"status": if complete {"complete"} else {"partial"}, "error_count":errors,
        "diagnostics":parsed["diagnostics"], "unindexed_commands":gaps});
    let rows = parsed["declarations"]
        .as_array_mut()
        .ok_or("missing declarations")?;
    let group = REVIEWED
        .iter()
        .find(|group| group.sources.iter().any(|s| s.path == path));
    let module = group.map(|g| g.module);
    let source_review = match group {
        Some(g) if g.sha256 != digest => "digest_mismatch",
        Some(g) if registered_locations_at(revision, g)?.len() != 1 => "ambiguous_paths",
        Some(_) => "reviewed",
        None => "unreviewed",
    };
    let mut statuses = BTreeMap::new();
    if let Some(g) = group.filter(|_| source_review == "reviewed" && complete) {
        statuses = checked_statuses(dir, g, bytes, rows, catalog.then_some(revision))?;
    }
    for row in rows {
        let name = row["name"].as_str().ok_or("missing declaration name")?;
        row["translation"] = match statuses.remove(name) {
            Some(status) => status,
            None => syntax_status(row)?,
        };
    }
    Ok(json!({
        "schema": "lean_math.declaration_index.v1",
        "source": {"revision":revision,"path":path,"git_blob":oid,"sha256":digest,"registered_module":module,
            "review":source_review,"package_toolchain":package_pin,
            "imports":parsed["imports"], "implicit_init":parsed["implicit_init"]},
        "compiler":compiler.record(),
        "parse":parse, "declarations": parsed["declarations"]
    }))
}

pub(super) fn run(revision: &str, path: &str, check: Option<&Path>) -> Result<()> {
    let canonical = serde_json::to_string_pretty(&index(revision, path)?)? + "\n";
    if let Some(expected) = check {
        if fs::read(expected)? != canonical.as_bytes() {
            return Err(format!("declaration index differs from {}", expected.display()).into());
        }
    }
    print!("{canonical}");
    Ok(())
}
