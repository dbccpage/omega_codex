//! Rebuild the compact Lean census from immutable PFP Git objects.
//! Pass a local PFP clone. --emit prints the projection instead of comparing it.
use codex_check_common::repo_root;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    env,
    error::Error,
    fmt::Write as _,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

const PIN: &str = "8050c66900899771766f33e8f5fdd200b7dd9120";
const INFRA: &str = "pfp/infrastructure";
const DATA: &str = "fm/lean/ProofChecks/Reasoning/GradeOne/Remaining/ArchiveData.lean";
type Result<T> = std::result::Result<T, Box<dyn Error>>;

struct Source<'a>(&'a Path);
impl Source<'_> {
    fn git(&self, args: &[&str]) -> Result<Vec<u8>> {
        let out = Command::new("git")
            .arg("-C")
            .arg(self.0)
            .args(args)
            .output()?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).into_owned().into());
        }
        Ok(out.stdout)
    }
    fn blob(&self, path: &str) -> Result<Vec<u8>> {
        self.git(&["show", &format!("{PIN}:{path}")])
    }
    fn text(&self, path: &str) -> Result<String> {
        Ok(String::from_utf8(self.blob(path)?)?)
    }
    fn json(&self, path: &str) -> Result<Value> {
        Ok(serde_json::from_slice(&self.blob(path)?)?)
    }
}

fn string<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v[key]
        .as_str()
        .ok_or_else(|| format!("expected string {key}").into())
}
fn array<'a>(v: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    v[key]
        .as_array()
        .ok_or_else(|| format!("expected array {key}").into())
}
fn field(v: &Value, key: &str) -> Result<u64> {
    v[key]
        .as_u64()
        .ok_or_else(|| format!("expected count {key}").into())
}
fn tag(v: &str, keys: &[&str]) -> Result<usize> {
    keys.iter()
        .position(|s| *s == v)
        .ok_or_else(|| format!("unknown category {v}").into())
}

fn table(out: &mut String, name: &str, rows: &[Vec<u64>]) {
    writeln!(out, "def {name} : List (List Nat) := [").unwrap();
    for (i, r) in rows.iter().enumerate() {
        writeln!(
            out,
            "  {:?}{}",
            r,
            if i + 1 == rows.len() { "]" } else { "," }
        )
        .unwrap();
    }
    out.push('\n');
}

// The legacy checker language is Python. Execute only the registry's digest-checked blobs.
fn stages(src: &Source, out: &mut String) -> Result<()> {
    let base = format!("{INFRA}/adapters/mssn_research");
    let reg = src.json(&format!("{base}/registry.json"))?;
    let pre = src.text(&format!("{base}/checkers/preamble.py"))?;
    let mut jobs = Vec::new();
    let mut rows = Vec::new();
    for c in array(&reg, "checkers")? {
        let mut blobs = Vec::new();
        for (p, h) in [("path", "sha256"), ("fixture_path", "fixture_sha256")] {
            let b = src.blob(&format!("{base}/{}", string(c, p)?))?;
            if format!("{:x}", Sha256::digest(&b)) != string(c, h)? {
                return Err(format!("digest mismatch {}", c[p]).into());
            }
            blobs.push(String::from_utf8(b)?);
        }
        let cases: Value = serde_json::from_str(&blobs[1])?;
        let fixtures = array(&cases, "cases")?;
        let script = if blobs[0].contains("# ---- shared preamble:") {
            blobs[0].clone()
        } else {
            format!("{}\n{}", pre.trim_end_matches('\n'), blobs[0])
        };
        jobs.push(serde_json::json!([script, fixtures]));
        rows.push(vec![field(c, "level")?, fixtures.len() as u64]);
    }
    let runner = r#"
import json
import sys

for source, cases in json.load(sys.stdin):
    namespace = {}
    exec(compile(source, "<pinned checker>", "exec"), namespace)
    for case in cases:
        actual = list(namespace["check"](case["payload"]))
        if actual != case["expected"]:
            raise ValueError((case["id"], actual, case["expected"]))
"#;
    let mut child = Command::new("python3")
        .args(["-I", "-c", runner])
        .stdin(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing pipe")?
        .write_all(&serde_json::to_vec(&jobs)?)?;
    if !child.wait()?.success() {
        return Err("original stage checker disagrees with a fixture".into());
    }
    table(out, "stageCases", &rows);
    Ok(())
}

fn bundles(src: &Source, out: &mut String) -> Result<()> {
    let base = format!("{INFRA}/tower_evidence/level_engine/v2/bundles");
    let index = src.json(&format!("{base}/INDEX.json"))?;
    let mut evidence = Vec::new();
    let mut loss = Vec::new();
    let mut distinct = BTreeSet::new();
    for (id, entry) in index["records"].as_object().ok_or("missing bundle index")? {
        let file = |key: &str, suffix: &str| -> Result<String> {
            Ok(format!(
                "{base}/{}.{suffix}.json",
                string(entry, key)?
                    .strip_prefix("sha256:")
                    .ok_or("invalid bundle reference")?
            ))
        };
        let e = src.json(&file("evidence", "evidence")?)?;
        if string(&e, "challenge_id")? != id
            || e["answer_type_computed"] != e["answer_type_declared"]
            || e["status"] != "EXPECTED"
            || !array(&e, "mismatches")?.is_empty()
        {
            return Err(format!("evidence mismatch at {id}").into());
        }
        let answer = tag(string(&e, "answer_type_computed")?, &["M", "D", "A"])?;
        let ceiling = tag(
            string(&e, "evidence_ceiling")?,
            &[
                "LEAN_HARNESS_BUILD",
                "COMPUTED",
                "LEAN_CITED_FROM_SEALED_REPORT",
            ],
        )?;
        let mut r = vec![answer as u64, ceiling as u64, 0, 0, 0, 0, 0];
        for c in e["clause_census"]
            .as_object()
            .ok_or("missing clauses")?
            .values()
        {
            let k = tag(
                string(c, "census")?,
                &["derivability", "decoded", "apparatus"],
            )?;
            if array(c, "changed_on")?.is_empty() != (k != 0) {
                return Err(format!("changed_on mismatch at {id}").into());
            }
            r[2 + k] += 1;
        }
        if let Some(kinds) = e["extra"]["clause_evidence"].as_object() {
            for v in kinds.values() {
                r[5 + tag(v.as_str().ok_or("bad evidence")?, &["LEAN", "COMPUTED"])?] += 1;
            }
        }
        evidence.push(r);
        let path = file("loss_ledger", "loss")?;
        if distinct.insert(path.clone()) {
            let x = src.json(&path)?;
            let mut counts = vec![0; 4];
            let labels = ["WEAKENED", "PRESERVED", "UNKNOWN", "DROPPED"];
            for f in array(&x, "fields")? {
                counts[tag(string(f, "classification")?, &labels)?] += 1;
            }
            for (i, label) in labels.iter().enumerate() {
                if counts[i] != x["count"][label].as_u64().unwrap_or(0) {
                    return Err(format!("loss fields differ from counts in {path}").into());
                }
            }
            let terms = array(&x, "changed_assumptions")?;
            for line in [
                "the challenge is supplied; no demand for it is derived",
                "values are decided outside the grammar",
            ] {
                counts.push(u64::from(terms.iter().any(|v| v == line)));
            }
            loss.push(counts);
        }
    }
    table(out, "evidenceRows", &evidence);
    table(out, "lossRows", &loss);
    Ok(())
}

fn adapters(src: &Source, out: &mut String) -> Result<()> {
    let base = format!("{INFRA}/tower_research/level_engine/adapters");
    let names =
        String::from_utf8(src.git(&["ls-tree", "--name-only", &format!("{PIN}:{base}")])?)?;
    let mut rows = Vec::new();
    for file in names
        .lines()
        .filter(|n| n.ends_with(".py") && *n != "__init__.py")
    {
        let a = src.text(&format!("{base}/{file}"))?;
        let b = src.text(&format!(
            "{INFRA}/tower_evidence/level_engine/v1/bindings/adapters/{file}"
        ))?;
        let header = concat!(
            "# Research-grade adapter; AuthorityEffect: None; not a production verifier.\n",
            "# Rust port pending; source custody is recorded in the Level Engine migration ledger.\n",
        );
        let stripped = a
            .strip_prefix(header)
            .ok_or_else(|| format!("missing header at {file}"))?;
        let same = b == stripped;
        if !same {
            let old_import = "import_module(\"payload.observer_glue.spec\")";
            let relocated =
                "import_module(__package__.rsplit(\".\", 1)[0] + \".payload.observer_glue.spec\")";
            if file != "T023.py"
                || b.matches(old_import).count() != 1
                || b.replacen(old_import, relocated, 1) != stripped
            {
                return Err(format!("unexpected adapter difference at {file}").into());
            }
        }
        let twin = file.starts_with('T');
        let dropped = a
            .replace("trees' Python", "tree's Python")
            .contains("\"not cited; the replay rests on the tree's Python\", \"DROPPED\"");
        if twin && !dropped {
            return Err(format!("missing dropped source at {file}").into());
        }
        rows.push(vec![
            file[1..file.len() - 3].parse()?,
            u64::from(twin),
            u64::from(same),
            u64::from(dropped),
        ]);
    }
    table(out, "adapterRows", &rows);
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let (emit, path) = match args.as_slice() {
        [p] => (false, p),
        [flag, p] if flag == "--emit" => (true, p),
        _ => return Err("expected [--emit] /path/to/proposal_fidelity_protocol_pfp".into()),
    };
    let src = Source(Path::new(path));
    let bindings = std::fs::read_to_string(
        repo_root().join("dag/derivations/integration/agent3_grade_one_final/pfp-sources.tsv"),
    )?;
    for line in bindings.lines().skip(1) {
        let columns: Vec<_> = line.split('\t').collect();
        let [_, file, digest] = columns.as_slice() else {
            return Err("invalid source manifest row".into());
        };
        if format!("{:x}", Sha256::digest(src.blob(file)?)) != *digest {
            return Err(format!("pinned source digest mismatch for {file}").into());
        }
    }
    let mut out=format!("-- Projection of PFP Git commit {PIN}, generated by check_grade_one_source_census.\nnamespace Reasoning.GradeOne.Remaining.ArchiveData\n\n");
    stages(&src, &mut out)?;
    bundles(&src, &mut out)?;
    adapters(&src, &mut out)?;
    out.push_str("end Reasoning.GradeOne.Remaining.ArchiveData\n");
    if emit {
        print!("{out}");
    } else if out != std::fs::read_to_string(repo_root().join(DATA))? {
        return Err("pinned source differs from the Lean census".into());
    }
    Ok(())
}
