//! Replay the published finite product fixtures through their original Cargo targets.
// The product gate and this registration use the same TSV translator.
#[allow(
    dead_code,
    reason = "the product also exports an independent endpoint oracle"
)]
#[path = "../../../../../atlas/ANA-005-SMPLX/000_simplex_autop/atpu_c5/circuit.rs"]
mod circuit;

use codex_check_common::{repo_root, sha256_hex};
use std::{
    env,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn replay(
    root: &Path,
    package: &str,
    target: &str,
    case: &str,
    ignored: bool,
) -> Result<(), String> {
    let mut cmd = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cmd.current_dir(root)
        .env_remove("OMEGA_S4_REVIEW_RECORD_RECEIPTS")
        .args([
            "test",
            "--locked",
            "--offline",
            "--manifest-path",
            "code/rust/Cargo.toml",
            "-p",
            package,
            "--test",
            target,
            case,
            "--",
            "--exact",
            "--format",
            "pretty",
            "--color",
            "never",
        ]);
    if ignored {
        cmd.arg("--ignored");
    }
    let result = cmd.output().map_err(|err| format!("{case}: {err}"))?;
    let stdout = String::from_utf8_lossy(&result.stdout);
    let expected = format!("test {case} ... ok");
    if !result.status.success() || !stdout.lines().any(|line| line == expected) {
        return Err(format!(
            "{package}/{target}/{case}: {}\n{stdout}{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    println!("{package}/{target}/{case} passed");
    Ok(())
}

fn check_netlist(root: &Path, generated: &str) -> Result<(), String> {
    let project = "dag/derivations/integration/agent3_grade_one_fixtures/lakefile.toml";
    let build = Command::new("lake")
        .current_dir(root)
        .args([
            "-f",
            project,
            "build",
            "+Reasoning.GradeOne.CircuitCensus:olean",
        ])
        .output()
        .map_err(|err| err.to_string())?;
    if !build.status.success() {
        return Err(format!(
            "scoped Lean build failed: {}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        ));
    }
    let mut probe = format!("import Reasoning.GradeOne.CircuitCensus\nopen AtpuC5Circuit WitnessedDifference.EditableChordSquare\nnamespace FixtureReplay\n{generated}\nexample : generated = Reasoning.FiniteProductObligations.generated := rfl\nexample (h : EdgeBits) (u : Labels) : generated h.e01 h.e13 h.e32 h.e20 h.e03 u.u0 u.u1 u.u2 u.u3 = bits (network h u) := Reasoning.FiniteProductObligations.netlist_matches h u\nend FixtureReplay\n");
    for (index, (variant, old, new)) in [
        ("dropLeft", "9\tr01\t10\tr13", "9\tr01\t10\tr01"),
        ("dropRight", "12\tr32\t13\tr20", "12\tr32\t13\tr32"),
        ("changeEdge", "4\th01\t5\tg01", "4\th13\t5\tg01"),
    ].into_iter().enumerate() {
        if circuit::NETLIST.matches(old).count() != 1 {
            return Err(format!("Expected one netlist location for {variant}"));
        }
        let program = circuit::lean_network(&circuit::NETLIST.replacen(old, new, 1))?;
        probe.push_str(&format!(
            "namespace Mutation{index}\n{program}\nexample (h : EdgeBits) (u : Labels) : \
             generated h.e01 h.e13 h.e32 h.e20 h.e03 u.u0 u.u1 u.u2 u.u3 = \
             Reasoning.GradeOne.CircuitCensus.mutated .{variant} h u := rfl\nend Mutation{index}\n"
        ));
    }
    let mut child = Command::new("lake")
        .current_dir(root)
        .args(["-f", project, "env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| err.to_string())?;
    child
        .stdin
        .take()
        .ok_or("could not open Lean stdin")?
        .write_all(probe.as_bytes())
        .map_err(|err| err.to_string())?;
    let output = child.wait_with_output().map_err(|err| err.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "registered netlist equality failed: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let root = repo_root();
    // The resource tests use the configured limits. Pin their numeric values and
    // the public programs that observed them to the same inputs as this replay.
    let manifest = std::fs::read_to_string(
        root.join("dag/derivations/integration/agent3_grade_one/finite_product_fixtures.sha256"),
    )
    .map_err(|err| err.to_string())?;
    let mut paths = String::new();
    for line in manifest.lines() {
        let (expected, path) = line
            .split_once("  ")
            .ok_or("invalid fixture digest entry")?;
        paths.push_str(path);
        paths.push('\n');
        let source =
            std::fs::read_to_string(root.join(path)).map_err(|err| format!("{path}: {err}"))?;
        if sha256_hex(source.replace("\r\n", "\n").as_bytes()) != expected {
            return Err(format!(
                "fixture source differs from its recorded digest: {path}"
            ));
        }
    }
    // Bind the ordered file list independently of the updateable content digests.
    if sha256_hex(paths.as_bytes())
        != "1951d707c8d47ba83a199a620dbf3f84c61edd1069ed13270720eed53d0243cf"
    {
        return Err("fixture source inventory differs from the reviewed list".into());
    }
    check_netlist(&root, &circuit::lean_network(circuit::NETLIST)?)?;
    for (target, case) in [
        ("semantics", "exhaustive_independent_set_oracle"),
        ("resources", "bounded_join_stops_during_construction"),
        (
            "resources",
            "cumulative_rows_json_nodes_and_output_bytes_are_bounded",
        ),
        (
            "review_regressions",
            "inferred_shared_record_types_cannot_bypass_schema_limits",
        ),
    ] {
        replay(&root, "omega_autop_s2", target, case, false)?;
    }
    replay(
        &root,
        "omega_atpu_c5",
        "protocol",
        "frame_integrity_lengths_and_stream_boundaries",
        false,
    )?;
    replay(
        &root,
        "omega_atpu_c5",
        "lean",
        "real_lean_circuit_census_and_source_bound_theorems",
        true,
    )
}
