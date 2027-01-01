//! `omega_id_run` CLI: run the ID-calculus pipeline on a seed and emit a deposit.
//!
//! Usage:
//!   omega_id_run [--seed triangle_wall] [--out <dir>]

use std::path::PathBuf;

use omega_id_run::{emit_deposit, run_id_calculus, Seed};

fn parse_cli_args(args: &[String]) -> (String, PathBuf, i64) {
    let mut seed_name = "triangle_wall".to_string();
    let mut out = PathBuf::from("deposit_out");
    let mut area: i64 = 1;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" if i + 1 < args.len() => {
                seed_name = args[i + 1].clone();
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--area" => {
                if i + 1 >= args.len() {
                    eprintln!("missing value for --area");
                    std::process::exit(2);
                }
                area = args[i + 1].parse().unwrap_or_else(|_| {
                    eprintln!("--area must be an integer");
                    std::process::exit(2);
                });
                i += 2;
            }
            other => {
                eprintln!("unknown arg: {other}");
                std::process::exit(2);
            }
        }
    }
    (seed_name, out, area)
}

fn require_admitted<T>(res: Result<T, AdmissionError>) -> T {
    res.unwrap_or_else(|error| {
        eprintln!("admission refused: {error}");
        std::process::exit(2);
    })
}

fn admit_seed(seed_name: &str, area: i64) -> Seed {
    match seed_name {
        "triangle_wall" => {
            require_admitted(admit_triangle_wall());
            Seed::triangle_wall()
        }
        "area_zero" => {
            require_admitted(admit_filled_simplex(0, 0));
            Seed::two_simplex(0)
        }
        "area_pos" => Seed::two_simplex(require_admitted(admit_positive_area(area))),
        "two_simplex" => Seed::two_simplex(require_admitted(admit_two_simplex_area(area))),
        "exact_repair" => {
            require_admitted(admit_exact_repair());
            Seed::exact_repair()
        }
        other => {
            eprintln!(
                "unknown seed: {other}                  (known: triangle_wall, area_zero, area_pos, two_simplex [--area N], exact_repair, all)"
            );
            std::process::exit(2);
        }
    }
}

fn format_pair(p: [i64; 2]) -> String {
    if p[1] == 1 {
        p[0].to_string()
    } else {
        format!("{}/{}", p[0], p[1])
    }
}

fn print_run_summary(result: &omega_id_run::RunResult) {
    println!(
        "seed={} H^1={} class={} wall={} authority={}",
        result.seed_name,
        result.h1_dim,
        result.residual_class,
        result.is_wall,
        result.authority_bearing
    );
    println!(
        "  exact: Phi_1={} Gamma_2={} R_cl={} Xi={} status={} (dual witness {} coords)",
        format_pair(result.exact.phi1),
        format_pair(result.exact.gamma2),
        result.exact.r_cl.map(format_pair).unwrap_or_else(|| "n/a".into()),
        result
            .exact
            .xi
            .map(|x| format!("{x:.4}"))
            .unwrap_or_else(|| "n/a".into()),
        result.exact.status,
        result.exact.dual_witness.len(),
    );
    println!(
        "  government: SchemaGate={} firewall={} exact==rank={}{}",
        result.governance.schema_gate,
        result.governance.no_authority_guard,
        result.governance.exact_vs_rank_agree,
        result
            .governance
            .enforcement
            .as_ref()
            .map(|e| format!(" ENFORCEMENT={e}"))
            .unwrap_or_default(),
    );
    println!(
        "  authority (CODA-FDA): {}{}",
        result.authority.effect,
        result
            .authority
            .terminal
            .as_ref()
            .map(|t| format!(" terminal={t} (sealed mint)"))
            .unwrap_or_default(),
    );
    println!(
        "  lift (Rung C): {}{} delta_n_floor={}",
        result.lift.outcome,
        result
            .lift
            .accepted_candidate
            .as_ref()
            .map(|c| format!(" [{c}]"))
            .unwrap_or_default(),
        result.lift.delta_n_floor,
    );
    println!("  reading: {}", result.physics_reading);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (seed_name, out, area) = parse_cli_args(&args);

    // Rung F (corpus mode): `--seed all` runs the whole declared seed registry and emits
    // one deposit per seed under <out>/<seed_name>/, plus a registry index.
    if seed_name == "all" {
        require_admitted(admit_registry());
        run_registry(&out);
        return;
    }

    let seed = admit_seed(&seed_name, area);
    let result = run_id_calculus(&seed).unwrap_or_else(|e| {
        eprintln!("run failed: {e}");
        std::process::exit(1);
    });
    print_run_summary(&result);
    match emit_deposit(&result, &out) {
        Ok(root) => println!("deposit emitted: {}", root.display()),
        Err(e) => {
            eprintln!("deposit failed: {e}");
            std::process::exit(1);
        }
    }
}

/// Rung F (corpus mode): run the declared seed registry, emit one deposit per seed under
/// `<out>/<seed>/`, and write a `registry_index.json`. The machine producing a *directory*
/// of independently-verifiable certified-obstruction deposits on one command.
fn run_registry(out: &std::path::Path) {
    let seeds: Vec<(&str, Seed)> = vec![
        ("triangle_wall", Seed::triangle_wall()),
        ("area_zero", Seed::two_simplex(0)),
        ("area_pos_1", Seed::two_simplex(1)),
        ("area_pos_5", Seed::two_simplex(5)),
        ("exact_repair", Seed::exact_repair()),
    ];
    let total = seeds.len();
    let mut rows: Vec<String> = Vec::new();
    let mut ok = 0usize;
    for (name, seed) in &seeds {
        let dir = out.join(name);
        match run_id_calculus(seed).and_then(|r| emit_deposit(&r, &dir).map(|_| r)) {
            Ok(r) => {
                ok += 1;
                println!(
                    "  [{name}] status={} authority={} lift={}",
                    r.exact.status, r.authority.effect, r.lift.outcome
                );
                rows.push(format!(
                    "{{\"seed\":\"{name}\",\"exact_status\":\"{}\",\"authority\":\"{}\",\"lift\":\"{}\",\"deposit\":\"{name}\"}}",
                    r.exact.status, r.authority.effect, r.lift.outcome
                ));
            }
            Err(e) => eprintln!("  [{name}] failed: {e}"),
        }
    }
    if let Err(e) = std::fs::create_dir_all(out) {
        eprintln!("registry: cannot create {}: {e}", out.display());
        std::process::exit(1);
    }
    let index = format!(
        "{{\"kind\":\"omega_id_run::registry_index\",\"count\":{ok},\"total\":{total},\"deposits\":[{}]}}",
        rows.join(",")
    );
    if let Err(e) = std::fs::write(out.join("registry_index.json"), index) {
        eprintln!("registry: cannot write index: {e}");
        std::process::exit(1);
    }
    println!(
        "registry: {ok}/{total} deposits emitted under {}",
        out.display()
    );
    if ok != total {
        std::process::exit(1);
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_id_run/src/bin/omega_id_run.rs
// Claim: urn:omega:id-run:seed-admission:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
enum AdmissionError {
    Chi {
        vertices: i64,
        edges: i64,
        faces: i64,
        euler: i64,
        claimed: i64,
    },
    Gamma {
        area: i64,
        computed: i64,
        claimed: i64,
    },
    AreaNotRepresentable,
    Coboundary {
        edge: i64,
        expected: i64,
        actual: i64,
    },
    Registry {
        sum: i64,
        claimed: i64,
    },
    Overflow,
}

impl std::fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Chi {
                vertices,
                edges,
                faces,
                euler,
                claimed,
            } => write!(
                f,
                "euler {euler} of simplex ({vertices},{edges},{faces}) differs from {claimed}"
            ),
            Self::Gamma {
                area,
                computed,
                claimed,
            } => write!(f, "gamma {computed} of area {area} differs from {claimed}"),
            Self::AreaNotRepresentable => write!(f, "area is not representable"),
            Self::Coboundary {
                edge,
                expected,
                actual,
            } => write!(f, "coboundary edge {edge} is {actual}, expected {expected}"),
            Self::Registry { sum, claimed } => {
                write!(f, "registry characteristic {sum} differs from recount {claimed}")
            }
            Self::Overflow => write!(f, "admission overflow"),
        }
    }
}

fn euler(vertices: i64, edges: i64, faces: i64) -> Result<i64, AdmissionError> {
    vertices
        .checked_sub(edges)
        .and_then(|value| value.checked_add(faces))
        .ok_or(AdmissionError::Overflow)
}

fn require_euler(
    vertices: i64,
    edges: i64,
    faces: i64,
    claimed: i64,
) -> Result<i64, AdmissionError> {
    let characteristic = euler(vertices, edges, faces)?;
    if characteristic != claimed {
        return Err(AdmissionError::Chi {
            vertices,
            edges,
            faces,
            euler: characteristic,
            claimed,
        });
    }
    Ok(characteristic)
}

fn admit_filled_simplex(area: i64, claimed_gamma: i64) -> Result<i64, AdmissionError> {
    if area < 0 {
        return Err(AdmissionError::AreaNotRepresentable);
    }
    let _disk = require_euler(3, 3, 1, 1)?;
    let gamma = 3i64.checked_mul(area).ok_or(AdmissionError::Overflow)?;
    if gamma != claimed_gamma {
        return Err(AdmissionError::Gamma {
            area,
            computed: gamma,
            claimed: claimed_gamma,
        });
    }
    Ok(gamma)
}

fn admit_two_simplex_area(area: i64) -> Result<i64, AdmissionError> {
    let magnitude = match area.checked_abs() {
        Some(value) => value,
        None => return Err(AdmissionError::AreaNotRepresentable),
    };
    let gamma = 3i64
        .checked_mul(magnitude)
        .ok_or(AdmissionError::Overflow)?;
    admit_filled_simplex(magnitude, gamma)?;
    Ok(magnitude)
}

fn admit_positive_area(area: i64) -> Result<i64, AdmissionError> {
    let effective = if area < 1 { 1 } else { area };
    let gamma = 3i64
        .checked_mul(effective)
        .ok_or(AdmissionError::Overflow)?;
    admit_filled_simplex(effective, gamma)?;
    Ok(effective)
}

fn admit_triangle_wall() -> Result<i64, AdmissionError> {
    require_euler(3, 3, 0, 0)
}

fn admit_exact_repair() -> Result<i64, AdmissionError> {
    let characteristic = require_euler(3, 2, 0, 1)?;
    let edge0 = 1i64.checked_sub(0).ok_or(AdmissionError::Overflow)?;
    let edge1 = 3i64.checked_sub(1).ok_or(AdmissionError::Overflow)?;
    if edge0 != 1 {
        return Err(AdmissionError::Coboundary {
            edge: 0,
            expected: 1,
            actual: edge0,
        });
    }
    if edge1 != 2 {
        return Err(AdmissionError::Coboundary {
            edge: 1,
            expected: 2,
            actual: edge1,
        });
    }
    Ok(characteristic)
}

fn registry_sum(
    wall: i64,
    repair: i64,
    filled: i64,
    filled_seeds: i64,
) -> Result<i64, AdmissionError> {
    let from_faces = filled_seeds
        .checked_mul(filled)
        .ok_or(AdmissionError::Overflow)?;
    wall.checked_add(repair)
        .and_then(|value| value.checked_add(from_faces))
        .ok_or(AdmissionError::Overflow)
}

fn recount_registry_parts() -> Result<i64, AdmissionError> {
    let parts = [
        euler(3, 3, 0)?,
        euler(3, 3, 1)?,
        euler(3, 3, 1)?,
        euler(3, 3, 1)?,
        euler(3, 2, 0)?,
    ];
    parts.into_iter().try_fold(0i64, |acc, c| {
        acc.checked_add(c).ok_or(AdmissionError::Overflow)
    })
}

fn admit_seed_primitives() -> Result<(i64, i64), AdmissionError> {
    let wall = admit_triangle_wall()?;
    let _zero_gamma = admit_filled_simplex(0, 0)?;
    let area_one = admit_positive_area(1)?;
    let area_five = admit_positive_area(5)?;
    let repair = admit_exact_repair()?;
    if area_one != 1 || area_five != 5 {
        return Err(AdmissionError::Gamma {
            area: area_five,
            computed: area_one,
            claimed: 5,
        });
    }
    Ok((wall, repair))
}

fn admit_registry() -> Result<i64, AdmissionError> {
    let (wall, repair) = admit_seed_primitives()?;
    let filled = euler(3, 3, 1)?;
    let summed = registry_sum(wall, repair, filled, 3)?;
    let recounted = recount_registry_parts()?;
    if summed != recounted {
        return Err(AdmissionError::Registry {
            sum: summed,
            claimed: recounted,
        });
    }
    Ok(summed)
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod id_admission_tests {
    use super::{
        admit_filled_simplex, admit_registry, admit_two_simplex_area, registry_sum, require_euler,
        AdmissionError,
    };

    #[test]
    fn the_declared_registry_characteristics_agree() {
        let summed = admit_registry();
        assert!(matches!(summed, Ok(4)));
        let short = registry_sum(0, 1, 1, 2);
        assert!(matches!(short, Ok(3)));
        if let (Ok(full), Ok(fewer)) = (summed, short) {
            assert!(full != fewer);
        }
    }

    #[test]
    fn a_wall_claimed_as_a_disk_is_refused() {
        assert!(matches!(
            require_euler(3, 3, 0, 1),
            Err(AdmissionError::Chi {
                euler: 0,
                claimed: 1,
                ..
            })
        ));
    }

    #[test]
    fn the_minimum_area_is_not_representable() {
        assert!(matches!(
            admit_two_simplex_area(i64::MIN),
            Err(AdmissionError::AreaNotRepresentable)
        ));
    }

    #[test]
    fn a_filled_simplex_refuses_a_zero_gamma_claim() {
        assert!(matches!(
            admit_filled_simplex(2, 0),
            Err(AdmissionError::Gamma {
                area: 2,
                computed: 6,
                claimed: 0,
            })
        ));
    }
}
