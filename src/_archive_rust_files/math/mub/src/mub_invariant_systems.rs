use std::path::Path;
use std::process::ExitCode;

#[cfg(feature = "omega_workspace")]
use omega_mub::invariant_systems::{check_invariant_systems_inputs, replay_invariant_systems};
#[cfg(feature = "omega_workspace")]
use omega_mub::native::exact::mub6_cover::cover_pinned_torus;
#[cfg(feature = "omega_workspace")]
use omega_mub::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings,
};
#[cfg(feature = "omega_workspace")]
use omega_mub::native::exact::mub6_wall_attainment::replay_pinned_wall_attainment;
#[cfg(feature = "omega_workspace")]
use omega_mub::native::exact::mub6_wall_certificate::replay_pinned_wall_certificate;
#[cfg(feature = "omega_workspace")]
use omega_mub::native::float_check::d10_phase_a::replay_d10_phase_a;
#[cfg(feature = "omega_workspace")]
use omega_mub::native::float_check::d10_wall_status::{
    consolidate_d10_summary, current_d10_wall_status,
};
use serde_json::{json, Value};

#[cfg(feature = "omega_workspace")]
const AUTHORITY_EFFECT_NONE: &str = "None";

#[cfg(feature = "omega_workspace")]
fn run_d10_summary(rest: &[String]) -> Result<Value, String> {
    let mut dps: Option<u32> = None;
    let mut run_pslq = false;
    for arg in rest {
        if arg == "--with-pslq" {
            if run_pslq {
                return Err(
                    "duplicate --with-pslq flag; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
                        .into(),
                );
            }
            run_pslq = true;
        } else if arg.starts_with("--") {
            return Err(format!(
                "unknown flag {arg}; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
            ));
        } else {
            if dps.is_some() {
                return Err(
                    "duplicate precision argument; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
                        .into(),
                );
            }
            let parsed = arg
                .parse::<u32>()
                .map_err(|_| format!("invalid decimal precision {arg}"))?;
            dps = Some(parsed);
        }
    }
    let summary = consolidate_d10_summary(dps.unwrap_or(460), run_pslq).map_err(String::from)?;
    Ok(json!(summary))
}

#[cfg(feature = "omega_workspace")]
fn replay(args: &[String]) -> Result<Value, String> {
    let Some((job, rest)) = args.split_first() else {
        return Err(usage_text().into());
    };
    match (job.as_str(), rest) {
        ("product-ceilings", []) => Ok(json!(replay_product_ceilings()?)),
        ("indirect-attainment", []) => Ok(json!(replay_indirect_wall_attainment()?)),
        ("d10-summary", rest) => run_d10_summary(rest),
        ("attainment", []) => Ok(json!(replay_pinned_wall_attainment()?)),
        ("wall", [evidence]) => Ok(json!(replay_pinned_wall_certificate(Path::new(evidence))?)),
        ("quadrant", []) => {
            let report = cover_pinned_torus(Some(0), 60, 5_000_000)?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "coverage": report.coverage.certificate("canonical T0 first-quadrant vector cell"),
                "nodes_examined": report.nodes_examined,
            }))
        }
        ("d10-census", []) => Ok(json!(current_d10_wall_status())),
        ("d10-phase", []) => Ok(json!(replay_d10_phase_a(400)?)),
        ("d10-phase", [digits]) => {
            Ok(json!(replay_d10_phase_a(digits.parse().map_err(|_| "invalid precision")?)?))
        }
        ("manifest", [root]) => {
            Ok(json!(check_invariant_systems_inputs(Path::new(root)).map_err(|error| error.to_string())?))
        }
        ("all", [root]) => {
            Ok(json!(replay_invariant_systems(Path::new(root)).map_err(|error| error.to_string())?))
        }
        _ => omega_mub::cli::replay(job, rest)?.ok_or_else(|| usage_text().into()),
    }
}

#[cfg(not(feature = "omega_workspace"))]
fn replay(args: &[String]) -> Result<Value, String> {
    let Some((job, rest)) = args.split_first() else {
        return Err("expected a MUB verification command".into());
    };
    omega_mub::cli::replay(job, rest)?
        .map(|report| json!(report))
        .ok_or_else(|| format!("unsupported standalone command: {job}"))
}

#[cfg(feature = "omega_workspace")]
fn usage_text() -> &'static str {
    "usage: mub_invariant_systems classification-records [EVIDENCE_DIR] | isolated-wall [--psd-dir EVIDENCE_DIR] | published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP> | t1-center-gram [ZIP_PATH] | isolated-locus [KIT_ZIP] [--q-file PATH | --v13-zip PATH] | family-bounds [--mode boundary|maximum|minimum|all] [KITS_DIR] | quaternionic-obstructions [--mode fixed-pair|regular|pairs|circles|all] [VERIF_PKG_DIR] | quaternionic-v-eq-iu-interval [--cover | T_LO T_HI] | jaswal-appendix-a2 | exceptional-corners | tao-cross-ratios [JSON] | balanced-words | openai-bridge | d10-summary [DPS] [--with-pslq] | center-locus | frame-potential | cube-fibers | quaternionic-quartet | two-circulant | agreement-margin FLOOR RADIUS CALIBRATION | attainment | indirect-attainment | product-ceilings | wall EVIDENCE_DIR | quadrant | d10-census | d10-phase [DIGITS] | manifest EXPERIMENT_ROOT | all EXPERIMENT_ROOT"
}

fn main() -> ExitCode {
    let _ = Path::new("");
    match replay(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(report) => {
            println!("{report:#}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
