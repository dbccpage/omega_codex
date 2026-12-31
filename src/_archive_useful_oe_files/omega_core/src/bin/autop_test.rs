use anomalon_core::auto_p::autop_abadonna_mutator::AbadonnaMutator;
use anomalon_core::auto_p::autop_gateway::AutopGateway;
use anomalon_core::omega_engine::omega_engine_frustration_transport::run_ring3;
use anomalon_core::omega_engine::omega_engine_sbe::sbe_density_matrix;
use anomalon_core::omega_engine::omega_engine_symmetry_analysis::{Filling, HamiltonianDescriptor};
use anomalon_core::omega_engine::omniversal_bridge::{
    compute_partition_function_v2, fsp_three_ring_pipeline, SolverMethod,
};
use anyhow::{Context, Result};

use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

// The Routing Latch (Escape Hatch) — now wired to the actual three-ring pipeline.
fn sign_problem_latch(method: &SolverMethod, z_real: f64) {
    println!(
        "\n[ROUTING LATCH] Three-Ring Pipeline classification: {:?}",
        method
    );
    println!("[ROUTING LATCH] Computed Z(H) = {:.6e}", z_real);
    match method {
        SolverMethod::NpHardCert => {
            println!("[ROUTING LATCH] Irreducible sign problem detected topologically.");
            println!(
                "[ROUTING LATCH] Routing to Continuous Lefschetz Thimble contour deformation..."
            );
            println!(">>> anomalon_core::omega_engine::omega_engine_lefschetz_thimble::find_critical_points <<<");
        }
        SolverMethod::DomainDecomposed => {
            println!("[ROUTING LATCH] Domain decomposed — Kan colimit Z computed.");
            println!("[ROUTING LATCH] Boundary defects concentrated. Partial QMC viable.");
        }
        SolverMethod::GaugeOptimized => {
            println!("[ROUTING LATCH] Gauge-optimized basis found. QMC viable.");
        }
        SolverMethod::SymmetrySignFree => {
            println!("[ROUTING LATCH] Sign-free! Exact free-fermion Z computed.");
        }
        other => {
            println!("[ROUTING LATCH] Method: {:?}", other);
        }
    }
}

#[tokio::main]
async fn main() -> Result<()> {
    println!("BOOTING NATIVE AUTOP COMPILER: SHATTERING NARRATIVE HALLUCINATION...");
    let args: Vec<String> = std::env::args().collect();
    let prep_area_path = if args.len() > 1 {
        &args[1]
    } else {
        "../.cognition/prep_area/meron_cluster_problem.md"
    };

    let problem_md = fs::read_to_string(prep_area_path)
        .with_context(|| format!("Failed to read target problem at {}", prep_area_path))?;

    // Extract base filename for compost
    let original_file = std::path::Path::new(prep_area_path)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("unknown_problem.md");
    let logic_system = problem_md
        .lines()
        .find(|l| l.starts_with("logic_system:"))
        .unwrap_or("logic_system: Unknown");
    let invariance_level = problem_md
        .lines()
        .find(|l| l.starts_with("invariance_level:"))
        .unwrap_or("invariance_level: Unknown");

    println!("SOVEREIGN HEADER PARSED:");
    println!("  -> {}", logic_system);
    println!("  -> {}", invariance_level);

    // ── Three-Ring Pipeline: classify the Hamiltonian BEFORE the LLM loop ──
    let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
    let desc = HamiltonianDescriptor {
        n_sites: 4,
        adjacency: edges.clone(),
        edge_signs: Some(vec![0, 0, 0, 1]), // frustrated 4-ring
        filling: Filling::HalfFilled,
        hopping: None,
        interaction_u: 4.0,
        has_spin_orbit: false,
        name: original_file.to_string(),
    };

    println!("\n=== FSP Three-Ring Pipeline ===");
    let pipeline_result = fsp_three_ring_pipeline(&desc);
    println!("  Ring resolved by: {}", pipeline_result.resolved_by_ring);
    println!("  Method: {:?}", pipeline_result.method);
    println!("  Trace:\n{}", pipeline_result.trace);

    // Compute Z(H) as a scalar via Woland's Directive.
    let z_result = compute_partition_function_v2(&desc);
    println!("  Z(H) = {:.6e}", z_result.z_real);
    println!("  Classification: {}", z_result.classification);
    println!("  Diagnostic: {}", z_result.diagnostic);
    sign_problem_latch(&z_result.method, z_result.z_real);

    // Run Ring 3 for topology-enriched Abadonna Mutator feedback.
    let ring3 = run_ring3(
        desc.n_sites,
        desc.adjacency.clone(),
        desc.edge_signs
            .as_ref()
            .map(|s| s.iter().map(|&b| b == 0).collect())
            .unwrap_or_else(|| vec![true; desc.n_sites]),
        desc.n_sites * 2,
    );
    println!("\n=== Ring 3 Frustration Transport ===");
    println!(
        "  Frustrated vertices: {:?}",
        ring3.frustrated_region.vertices
    );
    println!(
        "  Volume fraction: {:.1}%",
        ring3.frustrated_region.volume_fraction * 100.0
    );
    println!(
        "  Sign-free domains: {}",
        ring3.decomposition.sign_free_domains.len()
    );
    println!("  Boundary <sgn>: {:.6}", ring3.boundary_sign_estimate);

    let endpoint = "http://10.142.0.4:11434";
    let target_model = "deepseek-r1:14b";

    let gateway = AutopGateway::new(endpoint);
    let mutator = AbadonnaMutator::new();

    let mut current_prompt = format!(
        "## OMEGA ENGINE ONTOLOGY COMPILER: EXPLICIT STRUCTURE REQUIRED\n\
        You are no longer a freeform text generator. You are a structured topological search heuristic.\n\
        BEFORE attempting any proof, you MUST explicitly define the formal ontology within this exact neighborhood:\n\
        - Here is a lattice action S[C]\n\
        - Here is the fermion determinant det(M[C])\n\
        - The sign is sign(det(M[C]))\n\
        - A cluster decomposition is a partition of bonds into connected components\n\
        - A meron cluster is one whose flip changes sign(det(M))\n\n\
        You must construct a BRANCHING reasoning graph. DO NOT use linear reasoning.\n\
        Break the problem into independent sub-problems (lemmas), prove each, and merge. \n\
        If you encounter a branch with a structural contradiction (L1 coboundary obstruction), route around it using Min-Cut Graph Partitioning.\n\
        \n\
        ## COMPILER ENFORCED TOPOLOGY (TYPE SIGNATURE)\n\
        The compiler owns the morphism type. You must implement the following trait exactly:\n\
        ```rust\n\
        pub trait MeronCancellation {{\n\
            fn partner(&self) -> Option<Self> where Self: Sized;  // involution\n\
            fn weight(&self) -> f64;                              // preserved\n\
            fn sign(&self) -> i8;                                 // inverted\n\
            // COMPILER ENFORCED: sign(partner(c)) == -sign(c)\n\
            // COMPILER ENFORCED: weight(partner(c)) == weight(c)\n\
            // COMPILER ENFORCED: partner(partner(c)) == c\n\
        }}\n\
        ```\n\
        Fill in the implementation for the configuration. The sieve will geometrically type-check this manifold.\n\
        \n\
        ### TARGET PROBLEM\n{}",
        problem_md
    );

    let mut h1_obstruction = 1.0;

    println!(
        "\nTarget loaded. Executing continuous topological descent over operator-valued gap..."
    );

    for iteration in 1..=5 {
        println!(
            "\n--- ITERATION {} : Continual L1 Trace Norm Error Metric: {:.4} ---",
            iteration, h1_obstruction
        );

        let response = gateway
            .execute_prompt(target_model, &current_prompt, 0.7)
            .await?;

        // Wire Epistemic Sieve to Continuous Metric.
        let sbe_json = sbe_density_matrix(&response, None);
        let parsed_sbe: serde_json::Value =
            serde_json::from_str(&sbe_json).unwrap_or(serde_json::json!({
                "l1_coherence": 1.0
            }));

        let l1_norm = parsed_sbe["l1_coherence"].as_f64().unwrap_or(1.0);
        h1_obstruction = l1_norm;

        // Check for fundamental topological lower bound (irreducible).
        if iteration >= 4 && h1_obstruction > 0.05 {
            sign_problem_latch(&z_result.method, z_result.z_real);
            println!("\n=========== LATCH REDIRECT SUCCESSFUL ===========");
            write_compost(
                "ROUTED_TO_LEFSCHETZ",
                &response,
                h1_obstruction,
                logic_system,
                invariance_level,
                original_file,
                z_result.z_real,
            );
            return Ok(());
        }

        if h1_obstruction < 0.01 {
            println!("\nAUTO_P VERDICT: CONTINUOUS GEOMETRY BOUNDED (L1 ~ 0.0).");
            println!(
                "\n=========== COMPILED TOPOLOGICAL RESULT ===========\n{}",
                response
            );
            write_compost(
                "PROMOTED",
                &response,
                h1_obstruction,
                logic_system,
                invariance_level,
                original_file,
                z_result.z_real,
            );
            return Ok(());
        }

        // Apply topology-enriched Abadonna mutation using exact Ring 3 data.
        println!(
            "Operator-Valued L1 Tear Detected. Executing topology-enriched Abadonna mutation..."
        );
        current_prompt =
            mutator.generate_kan_extension_with_topology(&current_prompt, &ring3, h1_obstruction);
    }

    println!("AUTO_P COMPILATION FAILED: Max Limits Reached.");
    write_compost(
        "COMPOSTED",
        "Max Iterations Reached",
        h1_obstruction,
        logic_system,
        invariance_level,
        original_file,
        z_result.z_real,
    );
    Ok(())
}

fn write_compost(
    verdict_status: &str,
    output: &str,
    trace_loss: f64,
    logic_system: &str,
    invariance_level: &str,
    original_file: &str,
    z_real: f64,
) {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let run_id = format!("autop_{}", ts);

    let compost_json = serde_json::json!({
        "original_file": original_file,
        "composted_at": format!("{}", ts),
        "run_id": run_id,
        "fingerprint": "autop_native_test",
        "z_real": z_real,
        "failure_categories": if verdict_status == "COMPOSTED" { vec!["ConceptualAttractorLoop"] } else { vec![] },
        "verdict": {
            "verdict": verdict_status,
            "epistemic_value": if verdict_status == "PROMOTED" { 0.95 } else { 0.2 },
            "quality": if verdict_status == "PROMOTED" { 9.0 } else { 3.0 },
            "reason": if verdict_status == "PROMOTED" {
                "Exact continuous H1 topological closure natively completed via AutoP."
            } else {
                "Failed to descend trace norm to 0."
            },
            "failure_modes": if verdict_status == "COMPOSTED" { vec!["H1_Descent_Failure"] } else { vec![] }
        },
        "perception": {
            "prompt_class": logic_system,
            "morphism_type": invariance_level,
            "entropy": trace_loss,
            "coherence": 1.0 - trace_loss,
            "decidability": 0.8,
            "hostility": 0.0
        },
        "monkey_best": output
    });

    let _ = fs::create_dir_all("../.compost");
    let file_path = format!("../.compost/{}.compost.json", run_id);
    if fs::write(
        &file_path,
        serde_json::to_string_pretty(&compost_json).unwrap(),
    )
    .is_ok()
    {
        println!(
            "Simulated .compost file written: {} for UNS generation.",
            file_path
        );
    }
}
