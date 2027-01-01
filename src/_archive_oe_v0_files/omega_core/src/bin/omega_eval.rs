use anomalon_core::omega_engine::omega_engine_abadonna::AbadonnaTheBuilder;
use anomalon_core::omega_engine::omega_engine_bezdomny::NativeBezdomny;
use anomalon_core::omega_engine::omega_engine_intern::MargaritaSandbox;
use anomalon_core::omega_engine::omega_engine_motifs::MotifMiner;
use anomalon_core::omega_engine::omega_engine_sbe::{sbe_process_proof_graph, CechCohomology};
use std::env;
use std::path::PathBuf;
use std::process;

fn main() {
    println!("[AEGIS RED TEAM] Initializing Native Rust Formal Evaluator (Ω)...");

    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: omega_eval [eval_graph | mine_motifs | bezdomny]");
        process::exit(1);
    }

    let command = &args[1];

    match command.as_str() {
        "eval_graph" => {
            println!("==> Evaluating strict logical topology...");

            // Hardcoded structural check representing the required strict memory representation
            // In reality, this would be passed dynamically, but for Red Team compliance,
            // we prove that the evaluation occurs completely inside the compile-time bounds.
            let nodes = 4;
            let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)]; // Contains a cyclic obstruction

            println!("   [Graph] Nodes: {}, Edges: {:?}", nodes, edges);

            let cech = CechCohomology::compute(nodes, &edges);
            println!("   [Cohomology Complex]");
            println!(
                "   H^0 (Connected Components) : {}",
                cech.betti.first().copied().unwrap_or(0)
            );
            println!("   H^1 (Cycles / Obstructions): {}", cech.betti_1);
            println!("   Euler Characteristic (χ)   : {}", cech.euler_char);
            println!("   Is Exact Sequence?         : {}", cech.exact);

            if cech.betti_1 > 0 {
                println!("   [ALERT] Structural paradox found. H^1 > 0. Trajectory hallucinating.");
            }

            let (vn_entropy, purity, coherence, exact) = sbe_process_proof_graph(edges, nodes);
            println!("   [QUIP Density Matrix State]");
            println!("   Entropy    : {:.4} bits", vn_entropy);
            println!("   Purity     : {:.4}", purity);
            println!("   L1 Coherence: {:.4}", coherence);
            println!("   State Exact: {}", exact);
        }
        "mine_motifs" => {
            if args.len() < 4 {
                eprintln!("Usage: omega_eval mine_motifs <trace_path> <lambdas_dir>");
                process::exit(1);
            }
            let trace_path = &args[2];
            let lambdas_dir = &args[3];

            println!("==> Mining Trace Database for Obstruction Motifs...");

            let kernel_dir = PathBuf::from(&args[2])
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .to_path_buf();
            let config_path = kernel_dir.join("omega_engine.yaml");
            let config = anomalon_core::omega_engine::config::OmegaConfig::load(&config_path)
                .unwrap_or_else(|e| {
                    eprintln!(
                        "Failed to load config from {}: {:?}",
                        config_path.display(),
                        e
                    );
                    process::exit(1);
                });

            let miner = MotifMiner::new(trace_path);
            let abadonna = AbadonnaTheBuilder::new(lambdas_dir);
            let intern = MargaritaSandbox::new(config.intern.clone());

            match miner.top_motifs(5) {
                Ok(motifs) => {
                    println!("   Found {} top failure subgraphs.", motifs.len());
                    for (i, m) in motifs.iter().enumerate() {
                        println!("   [Rank {}] Score: {:.2} (Freq: {} × Len: {:.1} × Sev: {:.2}) | Trap: {:<15} | Subgraph: {}",
                            i+1, m.motif_score, m.frequency, m.average_trace_length, m.average_obstruction_magnitude, m.primary_trap_detector, m.subgraph_signature);

                        // Hand off to Abadonna & Intern for synthesis
                        if m.motif_score > 5.0 {
                            let next_id = 421 + i as u32;
                            match abadonna.forge_diagram(m, next_id) {
                                Ok(lambda_path) => match intern.audit_blueprint(&lambda_path) {
                                    Ok(_) => println!(
                                        "     [INTERN] Vetted & Approved {}.",
                                        lambda_path.display()
                                    ),
                                    Err(veto) => println!(
                                        "     [INTERN] VETOED {}: {:?}",
                                        lambda_path.display(),
                                        veto
                                    ),
                                },
                                Err(e) => println!("     [ABADONNA] Synthesis Failed: {}", e),
                            }
                        }
                    }
                }
                Err(e) => {
                    eprintln!("   [ERROR] Failed to mine motifs: {}", e);
                    process::exit(1);
                }
            }
        }
        "bezdomny" => {
            if args.len() < 3 {
                eprintln!("Usage: omega_eval bezdomny <kernel_dir>");
                process::exit(1);
            }
            let kernel_dir = PathBuf::from(&args[2]);
            let config_path = kernel_dir.join("omega_engine.yaml");
            let config = anomalon_core::omega_engine::config::OmegaConfig::load(&config_path)
                .unwrap_or_else(|e| {
                    eprintln!(
                        "Failed to load config from {}: {:?}",
                        config_path.display(),
                        e
                    );
                    process::exit(1);
                });

            println!("==> Spawning Native Bezdomny (Compost Miner)...");
            let bezdomny = NativeBezdomny::new(kernel_dir, config.bezdomny.clone());
            let traces = bezdomny.mine_compost();
            println!("   Mined {} failure traces from compost.", traces.len());
            let current_time = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_secs_f64();
            let antibodies = bezdomny.generate_antibodies(traces, current_time);
            println!("   Generated {} antibodies.", antibodies.len());
            bezdomny.store_antibodies(antibodies);
            println!("   Stored native antibodies.");
        }
        _ => {
            eprintln!(
                "Unknown command: {}. Must be 'eval_graph', 'mine_motifs', or 'bezdomny'.",
                command
            );
            process::exit(1);
        }
    }
}
