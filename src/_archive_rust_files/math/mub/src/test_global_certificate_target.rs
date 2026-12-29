use omega_mub::omega_comparison::artifact_manifest::{
    check_manifest_hashes, global_certificate_target_status, GlobalCertificateStatus,
};

#[test]
fn global_certificate_target_is_non_ignored_and_manifest_bound() {
    let crate_root = experiments_root();
    check_manifest_hashes(&crate_root).expect("manifest hashes for present receipts match");

    match global_certificate_target_status(&crate_root) {
        GlobalCertificateStatus::Ready => {}
        GlobalCertificateStatus::MissingArtifacts(missing) => {
            assert!(
                missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-Q-exact.json.gz")),
                "missing list should name the loaded Q artifact"
            );
            assert!(
                missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-psd-witness.json")),
                "missing list should name the PSD witness artifact"
            );
        }
    }
}

fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
