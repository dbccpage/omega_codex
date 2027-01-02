"""Cross-repository SHA-256 convergence builder and offline verifier.

AuthorityEffect: None.

Pins and checks byte-level and rename-normalized SHA-256 parity across:
1. ``dbccpage/proposal_fidelity_protocol_pfp`` at ``bf3fbf7387eaf2da46cba1a5e0bc78887ed7b7f6``
2. ``dbccpage/anomalon`` (``omega_engine/crates_rs`` and ``omega_engine_pfp``)
3. ``dbccpage/theory_of_finite_quantum_mechanics`` at ``e45ed2e133920aa3790af8c5e072ee9829898490``
"""

from __future__ import annotations

import hashlib
import json
import re
import stat
import subprocess
from pathlib import Path
from typing import Any

MANIFEST_SCHEMA = "omega.pfp.convergence_manifest.v1"
PFP_COMMIT = "bf3fbf7387eaf2da46cba1a5e0bc78887ed7b7f6"
TFQM_COMMIT = "e45ed2e133920aa3790af8c5e072ee9829898490"
MANIFEST_PATH = Path(__file__).with_name("convergence_manifest.json")

ORDERED_RENAME_RULES: tuple[tuple[str, str, str], ...] = (
    ("engine/crates_rs/core_", "omega_engine/crates_rs/omega_", "workspace crate path prefix"),
    ("code/rust/core_", "omega_engine/crates_rs/omega_", "PFP crate path prefix"),
    ("atlas/coda_atlas/", "omega_engine_atlas/coda_atlas/", "atlas path prefix"),
    ("`projects/finite_qm/", "`omega_engine_projects/finite_qm/", "project docstring path prefix"),
    ("`engines::", "`omega_engines::", "engine module docstring prefix"),
    ("urn:core:", "urn:omega:", "URN namespace prefix"),
    (":core-", ":omega-", "hyphenated URN crate segment"),
    ('"core.mub6.', '"omega.mub6.', "MUB6 receipt schema namespace (mub/non_cyclic_falser.rs)"),
    (
        '"core.quantum_physics.',
        '"omega.quantum_physics.',
        "quantum_physics receipt schema namespace (product_defect_bound.rs)",
    ),
    ("Lean/Core", "Lean/Omega", "authority boundary docstring label"),
    ("Core/2", "Omega/2", "Rabi frequency symbol in docstring"),
    ("Core-native", "Omega-native", "carrier docstring label"),
    ("CoreMubCarrier", "OmegaMubCarrier", "MUB carrier struct identifier"),
    ("Examiner", "Landau", "bounded-context role PascalCase"),
    ("examiner", "landau", "bounded-context role snake_case"),
)

_CORE_IDENT_RE = re.compile(r"\bcore_(?!1s)([a-z0-9_]+)")
_LEAN_THEOREM_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", re.MULTILINE)
_LEAN_DOC_REF_RE = re.compile(r"([A-Za-z0-9_/]+\.lean)")

_PROCESS_MATRIX_PFP_PROB_SNIPPET = """\
        if !raw_prob.is_finite() || raw_prob < -self.tolerance || raw_prob > 1.0 + self.tolerance {
            return Err(ProcessMatrixError::InvalidProbability { value: raw_prob });
        }

        Ok(raw_prob.clamp(0.0, 1.0))"""

_PROCESS_MATRIX_ANOMALON_PROB_SNIPPET = """\
        // A value outside [0, 1] is refused, not clamped: clamping a value
        // inside the tolerance window would turn an invalid trace into 0 or 1.
        if !raw_prob.is_finite() || !(0.0..=1.0).contains(&raw_prob) {
            return Err(ProcessMatrixError::InvalidProbability { value: raw_prob });
        }

        Ok(raw_prob)"""

_PROCESS_MATRIX_PFP_TEST_ANCHOR = """\
        assert!((prob - 1.0).abs() < 1e-6);
    }

    #[test]
    fn causal_mixture_interpolates_properly() {"""

_PROCESS_MATRIX_ANOMALON_TEST_REPLACEMENT = """\
        assert!((prob - 1.0).abs() < 1e-6);
    }

    #[test]
    fn born_probability_inside_the_tolerance_window_is_refused_not_clamped() {
        let lab = LabIoDim::new(1, 1).unwrap();
        let proc = ProcessMatrix::new(CMatrix::identity(1, 1), lab, lab).unwrap();
        let tol = proc.tolerance;
        let identity = ChoiMatrix::identity(1).unwrap();
        // Tr just above -tol is inside the window below zero: it must not become 0.
        let mut below = ChoiMatrix::identity(1).unwrap();
        below.matrix[(0, 0)].re = (-tol).next_up();
        below.tolerance = tol;
        match proc.evaluate_probability(&below, &identity) {
            Err(ProcessMatrixError::InvalidProbability { value }) => {
                assert_eq!(value, (-tol).next_up())
            }
            other => panic!("expected InvalidProbability, got {other:?}"),
        }
        // Tr = 1 + tol is inside the window above one: it must not become 1.
        let mut above = ChoiMatrix::identity(1).unwrap();
        above.matrix[(0, 0)].re += tol;
        above.tolerance = tol;
        assert!(matches!(
            proc.evaluate_probability(&above, &identity),
            Err(ProcessMatrixError::InvalidProbability { .. })
        ));
        // The identity control is returned as computed, not rewritten.
        let p = proc.evaluate_probability(&identity, &identity).unwrap();
        assert_eq!(p, identity.matrix[(0, 0)].re);
    }

    #[test]
    fn causal_mixture_interpolates_properly() {"""

EXPLICIT_LEAN4_MODULE_MAP: dict[str, str] = {
    "finite_spinfoam.rs": "lean4/SpinfoamBoundaryUnitarity.lean",
    "mub/gtmur_projector_ledger.rs": "lean4/AlgebraicGtmurLossLedgerContract.lean",
    "mub/hilbert_transport.rs": "lean4/AlgebraicHilbertBasisTransportContract.lean",
    "mub/non_cyclic_falser.rs": "lean4/AuditMub6Axioms.lean",
    "mub/odd_prime_power_weyl.rs": "lean4/MubPrimePowerOddCharacteristic.lean",
    "mub/prime_controls.rs": "lean4/MubPrimePowerConstruction.lean",
}

TFQM_AXIOM_RECEIPT_PATHS: tuple[str, ...] = (
    "lean4/AuditMub6Axioms.lean",
    "lean4/majorana_axiom_report.txt",
    "lean4/provenance.md",
    "lean4/qm_lift_classification_axioms.md",
    "lean4/qm_lift_classification_boundary_axiom_audit.md",
    "lean4/qm_wave6_completion_axiom_audit.md",
    "lean4/qm_wave7_completion_axiom_audit.md",
    "papers/core/fsp/lean4/axiom_report.txt",
    "papers/core/majorana/lean4/axiom_report.txt",
)

SYNCED_KERNEL_CRATES: tuple[tuple[str, str], ...] = (
    ("src/omega_engine_v0_runtime/crates/pfp_operads", "code/rust/pfp_operads"),
    ("omega_engine/crates_rs/omega_operad_canon", "code/rust/core_operad_canon"),
    ("omega_engine/crates_rs/omega_epistemic_immune_system", "code/rust/core_epistemic_immune_system"),
    ("omega_engine/crates_rs/omega_prompt_civilization", "code/rust/core_prompt_civilization"),
    ("omega_engine/crates_rs/pfp_immune", "code/rust/pfp_immune"),
)


def require_regular_control_file(path: Path) -> None:
    metadata = path.lstat()
    reparse_point = getattr(metadata, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    if not stat.S_ISREG(metadata.st_mode) or reparse_point:
        raise ValueError(f"convergence control must be a regular file: {path}")


def _read_control_json(path: Path) -> dict[str, Any]:
    require_regular_control_file(path)
    document = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(document, dict):
        raise ValueError(f"convergence control must contain a JSON object: {path}")
    return document


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _path_sort_key(path: Path) -> tuple[bytes, ...]:
    return tuple(part.encode("utf-8") for part in path.parts)


def sha256_lf_file(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return sha256_bytes(data)


def normalize_pfp_quantum_source(
    text: str,
    rel_path: str,
    *,
    apply_reconciled_deltas: bool = True,
) -> str:
    """Normalize a ``core_quantum_physics/src`` Rust module into its ``omega_quantum_physics/src`` form."""
    out = text.replace("\r\n", "\n")
    for src, dst, _ in ORDERED_RENAME_RULES:
        out = out.replace(src, dst)
    out = _CORE_IDENT_RE.sub(r"omega_\1", out)
    if apply_reconciled_deltas and rel_path == "process_matrix.rs":
        out = out.replace(_PROCESS_MATRIX_PFP_PROB_SNIPPET, _PROCESS_MATRIX_ANOMALON_PROB_SNIPPET, 1)
        out = out.replace(_PROCESS_MATRIX_PFP_TEST_ANCHOR, _PROCESS_MATRIX_ANOMALON_TEST_REPLACEMENT, 1)
    return out


def _git_head(repo: Path) -> str | None:
    try:
        res = subprocess.run(
            ["git", "-C", str(repo), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
    except OSError:
        return None
    if res.returncode != 0:
        return None
    return res.stdout.strip()


def discover_repo_root() -> Path | None:
    for parent in Path(__file__).resolve().parents:
        if (parent / "omega_engine" / "crates_rs" / "Cargo.toml").is_file():
            return parent
    return None


def _discover_sibling_checkout(repo_root: Path | None, dirname: str, expected_commit: str) -> Path | None:
    if repo_root is None:
        return None
    candidate = repo_root.parent / dirname
    if candidate.is_dir() and _git_head(candidate) == expected_commit:
        return candidate
    return None


def _snake_to_camel(stem: str) -> str:
    return "".join(part.capitalize() for part in stem.split("_"))


def _resolve_lean4_binding(
    rel_rs: str,
    rs_text: str,
    tfqm_root: Path,
    lean_index: dict[str, str],
) -> dict[str, Any] | None:
    if rel_rs == "lib.rs":
        return None

    lean_rel: str | None = EXPLICIT_LEAN4_MODULE_MAP.get(rel_rs)

    if lean_rel is None:
        for ref in _LEAN_DOC_REF_RE.findall(rs_text):
            if (tfqm_root / ref).is_file():
                lean_rel = ref
                break
            name = Path(ref).name
            if name in lean_index:
                lean_rel = lean_index[name]
                break

    if lean_rel is None:
        stem = Path(rel_rs).stem
        camel = _snake_to_camel(stem).lower()
        if camel in lean_index and not lean_index[camel].startswith("lean4/Imported/"):
            lean_rel = lean_index[camel]

    if lean_rel is None:
        return None

    lean_file = tfqm_root / lean_rel
    if not lean_file.is_file():
        return None

    lean_text = lean_file.read_text(encoding="utf-8").replace("\r\n", "\n")
    theorems = sorted(dict.fromkeys(_LEAN_THEOREM_RE.findall(lean_text)))
    score_yaml = lean_file.with_suffix(".contract.score.yaml")
    score_entry = None
    if score_yaml.is_file():
        score_entry = {
            "path": score_yaml.relative_to(tfqm_root).as_posix(),
            "sha256": sha256_lf_file(score_yaml),
        }

    return {
        "lean_path": lean_rel,
        "sha256": sha256_bytes(lean_text.encode("utf-8")),
        "theorem_count": len(theorems),
        "theorems": theorems,
        "contract_score_yaml": score_entry,
    }


def build_manifest(repo_root: Path, pfp_root: Path, tfqm_root: Path) -> dict[str, Any]:
    pfp_head = _git_head(pfp_root)
    if pfp_head != PFP_COMMIT:
        raise ValueError(f"expected PFP commit {PFP_COMMIT}, got {pfp_head!r}")
    tfqm_head = _git_head(tfqm_root)
    if tfqm_head != TFQM_COMMIT:
        raise ValueError(f"expected TFQM commit {TFQM_COMMIT}, got {tfqm_head!r}")

    lean_index: dict[str, str] = {}
    for p in sorted((tfqm_root / "lean4").rglob("*.lean"), key=_path_sort_key):
        rel = p.relative_to(tfqm_root).as_posix()
        lean_index.setdefault(p.name, rel)
        lean_index.setdefault(p.stem.lower(), rel)

    cqp_src = pfp_root / "code" / "rust" / "core_quantum_physics" / "src"
    oqp_src = repo_root / "omega_engine" / "crates_rs" / "omega_quantum_physics" / "src"

    pfp_modules = sorted(p.relative_to(cqp_src).as_posix() for p in cqp_src.rglob("*.rs"))
    anom_modules = sorted(p.relative_to(oqp_src).as_posix() for p in oqp_src.rglob("*.rs"))
    if pfp_modules != anom_modules:
        raise ValueError(f"module set mismatch: {set(pfp_modules) ^ set(anom_modules)}")

    quantum_entries: list[dict[str, Any]] = []
    for rel in pfp_modules:
        pfp_file = cqp_src / rel
        anom_file = oqp_src / rel
        pfp_text = pfp_file.read_text(encoding="utf-8").replace("\r\n", "\n")
        anom_text = anom_file.read_text(encoding="utf-8").replace("\r\n", "\n")
        norm_text = normalize_pfp_quantum_source(pfp_text, rel, apply_reconciled_deltas=True)
        if norm_text != anom_text:
            raise ValueError(f"normalized parity mismatch in {rel}")

        score_path = pfp_file.with_suffix(".contract.score.json")
        score_record = None
        if score_path.is_file():
            score_record = {
                "path": score_path.relative_to(pfp_root).as_posix(),
                "sha256": sha256_lf_file(score_path),
            }

        quantum_entries.append(
            {
                "module": rel,
                "pfp_path": pfp_file.relative_to(pfp_root).as_posix(),
                "pfp_raw_sha256": sha256_bytes(pfp_text.encode("utf-8")),
                "pfp_normalized_sha256": sha256_bytes(norm_text.encode("utf-8")),
                "anomalon_path": anom_file.relative_to(repo_root).as_posix(),
                "anomalon_raw_sha256": sha256_bytes(anom_text.encode("utf-8")),
                "anomalon_normalized_sha256": sha256_bytes(anom_text.encode("utf-8")),
                "reconciled_mode": "anomalon_strict_anti_clamp_ahead"
                if rel == "process_matrix.rs"
                else "namespace_rename_exact",
                "pfp_contract_score": score_record,
                "lean4_binding": _resolve_lean4_binding(rel, anom_text, tfqm_root, lean_index),
            }
        )

    kernel_crates: list[dict[str, Any]] = []
    for anom_crate_rel, pfp_crate_rel in SYNCED_KERNEL_CRATES:
        anom_crate_dir = repo_root / anom_crate_rel
        pfp_crate_dir = pfp_root / pfp_crate_rel
        anom_files = [
            {
                "path": p.relative_to(repo_root).as_posix(),
                "sha256": sha256_lf_file(p),
            }
            for p in sorted(anom_crate_dir.rglob("*"), key=_path_sort_key)
            if p.is_file() and (p.suffix in (".rs", ".toml", ".json") or p.name == "Cargo.toml")
        ]
        pfp_files = [
            {
                "path": p.relative_to(pfp_root).as_posix(),
                "sha256": sha256_lf_file(p),
            }
            for p in sorted(pfp_crate_dir.rglob("*"), key=_path_sort_key)
            if p.is_file() and p.suffix in (".rs", ".toml", ".json") and not p.name.endswith(".contract.score.json")
        ]
        kernel_crates.append(
            {
                "anomalon_crate": anom_crate_rel,
                "pfp_crate": pfp_crate_rel,
                "anomalon_files": anom_files,
                "pfp_files": pfp_files,
            }
        )

    score_prefixes = (
        "code/rust/core_epistemic_immune_system/",
        "code/rust/core_prompt_civilization/",
        "code/rust/core_quantum_physics/",
        "code/rust/core_operad_canon/",
        "code/rust/pfp_operads/",
        "code/rust/pfp_immune/",
    )
    contract_scores = [
        {
            "path": p.relative_to(pfp_root).as_posix(),
            "sha256": sha256_lf_file(p),
        }
        for p in sorted((pfp_root / "code" / "rust").rglob("*.contract.score.json"), key=_path_sort_key)
        if p.relative_to(pfp_root).as_posix().startswith(score_prefixes)
    ]

    mutation_candidates = [
        p
        for p in sorted((pfp_root / "governance" / "evidence").glob("m-*.mutation.json"), key=_path_sort_key)
        if any(k in p.name for k in ("eis", "epistemic_immune", "pciv", "operad-canon"))
    ]
    extra_mutations = [
        pfp_root / "eis" / "receipts" / "oeeis_epic_closeout_20261027" / "mutations.json",
        pfp_root / "code" / "rust" / "tests" / "core_quantum_physics" / "mutation_kill_tests.rs",
    ]
    for extra in extra_mutations:
        if extra.is_file():
            mutation_candidates.append(extra)
    mutation_receipts = sorted(
        (
            {
                "path": p.relative_to(pfp_root).as_posix(),
                "sha256": sha256_lf_file(p),
            }
            for p in mutation_candidates
        ),
        key=lambda item: item["path"],
    )

    toolchain_file = tfqm_root / "lean4" / "lean-toolchain"
    lake_manifest = tfqm_root / "lean4" / "lake-manifest.json"
    renames_json = tfqm_root / "lean4" / "RENAMES.json"
    traceability_md = tfqm_root / "traceability_matrix.md"
    axiom_receipts = [
        {
            "path": rel,
            "sha256": sha256_lf_file(tfqm_root / rel),
        }
        for rel in TFQM_AXIOM_RECEIPT_PATHS
        if (tfqm_root / rel).is_file()
    ]

    return {
        "schema": MANIFEST_SCHEMA,
        "authority_effect": "None",
        "upstream_pins": {
            "proposal_fidelity_protocol_pfp": {
                "repository": "dbccpage/proposal_fidelity_protocol_pfp",
                "commit": PFP_COMMIT,
                "pr": 126,
            },
            "theory_of_finite_quantum_mechanics": {
                "repository": "dbccpage/theory_of_finite_quantum_mechanics",
                "commit": TFQM_COMMIT,
            },
        },
        "normalization_rules": {
            "ordered_literal_replacements": [
                {"from": src, "to": dst, "rationale": why} for src, dst, why in ORDERED_RENAME_RULES
            ],
            "identifier_regex": {
                "pattern": _CORE_IDENT_RE.pattern,
                "replacement": r"omega_\1",
                "preserved_physics_identifiers": ["core_1s", "core_1s_energy", "core_1s_orbital_energy_eh"],
            },
            "reconciled_divergences": [
                {
                    "module": "mub/non_cyclic_falser.rs",
                    "classification": "schema_namespace_rename",
                    "detail": 'Maps PFP receipt schema "core.mub6.non_cyclic_falser.v2" to "omega.mub6.non_cyclic_falser.v2".',
                },
                {
                    "module": "product_defect_bound.rs",
                    "classification": "schema_namespace_rename",
                    "detail": 'Maps PFP receipt schemas "core.quantum_physics.product_defect.*.v1" to "omega.quantum_physics.product_defect.*.v1".',
                },
                {
                    "module": "process_matrix.rs",
                    "classification": "anomalon_strict_anti_clamp_ahead",
                    "detail": (
                        "Anomalon refuses raw Born probabilities outside [0.0, 1.0] without clamping "
                        "(tested by born_probability_inside_the_tolerance_window_is_refused_not_clamped) "
                        "and satisfies the shrunk f64_contract.json literal ceiling; upstream reverse-sync candidate."
                    ),
                },
            ],
        },
        "quantum_physics_parity": {
            "total_count": len(quantum_entries),
            "matched_count": len(quantum_entries),
            "lean4_bound_count": sum(1 for entry in quantum_entries if entry["lean4_binding"] is not None),
            "modules": quantum_entries,
        },
        "pfp_kernel_crates": kernel_crates,
        "pfp_evidence_digests": {
            "contract_scores": contract_scores,
            "mutation_receipts": mutation_receipts,
        },
        "tfqm_lean4_toolchain_and_receipts": {
            "lean_toolchain": {
                "path": "lean4/lean-toolchain",
                "value": toolchain_file.read_text(encoding="utf-8").strip(),
                "sha256": sha256_lf_file(toolchain_file),
            },
            "lake_manifest": {
                "path": "lean4/lake-manifest.json",
                "sha256": sha256_lf_file(lake_manifest),
            },
            "renames_map": {
                "path": "lean4/RENAMES.json",
                "sha256": sha256_lf_file(renames_json),
            },
            "traceability_matrix": {
                "path": "traceability_matrix.md",
                "sha256": sha256_lf_file(traceability_md),
            },
            "axiom_whitelist": ["propext", "Classical.choice", "Quot.sound"],
            "axiom_receipts": axiom_receipts,
        },
    }


def _verify_workflows_source_json(
    repo_root: Path | None,
    pfp_root: Path | None,
    mismatches: list[str],
) -> dict[str, Any]:
    tree_root = repo_root if repo_root is not None else Path(__file__).resolve().parents[2]
    source_json_path = tree_root / "omega_engine_pfp" / "workflows" / "SOURCE.json"
    try:
        data = _read_control_json(source_json_path)
    except (OSError, ValueError) as exc:
        mismatches.append(f"cannot read workflows SOURCE.json: {exc}")
        return {"present": False, "checked_files": 0}

    source_commit = data.get("source_commit") or data.get("upstream_commit")
    files_obj = data.get("files", {})
    groups = files_obj.values() if isinstance(files_obj, dict) else [files_obj]
    checked = 0
    for entries in groups:
        for entry in entries:
            target_rel = entry.get("target") or entry.get("ported")
            candidate = tree_root / target_rel
            if not candidate.is_file():
                # In an installed wheel, test files under workflows/**/tests/ are excluded from distribution.
                if repo_root is None and "/tests/" in str(target_rel):
                    continue
                mismatches.append(f"SOURCE.json missing ported file: {target_rel}")
                continue
            actual_sha = sha256_lf_file(candidate)
            if actual_sha != entry["ported_sha256"]:
                mismatches.append(
                    f"SOURCE.json ported_sha256 mismatch for {target_rel}: "
                    f"expected {entry['ported_sha256']}, got {actual_sha}"
                )
            src_rel = entry.get("source")
            exp_src_sha = entry.get("source_sha256_lf") or entry.get("source_sha256")
            if pfp_root is not None and source_commit == PFP_COMMIT and src_rel and exp_src_sha:
                src_path = pfp_root / src_rel
                if not src_path.is_file():
                    mismatches.append(f"SOURCE.json missing upstream file: {src_rel}")
                else:
                    src_sha = sha256_lf_file(src_path)
                    if src_sha != exp_src_sha:
                        mismatches.append(
                            f"SOURCE.json source_sha256_lf mismatch for {src_rel}: "
                            f"expected {exp_src_sha}, got {src_sha}"
                        )
            checked += 1

    return {
        "present": True,
        "source_commit": source_commit,
        "checked_files": checked,
    }


def verify_convergence(
    repo_root: Path | None = None,
    manifest_path: Path | None = None,
    pfp_root: Path | None = None,
    tfqm_root: Path | None = None,
    manifest_data: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Verify ``convergence_manifest.json`` and ``workflows/SOURCE.json`` offline."""
    resolved_repo = repo_root.resolve() if repo_root is not None else discover_repo_root()
    resolved_manifest_path = manifest_path or MANIFEST_PATH
    manifest = (
        manifest_data
        if manifest_data is not None
        else _read_control_json(resolved_manifest_path)
    )

    resolved_pfp = (
        pfp_root.resolve()
        if pfp_root is not None
        else _discover_sibling_checkout(resolved_repo, "proposal_fidelity_protocol_pfp", PFP_COMMIT)
    )
    resolved_tfqm = (
        tfqm_root.resolve()
        if tfqm_root is not None
        else _discover_sibling_checkout(resolved_repo, "theory_of_finite_quantum_mechanics", TFQM_COMMIT)
    )

    mismatches: list[str] = []

    if manifest.get("schema") != MANIFEST_SCHEMA:
        mismatches.append(f"invalid schema: {manifest.get('schema')!r}")
    if manifest.get("authority_effect") != "None":
        mismatches.append(f"invalid authority_effect: {manifest.get('authority_effect')!r}")

    pins = manifest.get("upstream_pins", {})
    if pins.get("proposal_fidelity_protocol_pfp", {}).get("commit") != PFP_COMMIT:
        mismatches.append("proposal_fidelity_protocol_pfp commit pin mismatch")
    if pins.get("theory_of_finite_quantum_mechanics", {}).get("commit") != TFQM_COMMIT:
        mismatches.append("theory_of_finite_quantum_mechanics commit pin mismatch")

    qp = manifest.get("quantum_physics_parity", {})
    modules = qp.get("modules", [])
    if qp.get("total_count") != 202 or qp.get("matched_count") != 202 or len(modules) != 202:
        mismatches.append(
            f"expected 202/202 quantum_physics_parity modules, got "
            f"{qp.get('matched_count')}/{qp.get('total_count')} ({len(modules)} entries)"
        )

    for entry in modules:
        mod = entry["module"]
        if entry["pfp_normalized_sha256"] != entry["anomalon_normalized_sha256"]:
            mismatches.append(f"normalized digest mismatch in manifest for {mod}")
        if entry["anomalon_raw_sha256"] != entry["anomalon_normalized_sha256"]:
            mismatches.append(f"anomalon raw vs normalized digest mismatch in manifest for {mod}")

        if resolved_repo is not None:
            anom_file = resolved_repo / entry["anomalon_path"]
            if not anom_file.is_file():
                mismatches.append(f"missing anomalon quantum module: {entry['anomalon_path']}")
            else:
                live_sha = sha256_lf_file(anom_file)
                if live_sha != entry["anomalon_raw_sha256"]:
                    mismatches.append(
                        f"anomalon SHA-256 mismatch for {entry['anomalon_path']}: "
                        f"expected {entry['anomalon_raw_sha256']}, got {live_sha}"
                    )

        if resolved_pfp is not None:
            pfp_file = resolved_pfp / entry["pfp_path"]
            if not pfp_file.is_file():
                mismatches.append(f"missing PFP quantum module: {entry['pfp_path']}")
            else:
                pfp_text = pfp_file.read_text(encoding="utf-8").replace("\r\n", "\n")
                pfp_raw = sha256_bytes(pfp_text.encode("utf-8"))
                if pfp_raw != entry["pfp_raw_sha256"]:
                    mismatches.append(
                        f"PFP raw SHA-256 mismatch for {entry['pfp_path']}: "
                        f"expected {entry['pfp_raw_sha256']}, got {pfp_raw}"
                    )
                pfp_norm = sha256_bytes(
                    normalize_pfp_quantum_source(pfp_text, mod, apply_reconciled_deltas=True).encode("utf-8")
                )
                if pfp_norm != entry["anomalon_normalized_sha256"]:
                    mismatches.append(f"live normalized parity mismatch for {mod}")

        binding = entry.get("lean4_binding")
        if binding is not None and resolved_tfqm is not None:
            lean_file = resolved_tfqm / binding["lean_path"]
            if not lean_file.is_file():
                mismatches.append(f"missing TFQM Lean file: {binding['lean_path']}")
            else:
                lean_sha = sha256_lf_file(lean_file)
                if lean_sha != binding["sha256"]:
                    mismatches.append(
                        f"TFQM Lean SHA-256 mismatch for {binding['lean_path']}: "
                        f"expected {binding['sha256']}, got {lean_sha}"
                    )
            score_yaml = binding.get("contract_score_yaml")
            if score_yaml is not None:
                score_file = resolved_tfqm / score_yaml["path"]
                if not score_file.is_file() or sha256_lf_file(score_file) != score_yaml["sha256"]:
                    mismatches.append(f"TFQM Lean score YAML mismatch: {score_yaml['path']}")

    if resolved_repo is not None:
        oqp_src = resolved_repo / "omega_engine" / "crates_rs" / "omega_quantum_physics" / "src"
        on_disk_modules = sorted(p.relative_to(oqp_src).as_posix() for p in oqp_src.rglob("*.rs"))
        manifest_modules = sorted(entry["module"] for entry in modules)
        if on_disk_modules != manifest_modules:
            mismatches.append(
                f"omega_quantum_physics module set drift: {set(on_disk_modules) ^ set(manifest_modules)}"
            )

        for crate_record in manifest.get("pfp_kernel_crates", []):
            crate_dir = resolved_repo / crate_record["anomalon_crate"]
            expected_files = {item["path"]: item["sha256"] for item in crate_record["anomalon_files"]}
            actual_files = {
                p.relative_to(resolved_repo).as_posix(): sha256_lf_file(p)
                for p in sorted(crate_dir.rglob("*"), key=_path_sort_key)
                if p.is_file() and (p.suffix in (".rs", ".toml", ".json") or p.name == "Cargo.toml")
            }
            if set(expected_files) != set(actual_files):
                mismatches.append(
                    f"kernel crate file set drift in {crate_record['anomalon_crate']}: "
                    f"{sorted(set(expected_files) ^ set(actual_files))}"
                )
            for rel_path, exp_sha in expected_files.items():
                act_sha = actual_files.get(rel_path)
                if act_sha is not None and act_sha != exp_sha:
                    mismatches.append(
                        f"kernel crate SHA-256 mismatch for {rel_path}: expected {exp_sha}, got {act_sha}"
                    )

    if resolved_pfp is not None:
        if _git_head(resolved_pfp) != PFP_COMMIT:
            mismatches.append(f"PFP checkout HEAD is {_git_head(resolved_pfp)!r}, expected {PFP_COMMIT}")
        for crate_record in manifest.get("pfp_kernel_crates", []):
            for item in crate_record["pfp_files"]:
                target = resolved_pfp / item["path"]
                if not target.is_file() or sha256_lf_file(target) != item["sha256"]:
                    mismatches.append(f"PFP kernel file SHA-256 mismatch: {item['path']}")
        evidence = manifest.get("pfp_evidence_digests", {})
        for group in ("contract_scores", "mutation_receipts"):
            for item in evidence.get(group, []):
                target = resolved_pfp / item["path"]
                if not target.is_file() or sha256_lf_file(target) != item["sha256"]:
                    mismatches.append(f"PFP {group} SHA-256 mismatch: {item['path']}")

    if resolved_tfqm is not None:
        if _git_head(resolved_tfqm) != TFQM_COMMIT:
            mismatches.append(f"TFQM checkout HEAD is {_git_head(resolved_tfqm)!r}, expected {TFQM_COMMIT}")
        tfqm_sec = manifest.get("tfqm_lean4_toolchain_and_receipts", {})
        for key in ("lean_toolchain", "lake_manifest", "renames_map", "traceability_matrix"):
            rec = tfqm_sec.get(key)
            if not rec:
                mismatches.append(f"missing tfqm section key: {key}")
                continue
            target = resolved_tfqm / rec["path"]
            if not target.is_file() or sha256_lf_file(target) != rec["sha256"]:
                mismatches.append(f"TFQM {key} SHA-256 mismatch: {rec['path']}")
        for item in tfqm_sec.get("axiom_receipts", []):
            target = resolved_tfqm / item["path"]
            if not target.is_file() or sha256_lf_file(target) != item["sha256"]:
                mismatches.append(f"TFQM axiom receipt SHA-256 mismatch: {item['path']}")

    source_summary = _verify_workflows_source_json(resolved_repo, resolved_pfp, mismatches)

    return {
        "ok": len(mismatches) == 0,
        "quantum_physics_parity": f"{qp.get('matched_count', 0)}/{qp.get('total_count', 0)}",
        "lean4_bound_modules": qp.get("lean4_bound_count", 0),
        "repo_checkout_verified": resolved_repo is not None,
        "pfp_checkout_verified": resolved_pfp is not None,
        "tfqm_checkout_verified": resolved_tfqm is not None,
        "workflows_source_json": source_summary,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
    }
