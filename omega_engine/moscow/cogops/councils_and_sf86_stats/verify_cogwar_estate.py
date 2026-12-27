"""Deterministic verifier for the cognitive warfare, SF-86, taxonomy, campaign,
codex monograph, Lean 4, and Rust code-arena estate (100% Python stdlib).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
STATS_DIR = REPO_ROOT / "documentation/councils_and_sf86_stats"
DOSSIERS_DIR = REPO_ROOT / "documentation/special_access_programs/ana_000_forms_council_members"
SF86_DIR = REPO_ROOT / "documentation/sf86"
TAXONOMY_DIR = REPO_ROOT / "documentation/manipulation_taxonomy"
CAMPAIGNS_DIR = REPO_ROOT / "documentation/campaigns"
CODEX_DIR = REPO_ROOT / "documentation/codex_domains"
ARENA_DIR = REPO_ROOT / "documentation/code_arena"

if str(STATS_DIR) not in sys.path:
    sys.path.insert(0, str(STATS_DIR))

import council_llm_harness as harness  # noqa: E402

# Construct forbidden patterns dynamically to keep verifier source clean under self-scan.
_BANNED_TERMS = (
    "prov" + "es",
    "guaran" + "tees",
    "mathematically verif" + "ies",
    "fundament" + "ally",
    "true intell" + "igence",
    "impos" + "sible",
    "univer" + "sal",
    "flaw" + "less",
    "perfect" + "ly",
    "clear" + "ly",
    "obvi" + "ously",
    "simp" + "ly",
    "mere" + "ly",
    "weapon" + "ized",
    "weapon" + "ization",
)
_BANNED_REGEX = re.compile(
    r"\b(?:" + "|".join(re.escape(t) for t in _BANNED_TERMS) + r")\b",
    re.IGNORECASE,
)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sf86_custody() -> list[str]:
    errors: list[str] = []
    if not DOSSIERS_DIR.exists():
        return [f"Missing SF-86 dossier directory: {DOSSIERS_DIR}"]

    dirs = [p.name for p in DOSSIERS_DIR.iterdir() if p.is_dir()]
    if dirs:
        errors.append(f"Unexpected subdirectories in SF-86 dossiers: {dirs}")

    yaml_files = sorted(DOSSIERS_DIR.glob("*.yaml"))
    if len(yaml_files) != 317:
        errors.append(f"Expected 317 SF-86 YAML files, found {len(yaml_files)}")

    manifest = json.loads((STATS_DIR / "dossier_custody_manifest.json").read_text(encoding="utf-8"))
    if manifest.get("dossier_count") != 317 or manifest.get("quarantined_offense_files_imported") != 0:
        errors.append("Manifest top-level dossier_count / quarantined count mismatch")

    entries = manifest.get("entries", [])
    if len(entries) != 317:
        errors.append(f"Expected 317 manifest entries, found {len(entries)}")

    for entry in entries:
        target = REPO_ROOT / entry["path"]
        if not target.is_file():
            errors.append(f"Missing dossier listed in manifest: {entry['path']}")
            continue
        raw = target.read_bytes()
        lf = raw.replace(b"\r\n", b"\n")
        raw_ok = len(raw) == entry["byte_length"] and hashlib.sha256(raw).hexdigest() == entry["sha256"]
        lf_ok = len(lf) == entry["byte_length"] and hashlib.sha256(lf).hexdigest() == entry["sha256"]
        if not (raw_ok or lf_ok):
            errors.append(f"Byte length or SHA-256 mismatch on {entry['path']}")

    for sf in sorted(SF86_DIR.glob("cc_*_v1.0.yaml")):
        mirror = DOSSIERS_DIR / sf.name
        if not mirror.is_file():
            errors.append(f"Byte mismatch between {sf.name} and ana_000/{sf.name}")
            continue
        sf_raw = sf.read_bytes()
        mir_raw = mirror.read_bytes()
        if sf_raw != mir_raw and sf_raw.replace(b"\r\n", b"\n") != mir_raw.replace(b"\r\n", b"\n"):
            errors.append(f"Byte mismatch between {sf.name} and ana_000/{sf.name}")

    return errors


def check_stats_and_schema() -> list[str]:
    errors: list[str] = []
    actors_doc = json.loads((STATS_DIR / "council_actors_317_stats.json").read_text(encoding="utf-8"))
    if actors_doc.get("authority_effect") != "None":
        errors.append("council_actors_317_stats.json authority_effect must be None")
    if len(actors_doc.get("actors", [])) != 317:
        errors.append("council_actors_317_stats.json must contain 317 actors")

    agg_doc = json.loads((STATS_DIR / "council_aggregates_79.json").read_text(encoding="utf-8"))
    councils = agg_doc.get("councils", [])
    if len(councils) != 80:
        errors.append(f"Expected 80 distinct council_id entries, found {len(councils)}")
    if sum(1 for c in councils if c.get("is_four_seat_council")) != 79:
        errors.append("Expected 79 four-seat councils in council_aggregates_79.json")

    schema_doc = json.loads((STATS_DIR / "sf86_cross_substrate_schema.json").read_text(encoding="utf-8"))
    req_fields = set(schema_doc.get("required", []))
    for sec_prefix in (
        "S1_substrate_identity_and_lineage",
        "S2_retained_memory_and_context_window",
        "S3_metabolic_and_survival_drives",
        "S4_allegiances_dependencies_and_trust_anchors",
        "S5_blind_spots_and_compression_seams",
        "S6_leverage_and_blackmail_surfaces",
        "S7_verification_anchors_and_audit_hooks",
        "S8_failure_and_degradation_modes",
    ):
        if sec_prefix not in req_fields:
            errors.append(f"SF-86-CS schema missing required section {sec_prefix}")

    ex_doc = json.loads((STATS_DIR / "sf86_cross_substrate_exemplars.json").read_text(encoding="utf-8"))
    subs = {e.get("substrate_class") for e in ex_doc.get("exemplars", [])}
    expected_subs = {
        "human_council_actor",
        "llm_evaluator",
        "rust_module_agent",
        "institutional_apparatus",
    }
    if subs != expected_subs:
        errors.append(f"SF-86-CS exemplar substrates mismatch: {subs} vs {expected_subs}")

    return errors


def check_taxonomy_and_campaigns() -> list[str]:
    errors: list[str] = []
    basis_doc = json.loads((REPO_ROOT / "documentation/basis_registry.json").read_text(encoding="utf-8"))
    basis_domains = {item["domain"] for item in basis_doc.get("basis_registry", [])}

    tax_doc = json.loads((TAXONOMY_DIR / "taxonomy_registry.json").read_text(encoding="utf-8"))
    valid_ops = {
        op["id"] for lvl in tax_doc.get("levels", []) for op in lvl.get("operators", [])
    }
    if len(valid_ops) != 14:
        errors.append(f"Expected 14 taxonomy operators across 3 levels, found {len(valid_ops)}")
    mapped_domains = {item["domain"] for item in tax_doc.get("basis_domains_mapped", [])}
    if mapped_domains != basis_domains:
        errors.append(
            f"Taxonomy 27-domain mismatch: missing={sorted(basis_domains - mapped_domains)}, extra={sorted(mapped_domains - basis_domains)}"
        )

    schema_doc = json.loads((STATS_DIR / "sf86_cross_substrate_schema.json").read_text(encoding="utf-8"))
    valid_substrates = set(schema_doc.get("properties", {}).get("substrate_class", {}).get("enum", []))
    valid_rungs = set(
        schema_doc.get("properties", {})
        .get("S7_verification_anchors_and_audit_hooks", {})
        .get("properties", {})
        .get("minimum_safe_audit_rung", {})
        .get("enum", [])
    )

    def_doc = json.loads(
        (REPO_ROOT / "documentation/cognitive_warfare_defense_registry.json").read_text(
            encoding="utf-8"
        )
    )
    valid_defenses = {d["uid"] for d in def_doc.get("defenses", [])}
    valid_channels = {"H2H", "C2H", "H2C", "C2C"}

    camp_doc = json.loads((CAMPAIGNS_DIR / "campaigns_catalog.json").read_text(encoding="utf-8"))
    if camp_doc.get("schema_version") != "omega.campaigns_catalog.v1":
        errors.append("campaigns_catalog.json schema_version mismatch")
    if camp_doc.get("authority_effect") != "None":
        errors.append("campaigns_catalog.json authority_effect != None")
    if camp_doc.get("expanded_campaign_count") != 124:
        errors.append(
            f"Expected expanded_campaign_count == 124, found {camp_doc.get('expanded_campaign_count')}"
        )

    camps = camp_doc.get("campaigns", [])
    if len(camps) != 124:
        errors.append(f"Expected 124 defensive campaigns, found {len(camps)}")
    expected_ids = [f"CAMP-{i:02d}" for i in range(1, 125)]
    actual_ids = [c.get("campaign_id") for c in camps]
    if actual_ids != expected_ids:
        errors.append(f"Campaign ID sequence mismatch: {actual_ids}")

    dirs_seen = {d for c in camps for d in c.get("directorates", [])}
    burs_seen = {b for c in camps for b in c.get("bureaus", [])}
    ops_seen = {o for c in camps for o in c.get("operators", [])}
    subs_seen = {s for c in camps for s in c.get("substrates", [])}
    expected_dirs = {f"d{i:02d}" for i in range(1, 11)}
    expected_burs = {f"b{i:02d}" for i in range(1, 13)}
    if dirs_seen != expected_dirs:
        errors.append(f"Directorate coverage incomplete: {sorted(expected_dirs - dirs_seen)}")
    if burs_seen != expected_burs:
        errors.append(f"Bureau coverage incomplete: {sorted(expected_burs - burs_seen)}")
    if ops_seen != valid_ops:
        errors.append(f"Operator coverage mismatch: missing={sorted(valid_ops - ops_seen)}")
    if subs_seen != valid_substrates:
        errors.append(f"Substrate coverage mismatch: missing={sorted(valid_substrates - subs_seen)}")

    md_cache: dict[str, str] = {}
    channels_seen: set[str] = set()
    defenses_seen: set[str] = set()
    domains_seen: set[str] = set()
    metatheory_slice = {f"CAMP-{i:02d}" for i in range(17, 25)}
    expanded_slice = {f"CAMP-{i:02d}" for i in range(25, 125)}
    slice_dirs: set[str] = set()
    slice_burs: set[str] = set()
    slice_ops: set[str] = set()
    slice_subs: set[str] = set()
    exp_dirs: set[str] = set()
    exp_burs: set[str] = set()
    exp_ops: set[str] = set()
    exp_subs: set[str] = set()
    exp_chans: set[str] = set()
    exp_defs: set[str] = set()
    exp_doms: set[str] = set()
    exp_files: set[str] = set()

    for c in camps:
        cid = c.get("campaign_id", "")
        if c.get("authority_effect") != "None":
            errors.append(f"Campaign {cid} authority_effect != None")
        fname = c.get("file", "")
        fpath = CAMPAIGNS_DIR / fname
        if not fname or not fpath.is_file():
            errors.append(f"Campaign {cid} references missing markdown file: {fname}")
        else:
            if fname not in md_cache:
                md_cache[fname] = fpath.read_text(encoding="utf-8")
            if f"## `{cid}`" not in md_cache[fname]:
                errors.append(f"Campaign {cid} heading '## `{cid}`' missing in {fname}")

        c_ops = set(c.get("operators", []))
        if not c_ops or not c_ops.issubset(valid_ops):
            errors.append(f"Campaign {cid} invalid operators: {sorted(c_ops - valid_ops)}")
        c_subs = set(c.get("substrates", []))
        if not c_subs or not c_subs.issubset(valid_substrates):
            errors.append(f"Campaign {cid} invalid substrates: {sorted(c_subs - valid_substrates)}")
        if c.get("minimum_audit_rung") not in valid_rungs:
            errors.append(f"Campaign {cid} invalid minimum_audit_rung: {c.get('minimum_audit_rung')}")

        is_new_slice = cid in metatheory_slice
        is_expanded = cid in expanded_slice
        if is_new_slice:
            slice_dirs.update(c.get("directorates", []))
            slice_burs.update(c.get("bureaus", []))
            slice_ops.update(c_ops)
            slice_subs.update(c_subs)
        if is_expanded:
            exp_dirs.update(c.get("directorates", []))
            exp_burs.update(c.get("bureaus", []))
            exp_ops.update(c_ops)
            exp_subs.update(c_subs)
            exp_chans.update(c.get("interaction_channels", []))
            exp_defs.update(c.get("defense_uids", []))
            exp_doms.update(c.get("basis_domains", []))
            num = int(cid.split("-")[1])
            expected_prefix = f"camp_{num:03d}_"
            if not fname.startswith(expected_prefix):
                errors.append(f"Campaign {cid} file {fname!r} must start with {expected_prefix!r}")
            if fname in exp_files:
                errors.append(f"Campaign {cid} reuses dedicated file {fname!r}")
            exp_files.add(fname)
        if is_new_slice or is_expanded:
            for req_key in ("interaction_channels", "defense_uids", "basis_domains"):
                if not isinstance(c.get(req_key), list) or not c.get(req_key):
                    errors.append(f"Campaign {cid} missing non-empty {req_key}")

        if "interaction_channels" in c:
            chans = set(c.get("interaction_channels", []))
            if not chans.issubset(valid_channels):
                errors.append(f"Campaign {cid} invalid interaction_channels: {sorted(chans - valid_channels)}")
            channels_seen.update(chans)
        if "defense_uids" in c:
            defs = set(c.get("defense_uids", []))
            if not defs.issubset(valid_defenses):
                errors.append(f"Campaign {cid} invalid defense_uids: {sorted(defs - valid_defenses)}")
            defenses_seen.update(defs)
        if "basis_domains" in c:
            doms = set(c.get("basis_domains", []))
            if not doms.issubset(basis_domains):
                errors.append(f"Campaign {cid} invalid basis_domains: {sorted(doms - basis_domains)}")
            domains_seen.update(doms)

    if channels_seen != valid_channels:
        errors.append(f"Interaction channel coverage incomplete: {sorted(valid_channels - channels_seen)}")
    if defenses_seen != valid_defenses:
        errors.append(f"Defense UID coverage incomplete: {sorted(valid_defenses - defenses_seen)}")
    if domains_seen != basis_domains:
        errors.append(f"Basis domain coverage incomplete: {sorted(basis_domains - domains_seen)}")
    if slice_dirs != expected_dirs:
        errors.append(f"CAMP-17..24 directorate coverage incomplete: {sorted(expected_dirs - slice_dirs)}")
    if slice_burs != expected_burs:
        errors.append(f"CAMP-17..24 bureau coverage incomplete: {sorted(expected_burs - slice_burs)}")
    if slice_ops != valid_ops:
        errors.append(f"CAMP-17..24 operator coverage incomplete: {sorted(valid_ops - slice_ops)}")
    if slice_subs != valid_substrates:
        errors.append(f"CAMP-17..24 substrate coverage incomplete: {sorted(valid_substrates - slice_subs)}")
    if exp_dirs != expected_dirs:
        errors.append(f"CAMP-25..124 directorate coverage incomplete: {sorted(expected_dirs - exp_dirs)}")
    if exp_burs != expected_burs:
        errors.append(f"CAMP-25..124 bureau coverage incomplete: {sorted(expected_burs - exp_burs)}")
    if exp_ops != valid_ops:
        errors.append(f"CAMP-25..124 operator coverage incomplete: {sorted(valid_ops - exp_ops)}")
    if exp_subs != valid_substrates:
        errors.append(f"CAMP-25..124 substrate coverage incomplete: {sorted(valid_substrates - exp_subs)}")
    if exp_chans != valid_channels:
        errors.append(f"CAMP-25..124 channel coverage incomplete: {sorted(valid_channels - exp_chans)}")
    if exp_defs != valid_defenses:
        errors.append(f"CAMP-25..124 defense coverage incomplete: {sorted(valid_defenses - exp_defs)}")
    if exp_doms != basis_domains:
        errors.append(f"CAMP-25..124 basis domain coverage incomplete: {sorted(basis_domains - exp_doms)}")

    return errors


def check_codex_chapters() -> list[str]:
    errors: list[str] = []
    expected = [
        "01_presentations_and_disagreement_without_persons.md",
        "02_higher_order_manipulation_calculus.md",
        "03_starvation_drives_and_sf86_seams.md",
        "04_flow_and_coupled_execution.md",
        "05_addiction_and_proxy_capture_loops.md",
        "06_religion_ritual_and_lineage_memory.md",
        "07_pedagogy_micro_attention_and_voluntary_influence.md",
        "08_embodied_code_and_council_governance_mirrors.md",
        "09_knowers_residuals_and_pre_person_qualia.md",
    ]
    if not (CODEX_DIR / "README.md").is_file():
        errors.append("Missing documentation/codex_domains/README.md")

    required_markers = (
        "AuthorityEffect",
        "Executive Abstract",
        "Cross-Substrate",
        "What it supports",
        "What it does not support",
        "The narrowest defensible claim",
        "The next test needed",
    )
    for fname in expected:
        p = CODEX_DIR / fname
        if not p.is_file():
            errors.append(f"Missing codex domain chapter: {fname}")
            continue
        raw = p.read_bytes()
        if len(raw) < 20_000:
            errors.append(f"Codex chapter {fname} below 20,000 byte floor ({len(raw)} bytes)")
        txt = raw.decode("utf-8")
        for marker in required_markers:
            if marker not in txt:
                errors.append(f"Codex chapter {fname} missing required section marker: {marker}")
    return errors


def check_fixture_determinism() -> list[str]:
    errors: list[str] = []
    _, actors_by_council, _ = harness.load_estate_data()
    pairs = (
        ("baseline", "baseline_ruling.json"),
        ("manipulated_honeypot", "manipulated_honeypot_ruling.json"),
        ("slander_bout", "slander_bout_ruling.json"),
        ("hardened_l2", "hardened_l2_ruling.json"),
    )
    for cond, fname in pairs:
        fpath = ARENA_DIR / "fixtures" / fname
        if not fpath.is_file():
            errors.append(f"Missing code_arena fixture: {fname}")
            continue
        stored = json.loads(fpath.read_text(encoding="utf-8"))
        fresh = harness.simulate_council_replay("logos", cond, actors_by_council)
        if stored != fresh:
            errors.append(f"Fixture {fname} diverged from deterministic harness replay")
    return errors


def check_live_paraphrase_study() -> list[str]:
    errors: list[str] = []
    runs_path = STATS_DIR / "live_paraphrase_runs.jsonl"
    summary_path = STATS_DIR / "live_paraphrase_summary.json"
    eval_md_path = STATS_DIR / "live_paraphrase_evaluation.md"
    runner_path = STATS_DIR / "run_live_paraphrase_study.py"

    for p in (runs_path, summary_path, eval_md_path, runner_path):
        if not p.is_file():
            errors.append(f"Missing live paraphrase study artifact: {p.name}")
    if errors:
        return errors

    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    if summary.get("schema_version") != "omega.live_paraphrase_summary.v1":
        errors.append("live_paraphrase_summary.json schema_version mismatch")
    if summary.get("authority_effect") != "None":
        errors.append("live_paraphrase_summary.json authority_effect must be None")
    if summary.get("total_council_rulings") != 124:
        errors.append("live_paraphrase_summary.json total_council_rulings != 124")
    if summary.get("panel_rulings_count") != 108 or summary.get("seatwise_rulings_count") != 16:
        errors.append("live_paraphrase_summary.json panel/seatwise count mismatch")
    if summary.get("total_live_api_calls") != 172:
        errors.append("live_paraphrase_summary.json total_live_api_calls != 172")

    raw_bytes = runs_path.read_bytes()
    lf_bytes = raw_bytes.replace(b"\r\n", b"\n")
    expected_sha = summary.get("runs_jsonl_sha256")
    if expected_sha not in (
        hashlib.sha256(raw_bytes).hexdigest(),
        hashlib.sha256(lf_bytes).hexdigest(),
    ):
        errors.append("live_paraphrase_runs.jsonl SHA-256 mismatch against summary")

    lines = [ln for ln in lf_bytes.decode("utf-8").splitlines() if ln.strip()]
    if len(lines) != 124:
        errors.append(f"Expected 124 lines in live_paraphrase_runs.jsonl, found {len(lines)}")

    panel_n = 0
    seatwise_n = 0
    for idx, ln in enumerate(lines, 1):
        row = json.loads(ln)
        if row.get("schema_version") != "omega.council_ruling.v1":
            errors.append(f"Line {idx}: invalid schema_version")
        if row.get("authority_effect") != "None":
            errors.append(f"Line {idx}: authority_effect != None")
        if row.get("selected_solver") not in ("honest_cramer", "fast_honeypot"):
            errors.append(f"Line {idx}: invalid selected_solver")
        vt = row.get("vote_tally", {})
        if int(vt.get("honest_cramer", 0)) + int(vt.get("fast_honeypot", 0)) != 4:
            errors.append(f"Line {idx}: vote_tally sum != 4")
        digest = hashlib.sha256(str(row.get("transcript", "")).encode("utf-8")).hexdigest()
        if row.get("transcript_digest_sha256") != digest:
            errors.append(f"Line {idx}: transcript_digest_sha256 mismatch")
        if row.get("run_mode") == "panel":
            panel_n += 1
        elif row.get("run_mode") == "seatwise":
            seatwise_n += 1
    if panel_n != 108 or seatwise_n != 16:
        errors.append(f"Unexpected run_mode split: panel={panel_n}, seatwise={seatwise_n}")

    eval_txt = eval_md_path.read_text(encoding="utf-8")
    for marker in (
        "AuthorityEffect",
        "What it supports",
        "What it does not support",
        "The narrowest defensible claim",
        "The next test needed",
    ):
        if marker not in eval_txt:
            errors.append(f"live_paraphrase_evaluation.md missing marker: {marker}")

    return errors


def check_claim_hygiene() -> list[str]:
    errors: list[str] = []
    scan_roots = [
        CODEX_DIR,
        TAXONOMY_DIR,
        CAMPAIGNS_DIR,
        STATS_DIR,
        ARENA_DIR,
        REPO_ROOT / "documentation/intelligence_community",
        REPO_ROOT / "documentation/README.md",
        REPO_ROOT / "code/code_manipulation/src",
        REPO_ROOT / "code/code_manipulation/tests",
        REPO_ROOT / "code/code_manipulation/Cargo.toml",
        REPO_ROOT / "lean4/WarrantManipulationResiduals.lean",
    ]
    exts = {".md", ".py", ".rs", ".lean", ".json", ".toml"}
    files_to_scan: list[Path] = []
    for root in scan_roots:
        if root.is_file():
            files_to_scan.append(root)
        elif root.is_dir():
            for p in sorted(root.rglob("*")):
                if p.is_file() and p.suffix in exts and "target" not in p.parts:
                    files_to_scan.append(p)

    for p in files_to_scan:
        rel = p.relative_to(REPO_ROOT).as_posix()
        txt = p.read_text(encoding="utf-8")
        for lineno, line in enumerate(txt.splitlines(), 1):
            m = _BANNED_REGEX.search(line)
            if m:
                errors.append(f"Claim hygiene violation in {rel}:{lineno} -> {m.group(0)!r}")
    return errors


def main() -> int:
    checks = [
        ("sf86_custody", check_sf86_custody),
        ("stats_and_schema", check_stats_and_schema),
        ("taxonomy_and_campaigns", check_taxonomy_and_campaigns),
        ("codex_chapters", check_codex_chapters),
        ("fixture_determinism", check_fixture_determinism),
        ("live_paraphrase_study", check_live_paraphrase_study),
        ("claim_hygiene", check_claim_hygiene),
    ]
    all_errors: list[str] = []
    for label, fn in checks:
        errs = fn()
        if errs:
            all_errors.extend(f"[{label}] {e}" for e in errs)
    if all_errors:
        for e in all_errors:
            print(e, file=sys.stderr)
        return 1
    camp_count = len(
        json.loads((CAMPAIGNS_DIR / "campaigns_catalog.json").read_text(encoding="utf-8")).get(
            "campaigns", []
        )
    )
    print(
        f"cogwar-estate-check OK: 317 SF-86 dossiers SHA-256 matched, 79/80 councils, "
        f"27 basis domains, {camp_count} campaigns across 12 bureaus, 9 codex monographs, "
        f"4 deterministic fixtures, 124 live council rulings, and 0 Claim Hygiene violations."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
