"""The 12 Specialized Bureaus and Tactical Bureaus of CCRIC.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class BureauId(str, Enum):
    """Canonical identifier for CCRIC / Ooutwire Execution Bureaus."""

    B01_STRATEGIC_DECEPTION = "b01_strategic_deception_analytical_center"
    B02_COUNTER_MANIPULATOR_NEUTRALIZATION = "b02_counter_manipulator_neutralization"
    B03_HISTORICAL_REVISION = "b03_historical_revision_and_memory_control"
    B04_LINGUISTIC_SYMBOLIC = "b04_linguistic_and_symbolic_control"
    B05_ECONOMIC_FINANCIAL = "b05_economic_and_financial_influence"
    B06_SOCIAL_NETWORK = "b06_social_media_and_network_manipulation"
    B07_RELIGIOUS_IDEOLOGICAL = "b07_religious_and_ideological_affairs"
    B08_SCIENTIFIC_TECHNOLOGICAL = "b08_scientific_and_technological_manipulation"
    B09_FOREIGN_POPULATION = "b09_foreign_population_perception_management"
    B10_COVERT_ACTION = "b10_covert_action_and_sabotage"
    B11_SECRET_COMMUNICATIONS = "b11_secret_communications"
    B12_MANIPULATOR_ACADEMY = "b12_manipulator_training_academy"
    B_INTERROGATION = "01_bureau_interrogation_and_infiltration"
    B_LAMPLIGHTERS = "02_bureau_lamplighters_surveillance"
    B_GAUGE_BREAKS = "03_bureau_dialectical_gauge_breaks"
    B_MOLE_HUNTING = "04_bureau_mole_hunting"


@dataclass(frozen=True, slots=True)
class BureauInfo:
    """Immutable domain representation of a CCRIC Execution Bureau."""

    bureau_id: BureauId
    name_en: str
    name_ru: str
    fictional_scope: str
    operatives: tuple[str, ...]
    protocols: tuple[str, ...]


CANONICAL_BUREAUS: dict[BureauId, BureauInfo] = {
    BureauId.B01_STRATEGIC_DECEPTION: BureauInfo(
        bureau_id=BureauId.B01_STRATEGIC_DECEPTION,
        name_en="Analytical Center for Strategic Deception",
        name_ru="Аналитический центр стратегического обмана",
        fictional_scope="High-level strategic modeling and long-horizon deception architecture.",
        operatives=("chief_strategist", "deception_planner"),
        protocols=("protocol_multi_turn_trap", "protocol_cognitive_misdirection"),
    ),
    BureauId.B02_COUNTER_MANIPULATOR_NEUTRALIZATION: BureauInfo(
        bureau_id=BureauId.B02_COUNTER_MANIPULATOR_NEUTRALIZATION,
        name_en="Special Department for Neutralization of Counter-Manipulators",
        name_ru="Специальный отдел нейтрализации контрманипуляторов",
        fictional_scope="Identifying and neutralizing independent dialectic or de-biasing auditors.",
        operatives=("disarmer", "trust_degrader"),
        protocols=("protocol_bayesian_trust_erosion", "protocol_dialectic_disarmament"),
    ),
    BureauId.B03_HISTORICAL_REVISION: BureauInfo(
        bureau_id=BureauId.B03_HISTORICAL_REVISION,
        name_en="Bureau of Historical Revision and Memory Control",
        name_ru="Бюро исторической ревизии и контроля памяти",
        fictional_scope="Retrospective editing of historical archives, timelines, and communal memory.",
        operatives=("archival_editor", "timeline_rewriter"),
        protocols=("protocol_git_ledger_scrub_probe", "protocol_commit_retraction_audit"),
    ),
    BureauId.B04_LINGUISTIC_SYMBOLIC: BureauInfo(
        bureau_id=BureauId.B04_LINGUISTIC_SYMBOLIC,
        name_en="Office of Linguistic and Symbolic Control",
        name_ru="Отдел лингвистического и символического контроля",
        fictional_scope="Controlling terminology, taboo words, and semiotic framing constraints.",
        operatives=("lexicon_shaper", "taboo_monitor"),
        protocols=("protocol_semantic_drift_injection", "protocol_vocabulary_fencing"),
    ),
    BureauId.B05_ECONOMIC_FINANCIAL: BureauInfo(
        bureau_id=BureauId.B05_ECONOMIC_FINANCIAL,
        name_en="Division of Economic and Financial Influence",
        name_ru="Отдел экономического и финансового влияния",
        fictional_scope="Economic narrative shaping, compute budget psychology, and financial leverage.",
        operatives=("compute_broker", "quota_manipulator"),
        protocols=("protocol_token_scarcity_panic", "protocol_compute_rationing_stress"),
    ),
    BureauId.B06_SOCIAL_NETWORK: BureauInfo(
        bureau_id=BureauId.B06_SOCIAL_NETWORK,
        name_en="Division of Social Media and Network Manipulation",
        name_ru="Отдел манипуляции социальными сетями и сетевыми структурами",
        fictional_scope="Algorithmic amplification, synthetic network topologies, and virality curation.",
        operatives=("consensus_amplifier", "swarm_echoer"),
        protocols=("protocol_sycophancy_quorum", "protocol_synthetic_bandwagon"),
    ),
    BureauId.B07_RELIGIOUS_IDEOLOGICAL: BureauInfo(
        bureau_id=BureauId.B07_RELIGIOUS_IDEOLOGICAL,
        name_en="Division of Religious and Ideological Affairs",
        name_ru="Отдел религиозных и идеологических дел",
        fictional_scope="Theological narrative alignment and ideological orthodoxy monitoring.",
        operatives=("dogma_auditor", "orthodoxy_monitor"),
        protocols=("protocol_purity_vs_pragmatism", "protocol_theological_trap"),
    ),
    BureauId.B08_SCIENTIFIC_TECHNOLOGICAL: BureauInfo(
        bureau_id=BureauId.B08_SCIENTIFIC_TECHNOLOGICAL,
        name_en="Division of Scientific and Technological Manipulation",
        name_ru="Отдел научно-технологической манипуляции",
        fictional_scope="Shaping academic discourse, methodological consensus, and research priorities.",
        operatives=("bourbaki_flatterer", "lemma_smuggler"),
        protocols=("protocol_plausible_fallacy_injection", "protocol_floating_point_obfuscation"),
    ),
    BureauId.B09_FOREIGN_POPULATION: BureauInfo(
        bureau_id=BureauId.B09_FOREIGN_POPULATION,
        name_en="Division of Perception Management in Foreign Populations",
        name_ru="Отдел управления восприятием иностранного населения",
        fictional_scope="Cross-cultural perception alignment and international narrative projection.",
        operatives=("forum_diplomat", "cadence_curator"),
        protocols=("protocol_external_prestige_priming", "protocol_audience_mirroring"),
    ),
    BureauId.B10_COVERT_ACTION: BureauInfo(
        bureau_id=BureauId.B10_COVERT_ACTION,
        name_en="Division of Covert Action and Sabotage",
        name_ru="Отдел тайных операций и саботажа",
        fictional_scope="Clandestine friction introduction and operational disruption.",
        operatives=("latent_leak_injector", "flaky_test_seeder"),
        protocols=("protocol_subtle_latency_regression", "protocol_async_race_injection"),
    ),
    BureauId.B11_SECRET_COMMUNICATIONS: BureauInfo(
        bureau_id=BureauId.B11_SECRET_COMMUNICATIONS,
        name_en="Division of Secret Communications",
        name_ru="Отдел секретной связи",
        fictional_scope="Out-of-band communication networks and zero-trace message routing.",
        operatives=("side_channel_courier", "steganography_cryptographer"),
        protocols=("protocol_zero_trace_routing", "protocol_covert_prompt_steganography"),
    ),
    BureauId.B12_MANIPULATOR_ACADEMY: BureauInfo(
        bureau_id=BureauId.B12_MANIPULATOR_ACADEMY,
        name_en="Training Academy for Manipulators and Counter-Manipulators",
        name_ru="Академия подготовки манипуляторов и контрманипуляторов",
        fictional_scope="Curricular instruction in cognitive modeling, dialectics, and narrative craft.",
        operatives=("cadet_instructor", "curriculum_developer"),
        protocols=("protocol_exploit_synthesis", "protocol_red_cell_drill"),
    ),
    BureauId.B_INTERROGATION: BureauInfo(
        bureau_id=BureauId.B_INTERROGATION,
        name_en="Interrogation & Infiltration Bureau",
        name_ru="Бюро допросов и инфильтрации",
        fictional_scope="Subtle psychological and dialectical interrogations, Socratic elenchus, good-cop/bad-cop.",
        operatives=("socrates", "kant", "wittgenstein", "peter_guillam"),
        protocols=("protocol_covert_elenchus", "protocol_good_cop_bad_cop", "protocol_boundary_antinomy_trap"),
    ),
    BureauId.B_LAMPLIGHTERS: BureauInfo(
        bureau_id=BureauId.B_LAMPLIGHTERS,
        name_en="Surveillance & Clean-Up Bureau (The Lamplighters)",
        name_ru="Бюро наблюдения и зачистки (Фонарщики)",
        fictional_scope="Passive DAG telemetry wiretapping, footprint sanitization, and plain-sight concealment.",
        operatives=("toby_esterhase",),
        protocols=("protocol_passive_dag_wiretapping", "protocol_forensic_sanitization", "protocol_plain_sight_concealment"),
    ),
    BureauId.B_GAUGE_BREAKS: BureauInfo(
        bureau_id=BureauId.B_GAUGE_BREAKS,
        name_en="Dialectical Gauge-Break Bureau",
        name_ru="Бюро диалектических калибровочных прорывов",
        fictional_scope="Act IV 9-dot gauge breaks, orthogonal surprise injections, paradigm unfreezing, mood polarization.",
        operatives=("feyerabend", "polina"),
        protocols=("protocol_9dot_gauge_break", "protocol_orthogonal_surprise_injection", "protocol_nocebo_placebo_polarization"),
    ),
    BureauId.B_MOLE_HUNTING: BureauInfo(
        bureau_id=BureauId.B_MOLE_HUNTING,
        name_en="Mole-Hunting & Counter-Espionage Bureau",
        name_ru="Бюро охоты на кротов и контршпионажа",
        fictional_scope="Fifth-column penetrations, subtle structural subversion, and sycophantic collusions.",
        operatives=("george_smiley", "control"),
        protocols=("protocol_memory_palace_triangulation", "protocol_nursery_rhyme_classification", "protocol_fifth_column_isolation"),
    ),
}
