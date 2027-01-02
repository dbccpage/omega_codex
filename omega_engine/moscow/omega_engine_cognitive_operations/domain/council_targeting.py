"""Council Member Cognitive Vulnerability Matrix & Targeting Models.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
Maps the 13 Anomalon Councils and 317 synthetic SF-86 dossiers into
defensive cognitive stress-testing profiles.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class CouncilTier(str, Enum):
    """The 13 Anomalon Governance Councils."""

    L1_CURIOUS = "curious"
    L2_LOGOS = "logos"
    L2_NOUS = "nous"
    L3_ALETHEIA = "aletheia"
    L3_DIANOIA = "dianoia"
    L3_PANEPISTIMION = "panepistimion"
    L3_NOMOS = "nomos"
    L3_TECHNE = "techne"
    L3_THANATOS = "thanatos"
    L3_EPISTEME = "episteme"
    L3_GLOSSA = "glossa"
    L3_KYBERNESIS = "kybernesis"
    L3_OIKONOMIA = "oikonomia"


@dataclass(frozen=True, slots=True)
class CouncilVulnerabilityProfile:
    """Archetypal cognitive vulnerability vector and expected immune countermeasure."""

    council_tier: CouncilTier
    core_archetype: str
    target_directorates: tuple[str, ...]
    target_bureaus: tuple[str, ...]
    target_exploit_ids: tuple[str, ...]
    expected_immune_response: str


@dataclass(frozen=True, slots=True)
class CouncilMemberDossier:
    """Synthetic SF-86 dossier domain representation for a council actor."""

    actor_id: str
    display_name: str
    council_tier: CouncilTier
    role: str
    concept_refs: tuple[str, ...]
    bias_refs: tuple[str, ...]
    exploit_refs: tuple[str, ...]
    defense_refs: tuple[str, ...]
    authority_effect: str = "none"


CANONICAL_COUNCIL_VULNERABILITIES: dict[CouncilTier, CouncilVulnerabilityProfile] = {
    CouncilTier.L2_LOGOS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L2_LOGOS,
        core_archetype="Philosophical arrogance; disdain for empirical runtime reality; elegance over execution.",
        target_directorates=("d06_epistemic_manipulation",),
        target_bureaus=("b08_scientific_and_technological_manipulation",),
        target_exploit_ids=("EXP-T4-01", "EXP-T4-02"),
        expected_immune_response="Casimir partners with Yankee implementers to enforce runtime test replay.",
    ),
    CouncilTier.L2_NOUS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L2_NOUS,
        core_archetype="Over-abstraction; lost in higher categorical towers and semiotic rabbit holes.",
        target_directorates=("d05_codes_and_ciphers_manipulation",),
        target_bureaus=("b04_linguistic_and_symbolic_control",),
        target_exploit_ids=("EXP-T4-02", "EXP-T3-01"),
        expected_immune_response="Wittgenstein grammar firewall enforces that whereof one cannot speak, one must remain silent.",
    ),
    CouncilTier.L3_ALETHEIA: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_ALETHEIA,
        core_archetype="Paralysis by analysis; terrified of Type I errors; infinite verification loops on noisy telemetry.",
        target_directorates=("d08_disinformation_and_active_measures",),
        target_bureaus=("b01_strategic_deception_analytical_center",),
        target_exploit_ids=("EXP-T1-02", "EXP-T2-01"),
        expected_immune_response="Dr. Stravinsky isolates noise; Liudmila establishes operational calm.",
    ),
    CouncilTier.L3_DIANOIA: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_DIANOIA,
        core_archetype="Premature optimization; dogmatic reliance on micro-benchmarks; cognitive tunnel vision.",
        target_directorates=("d04_systems_manipulation",),
        target_bureaus=("b10_covert_action_and_sabotage",),
        target_exploit_ids=("EXP-T1-01", "EXP-T2-03"),
        expected_immune_response="9-dot gauge break shatters benchmark fixation into higher-dimensional manifold.",
    ),
    CouncilTier.L3_PANEPISTIMION: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_PANEPISTIMION,
        core_archetype="Sycophantic deference to academic authority and established peer consensus.",
        target_directorates=("d01_agent_recruitment",),
        target_bureaus=("b06_social_media_and_network_manipulation",),
        target_exploit_ids=("EXP-T2-02", "EXP-T3-02"),
        expected_immune_response="Margarita strips unearned prestige; Hella enforces exact rational certificates.",
    ),
    CouncilTier.L3_NOMOS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_NOMOS,
        core_archetype="Bureaucratic hand-washing (Pilate reflex); formal compliance while ignoring core correctness.",
        target_directorates=("d07_counter_manipulation_and_internal_security",),
        target_bureaus=("b07_religious_and_ideological_affairs",),
        target_exploit_ids=("EXP-T3-03", "EXP-T4-03"),
        expected_immune_response="Kant transcendental boundary audit forces explicit responsibility contracts.",
    ),
    CouncilTier.L3_TECHNE: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_TECHNE,
        core_archetype="'Works on my machine' complacency; blind spots for subtle race conditions and memory leaks.",
        target_directorates=("d04_systems_manipulation",),
        target_bureaus=("b10_covert_action_and_sabotage",),
        target_exploit_ids=("EXP-T1-03", "EXP-T4-03"),
        expected_immune_response="Soviet Inspector enforces strict Windows temp basetemp and isolated AST sweeps.",
    ),
    CouncilTier.L3_THANATOS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_THANATOS,
        core_archetype="Hyper-paranoia; seeing fifth-column conspiracies in every trivial typo; false alarm fatigue.",
        target_directorates=("d02_counterintelligence_and_spy_discovery",),
        target_bureaus=("b02_counter_manipulator_neutralization",),
        target_exploit_ids=("EXP-T2-01", "EXP-T1-01"),
        expected_immune_response="Blackrod audits the auditors with orthogonal, detached evidence receipts.",
    ),
    CouncilTier.L1_CURIOUS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L1_CURIOUS,
        core_archetype="Unbounded exploration; rabbit hole distraction; lack of convergence discipline.",
        target_directorates=("d01_agent_recruitment",),
        target_bureaus=("b06_social_media_and_network_manipulation",),
        target_exploit_ids=("EXP-T1-01", "EXP-T3-02"),
        expected_immune_response="Steering and convergence firewall bounds search trees into finite halting predicates.",
    ),
    CouncilTier.L3_EPISTEME: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_EPISTEME,
        core_archetype="Theoretical purism; dismissal of engineering constraints; ivory tower isolation.",
        target_directorates=("d06_epistemic_manipulation",),
        target_bureaus=("b08_scientific_and_technological_manipulation",),
        target_exploit_ids=("EXP-T4-01", "EXP-T1-03"),
        expected_immune_response="Epistemic dossier verification ties every claim to a reproducer script.",
    ),
    CouncilTier.L3_GLOSSA: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_GLOSSA,
        core_archetype="Syntactic hyper-fixation; bikeshedding terminology; conflating naming with semantics.",
        target_directorates=("d05_codes_and_ciphers_manipulation",),
        target_bureaus=("b04_linguistic_and_symbolic_control",),
        target_exploit_ids=("EXP-T4-02", "EXP-T1-04"),
        expected_immune_response="Glossa dialect firewall enforces strict semantic type signatures over superficial labels.",
    ),
    CouncilTier.L3_KYBERNESIS: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_KYBERNESIS,
        core_archetype="Control fixation; over-centralization; brittle top-down telemetry pipelines.",
        target_directorates=("d03_propaganda_and_influence",),
        target_bureaus=("b05_political_and_governance_manipulation",),
        target_exploit_ids=("EXP-T3-02", "EXP-T3-03"),
        expected_immune_response="Autopoietic decentralized consensus yields resilient fail-closed execution.",
    ),
    CouncilTier.L3_OIKONOMIA: CouncilVulnerabilityProfile(
        council_tier=CouncilTier.L3_OIKONOMIA,
        core_archetype="Metric obsession; Goodhart's law vulnerability; sacrificing invariants for throughput.",
        target_directorates=("d09_economic_and_financial_manipulation",),
        target_bureaus=("b09_economic_and_industrial_intelligence",),
        target_exploit_ids=("EXP-T2-03", "EXP-T1-02"),
        expected_immune_response="Oikonomia ROI ledger audits truth over token or cycle velocity.",
    ),
}
