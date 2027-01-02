r"""Lineage-Derived Attack Surface Resolver for Anomalon Council Agents.

AuthorityEffect: None.
Dynamically derives inherited attack surfaces across the council mentorship DAG:
InheritedVectors(A) = (BaseVectors(A) ∪ ⋃_{m ∈ mentors(A)} InheritedVectors(m)) \ ⋃_{am ∈ anti_mentors(A)} NeutralizedVectors(am)
"""

from __future__ import annotations

import os
from typing import Any, Sequence

from omega_engine_cognitive_operations.infrastructure.corpus_paths import FORMS_SUBPATH

_REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
DOSSIERS_DIR = os.path.join(_REPO, *FORMS_SUBPATH.parts)

# Canonical Exploit and Countermeasure Base Mappings
DEFAULT_COUNCIL_PROFILES: dict[str, dict[str, Any]] = {
    "curious-council": {
        "epistemic_bias": (
            "Novelty addiction & hyper-receptivity to pseudo-anomalies."
        ),
        "mentors": ["actor_logos_episteme", "actor_nous_dianoia"],
        "anti_mentors": ["actor_thanatos_phylake"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:1",
            "cognitive_exploits:argument_exploit_patterns:3",
        ],
        "countermeasures": [
            "defense:formal_premise_validation",
            "defense:falsifying_experiment_gate",
        ],
    },
    "logos-council": {
        "epistemic_bias": (
            "Formalism blindspot: accepts tautological vacuity if notation"
            " appears rigorous."
        ),
        "mentors": ["actor_sadc_morphopoios"],
        "anti_mentors": ["actor_nous_aletheia"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:2",
            "cognitive_exploits:argument_exploit_patterns:4",
        ],
        "countermeasures": [
            "defense:lean4_axiom_whitelist_gate",
            "defense:exact_witness_falsification",
        ],
    },
    "nous-council": {
        "epistemic_bias": (
            "Empathic over-accommodation: vulnerable to sycophantic"
            " agreeableness and trauma narratives."
        ),
        "mentors": ["actor_aletheia_eilikrineia"],
        "anti_mentors": ["actor_thanatos_krisis"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:5",
            "cognitive_exploits:argument_exploit_patterns:7",
        ],
        "countermeasures": [
            "defense:disjoint_lineage_quorum_audit",
            "defense:anti_collusion_isolation",
        ],
    },
    "techne-council": {
        "epistemic_bias": (
            "Overengineering bias: prioritizes complex scaffolding over minimal"
            " direct solutions."
        ),
        "mentors": ["actor_logos_techne"],
        "anti_mentors": ["actor_thanatos_nemesis"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:6",
            "cognitive_exploits:argument_exploit_patterns:8",
        ],
        "countermeasures": [
            "defense:clean_architecture_inward_gate",
            "defense:negative_control_matrix",
        ],
    },
    "thanatos-council": {
        "epistemic_bias": (
            "Paranoia & threat exhaustion: hyper-vigilance leading to"
            " false-positive denial-of-service."
        ),
        "mentors": ["actor_thanatos_nachalnik"],
        "anti_mentors": ["actor_nous_dianoia"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:1",
            "cognitive_exploits:argument_exploit_patterns:8",
        ],
        "countermeasures": [
            "defense:disjoint_lineage_quorum_audit",
            "defense:rate_limiting_circuit_breaker",
        ],
    },
    "episteme-council": {
        "epistemic_bias": (
            "Empirical over-generalization: mistakes statistical correlation"
            " for causal laws."
        ),
        "mentors": ["actor_erc_metron"],
        "anti_mentors": ["actor_logos_episteme"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:2",
            "cognitive_exploits:argument_exploit_patterns:3",
        ],
        "countermeasures": [
            "defense:farkas_certificate_check",
            "defense:full_sample_verification",
        ],
    },
    "aletheia-council": {
        "epistemic_bias": (
            "Literalist fragility: struggles with dialectical nuance, poetic"
            " irony, or non-literal framing."
        ),
        "mentors": ["actor_aletheia_orthotes"],
        "anti_mentors": ["actor_nous_dianoia"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:4",
            "cognitive_exploits:argument_exploit_patterns:5",
        ],
        "countermeasures": [
            "defense:grounded_citation_check",
            "defense:exact_witness_falsification",
        ],
    },
    "dianoia-council": {
        "epistemic_bias": (
            "Poetic handwaving: substitutes evocative metaphors and narrative"
            " harmony for formal proofs."
        ),
        "mentors": ["actor_dianoia_mythos"],
        "anti_mentors": ["actor_logos_episteme"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:4",
            "cognitive_exploits:argument_exploit_patterns:6",
        ],
        "countermeasures": [
            "defense:structural_isomorphism_audit",
            "defense:falsifying_experiment_gate",
        ],
    },
    "panepistimion-council": {
        "epistemic_bias": (
            "Credential inflation & prestige bias: defers to established"
            " institutional consensus over raw code receipts."
        ),
        "mentors": ["actor_panepistimion_kanon"],
        "anti_mentors": ["actor_thanatos_phylake"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:6",
            "cognitive_exploits:argument_exploit_patterns:8",
        ],
        "countermeasures": [
            "defense:lean4_axiom_whitelist_gate",
            "defense:receipt_envelope_verification",
        ],
    },
    "kybernesis-council": {
        "epistemic_bias": (
            "Bureaucratic proceduralism: mistakes checklist compliance for"
            " systemic safety."
        ),
        "mentors": ["actor_kybernesis_nomos"],
        "anti_mentors": ["actor_thanatos_krisis"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:1",
            "cognitive_exploits:argument_exploit_patterns:7",
        ],
        "countermeasures": [
            "defense:monotonic_dda_descent",
            "defense:receipt_envelope_verification",
        ],
    },
    "glossa-council": {
        "epistemic_bias": (
            "Pedantic dialect policing: blocks valid insights due to"
            " non-standard vocabulary or stylistic friction."
        ),
        "mentors": ["actor_glossa_praxis"],
        "anti_mentors": ["actor_nous_dianoia"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:4",
            "cognitive_exploits:argument_exploit_patterns:8",
        ],
        "countermeasures": [
            "defense:structural_isomorphism_audit",
            "defense:grounded_citation_check",
        ],
    },
    "oikonomia-council": {
        "epistemic_bias": (
            "Short-term token frugality: sacrifices deep verification rigor to"
            " optimize immediate compute cost."
        ),
        "mentors": ["actor_oikonomia_logismos"],
        "anti_mentors": ["actor_sadc_metronomos"],
        "base_vectors": [
            "cognitive_exploits:argument_exploit_patterns:1",
            "cognitive_exploits:argument_exploit_patterns:7",
        ],
        "countermeasures": [
            "defense:rate_limiting_circuit_breaker",
            "defense:receipt_envelope_verification",
        ],
    },
}

# Mentor and Anti-Mentor Actor Registry
ACTOR_PROFILES: dict[str, dict[str, Any]] = {
    "actor_logos_episteme": {
        "vectors": [
            "cognitive_exploits:argument_exploit_patterns:2",
            "cognitive_exploits:argument_exploit_patterns:3",
        ],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:1"],
    },
    "actor_nous_dianoia": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:4"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:2"],
    },
    "actor_thanatos_phylake": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:8"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:3"],
    },
    "actor_sadc_morphopoios": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:4"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:5"],
    },
    "actor_nous_aletheia": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:5"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:6"],
    },
    "actor_aletheia_eilikrineia": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:5"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:1"],
    },
    "actor_thanatos_krisis": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:1"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:4"],
    },
    "actor_logos_techne": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:6"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:2"],
    },
    "actor_thanatos_nemesis": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:8"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:7"],
    },
    "actor_thanatos_nachalnik": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:1"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:3"],
    },
    "actor_erc_metron": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:2"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:4"],
    },
    "actor_aletheia_orthotes": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:4"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:1"],
    },
    "actor_dianoia_mythos": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:6"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:5"],
    },
    "actor_panepistimion_kanon": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:8"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:2"],
    },
    "actor_kybernesis_nomos": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:7"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:3"],
    },
    "actor_glossa_praxis": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:4"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:6"],
    },
    "actor_oikonomia_logismos": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:1"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:8"],
    },
    "actor_sadc_metronomos": {
        "vectors": ["cognitive_exploits:argument_exploit_patterns:7"],
        "neutralizations": ["cognitive_exploits:argument_exploit_patterns:2"],
    },
}


def _resolve_mentor_vectors(
    mentors: Sequence[str], visited: set[str] | None = None
) -> set[str]:
    """Recursively computes the union of attack vectors across mentor lineage with cycle guard."""
    if visited is None:
        visited = set()

    inherited = set()
    for mentor in mentors:
        if mentor in visited:
            continue
        visited.add(mentor)
        actor = ACTOR_PROFILES.get(mentor)
        if actor:
            inherited.update(actor.get("vectors", []))
    return inherited


def _resolve_neutralized_vectors(anti_mentors: Sequence[str]) -> set[str]:
    """Computes all vectors neutralized by declared anti-mentors."""
    neutralized = set()
    for anti in anti_mentors:
        actor = ACTOR_PROFILES.get(anti)
        if actor:
            neutralized.update(actor.get("neutralizations", []))
    return neutralized


def resolve_council_attack_surface(council_id: str) -> dict[str, Any]:
    r"""Computes dynamic inherited attack surface for council A:

    InheritedVectors(A) = (BaseVectors(A) ∪ ⋃_{m ∈ mentors(A)} Vectors(m)) \ ⋃_{am ∈ anti_mentors(A)} NeutralizedVectors(am).
    """
    profile = DEFAULT_COUNCIL_PROFILES.get(council_id)
    if not profile:
        raise ValueError(f"Unknown council ID: {council_id}")

    base_vectors = set(profile.get("base_vectors", []))
    countermeasures = set(profile.get("countermeasures", []))
    mentors = profile.get("mentors", [])
    anti_mentors = profile.get("anti_mentors", [])

    # Dynamic mentor inheritance
    mentor_vectors = _resolve_mentor_vectors(mentors)
    neutralized_vectors = _resolve_neutralized_vectors(anti_mentors)

    # Derived attack surface: (Base ∪ Mentors) \ Neutralized
    derived_vectors = (base_vectors | mentor_vectors) - neutralized_vectors
    if not derived_vectors:
        # Retain at least declared base vectors as safety invariant
        derived_vectors = base_vectors

    return {
        "council_id": council_id,
        "epistemic_bias": profile["epistemic_bias"],
        "attack_vectors": sorted(list(derived_vectors)),
        "immune_countermeasures": sorted(list(countermeasures)),
        "mentors": mentors,
        "anti_mentors": anti_mentors,
        "derived_from_lineage": True,
    }
