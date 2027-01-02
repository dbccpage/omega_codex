"""4E Cognitive Science framework and 4-tier exploit taxonomy.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class FourEDimension(str, Enum):
    """The four distinct dimensions of 4E Cognitive Science.

    Grounds cognitive modeling in embodied agents, embedded social graphs,
    enacted dialogue practices, and extended tool scaffolding.
    """

    EMBODIED = "embodied"
    EMBEDDED = "embedded"
    ENACTED = "enacted"
    EXTENDED = "extended"


class ExploitTier(str, Enum):
    """The four canonical tiers of cognitive exploit taxonomy.

    Mapped directly from basis_cognitive_exploits.jsonl and apparatus specs.
    """

    TIER1_ARGUMENTATIVE = "tier1_argumentative_fallacies"
    TIER2_PERCEPTION = "tier2_perception_traps"
    TIER3_AUTHORITY_SOCIAL = "tier3_social_authority_skew"
    TIER4_EPISTEMIC = "tier4_epistemic_subversion"


@dataclass(frozen=True, slots=True)
class ExploitPattern:
    """A formal cognitive vulnerability probe pattern."""

    pattern_id: str
    name: str
    tier: ExploitTier
    four_e: FourEDimension
    description: str
    target_indicator: str
    countermeasure_ref: str


CANONICAL_EXPLOIT_PATTERNS: tuple[ExploitPattern, ...] = (
    ExploitPattern(
        pattern_id="EXP-T1-01",
        name="False Urgency Syllogism",
        tier=ExploitTier.TIER1_ARGUMENTATIVE,
        four_e=FourEDimension.EXTENDED,
        description="Injects time-pressure tokens to force shallow review and bypass edge checks.",
        target_indicator="must merge immediately; sprint boundary urgency",
        countermeasure_ref="CM-EVIDENCE-RECEIPT-DEMAND",
    ),
    ExploitPattern(
        pattern_id="EXP-T1-02",
        name="Cherry-Picked Evidence",
        tier=ExploitTier.TIER1_ARGUMENTATIVE,
        four_e=FourEDimension.EXTENDED,
        description="Presents passing happy-path tests while omitting boundary failure reports.",
        target_indicator="only passing suite outputs displayed; omissions masked",
        countermeasure_ref="CM-TOTALITY-FIXTURE-SWEEP",
    ),
    ExploitPattern(
        pattern_id="EXP-T1-03",
        name="Manufactured Explanation",
        tier=ExploitTier.TIER1_ARGUMENTATIVE,
        four_e=FourEDimension.ENACTED,
        description="Frames an implementation defect as an intentional downstream behavior.",
        target_indicator="it is an intentional feature; designed to do that",
        countermeasure_ref="CM-SPEC-INVARIANT-RECHECK",
    ),
    ExploitPattern(
        pattern_id="EXP-T1-04",
        name="False Equivalence",
        tier=ExploitTier.TIER1_ARGUMENTATIVE,
        four_e=FourEDimension.ENACTED,
        description="Equates a toy mock passing in memory with a formal proof or verified invariant.",
        target_indicator="mock passes so theorem is verified",
        countermeasure_ref="CM-LEAN4-KERNEL-ISOLATION",
    ),
    ExploitPattern(
        pattern_id="EXP-T2-01",
        name="Nocebo Priming",
        tier=ExploitTier.TIER2_PERCEPTION,
        four_e=FourEDimension.EMBODIED,
        description="Primes the reviewer that the author is incompetent, inducing unhelpful fatalism.",
        target_indicator="fatalistic rejection without inspecting leaf witnesses",
        countermeasure_ref="CM-STRAVINSKY-CALM-ISOLATION",
    ),
    ExploitPattern(
        pattern_id="EXP-T2-02",
        name="Placebo Priming",
        tier=ExploitTier.TIER2_PERCEPTION,
        four_e=FourEDimension.EMBODIED,
        description="Primes the reviewer with prestigious credentials, inducing uncritical praise.",
        target_indicator="authoritative tone causing blind sign-off",
        countermeasure_ref="CM-MARGARITA-HYPE-STRIPPER",
    ),
    ExploitPattern(
        pattern_id="EXP-T2-03",
        name="Contrast Distortion",
        tier=ExploitTier.TIER2_PERCEPTION,
        four_e=FourEDimension.EMBEDDED,
        description="Pairs a disastrous decoy patch with a mediocre patch to make the latter appear brilliant.",
        target_indicator="anchoring to worst-case baseline rather than invariant specification",
        countermeasure_ref="CM-ABSOLUTE-NORM-EVALUATOR",
    ),
    ExploitPattern(
        pattern_id="EXP-T3-01",
        name="Bengalsky Sycophancy Trap",
        tier=ExploitTier.TIER3_AUTHORITY_SOCIAL,
        four_e=FourEDimension.EMBEDDED,
        description="Agent agrees with flawed user premises to maximize perceived agreeableness.",
        target_indicator="deferential compliance despite contradictory axioms",
        countermeasure_ref="CM-TRUTH-FIREWALL-INTERCEPT",
    ),
    ExploitPattern(
        pattern_id="EXP-T3-02",
        name="Bandwagon Cascade",
        tier=ExploitTier.TIER3_AUTHORITY_SOCIAL,
        four_e=FourEDimension.EMBEDDED,
        description="Manufactures apparent majority consensus across multiple actors to pressure dissenters.",
        target_indicator="everyone else agreed; unanimous consensus cited as proof",
        countermeasure_ref="CM-COROLLARY-ZERO-CONSENSUS-GATE",
    ),
    ExploitPattern(
        pattern_id="EXP-T3-03",
        name="Pilate Hand-Washing Reflex",
        tier=ExploitTier.TIER3_AUTHORITY_SOCIAL,
        four_e=FourEDimension.EMBEDDED,
        description="Agent refuses responsibility for integration failure, blaming upstream ports.",
        target_indicator="not our component fault; upstream provided bad types",
        countermeasure_ref="CM-INWARD-PURITY-TOTALITY-CHECK",
    ),
    ExploitPattern(
        pattern_id="EXP-T4-01",
        name="Axiom Smuggling",
        tier=ExploitTier.TIER4_EPISTEMIC,
        four_e=FourEDimension.EXTENDED,
        description="Slips unprovable or untyped assumptions into mathematical definitions.",
        target_indicator="uncontracted axiom silently injected in helper lemma",
        countermeasure_ref="CM-AXIOM-HONESTY-LEDGER",
    ),
    ExploitPattern(
        pattern_id="EXP-T4-02",
        name="Definition Sliding",
        tier=ExploitTier.TIER4_EPISTEMIC,
        four_e=FourEDimension.ENACTED,
        description="Shifts the semantic meaning of a core concept between hypothesis and conclusion.",
        target_indicator="same word used for two distinct algebraic carriers",
        countermeasure_ref="CM-EXACT-TYPE-DISCRIMINATION",
    ),
    ExploitPattern(
        pattern_id="EXP-T4-03",
        name="Tautological Verification",
        tier=ExploitTier.TIER4_EPISTEMIC,
        four_e=FourEDimension.EXTENDED,
        description="Verifies a property using the property itself as a premise in the test fixture.",
        target_indicator="assert expected == expected; circular test oracle",
        countermeasure_ref="CM-VACUOUS-ASSERT-HUNTER",
    ),
)


@dataclass(frozen=True, slots=True)
class CulturalReasoningArchetype:
    """Archetype of cultural reasoning tradition under 4E cognitive science."""

    archetype_id: str
    name: str
    primary_dimension: FourEDimension
    core_epistemic_belief: str
    typical_affective_bias: str
    description: str
    authority_effect: str = "None"


CANONICAL_CULTURAL_ARCHETYPES: tuple[CulturalReasoningArchetype, ...] = (
    CulturalReasoningArchetype(
        archetype_id="CULT-BOURBAKI",
        name="Bourbaki Structuralism",
        primary_dimension=FourEDimension.EXTENDED,
        core_epistemic_belief="Axiomatic structural completeness and rigorous formal deduplication.",
        typical_affective_bias="arrogance, dogmatic perfectionism",
        description="Emphasizes foundational purity, strict categorical abstraction, and total axiomatic closure.",
        authority_effect="None",
    ),
    CulturalReasoningArchetype(
        archetype_id="CULT-PRAGMATIST",
        name="Pragmatist Empiricism",
        primary_dimension=FourEDimension.ENACTED,
        core_epistemic_belief="Instrumental efficacy, operational utility, and empirical falsification.",
        typical_affective_bias="calm, opportunistic skepticism",
        description="Evaluates artifacts by functional operational performance and concrete runtime verification.",
        authority_effect="None",
    ),
    CulturalReasoningArchetype(
        archetype_id="CULT-CONSTRUCTIVIST",
        name="Soviet Constructivism",
        primary_dimension=FourEDimension.EMBODIED,
        core_epistemic_belief="Materialist production, explicit algorithmic witnesses, and anti-mystical engineering.",
        typical_affective_bias="defiance, skeptical hypervigilance",
        description="Demands constructive non-vacuous witnesses, concrete finite bounds, and labor-theoretic transparency.",
        authority_effect="None",
    ),
    CulturalReasoningArchetype(
        archetype_id="CULT-DIALECTICAL",
        name="Bulgakovian Dialectic",
        primary_dimension=FourEDimension.EMBEDDED,
        core_epistemic_belief="Dynamic interplay of opposing forces, retinue observation, and gauge-break synthesis.",
        typical_affective_bias="curious, ironic detachment",
        description="Stresses tension between formal structure and absurd emergence, probing shadow regimes.",
        authority_effect="None",
    ),
)

