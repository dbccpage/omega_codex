"""Attribution: who acted, checked against the estate that says they exist.

`EPIC-OE-PERSONA-001` deliverable 3 and its acceptance criterion:

> `AttributionReceiptV1` resolves to a real actor, a real skill, and a lineage
> consistent with `ana_001_social_graph_v1.0.yaml`.
> *Decisive mutation:* record a mentor the graph does not contain -- the
> cross-check against the graph fails.

That mutation is `test_a_fabricated_mentor_is_refused` below, written from the
epic's own sentence.

The epic's boundary is equally load-bearing: "Attribution establishes who acted,
not that the act was correct." So the type carries no verdict field and refuses a
payload offering one -- refuses rather than drops, because a dropped key leaves a
caller believing it recorded a judgement.

**The naming split.** The graph and the dossier corpus each hold 317 actors and
agree on 313. The four they do not agree on are the Curious Council's seats,
spelled `cc_seatNN_*` in the graph and `curious_*` in the dossiers -- the same
four actors under two identities, in L1. Ratcheted below rather than repaired:
choosing which spelling is canonical decides actor identity, which is a
governance matter.
"""

from __future__ import annotations

import pytest

from omega_engine_governance.anomalon_councils.attribution_receipt_v1 import (
    FORBIDDEN_ATTRIBUTION_KEYS,
    AttributionError,
    AttributionReceiptV1,
    actors_absent_from_dossiers,
    actors_absent_from_graph,
    dossier_actor_ids,
    graph_actor_ids,
    lineage_of,
    skill_names,
)

DIGEST = "sha256:" + "a" * 64
ACTOR = "actor_aegidion_first_curator"
SKILL = "rip-code"

# Measured. The graph spells these four `cc_seatNN_*`; the dossiers spell the
# same four `curious_*`.
GRAPH_ONLY = (
    "actor_cc_seat01_procurator",
    "actor_cc_seat02_first_curator",
    "actor_cc_seat03_second_curator",
    "actor_cc_seat04_secretary",
)
DOSSIER_ONLY = (
    "actor_curious_first_curator",
    "actor_curious_procurator",
    "actor_curious_second_curator",
    "actor_curious_secretary",
)


# --------------------------------------------------------------------------
# The estate the receipt resolves against
# --------------------------------------------------------------------------


def test_the_graph_and_the_dossiers_hold_the_same_number_of_actors():
    assert len(graph_actor_ids()) == 317
    assert len(dossier_actor_ids()) == 317


def test_the_two_sources_disagree_on_exactly_four_actors():
    """Ratchet, not a target. The set may shrink; it may not grow."""
    assert actors_absent_from_dossiers() == GRAPH_ONLY
    assert actors_absent_from_graph() == DOSSIER_ONLY


def test_the_disagreement_is_the_curious_council_under_two_names():
    """Recorded as identity, not as a count.

    Four-and-four could be any eight actors. Naming them says what the defect
    is: one council, spelled two ways, and the seats line up one to one.
    """
    assert len(GRAPH_ONLY) == len(DOSSIER_ONLY) == 4
    for actor in GRAPH_ONLY:
        assert "seat" in actor
    for actor in DOSSIER_ONLY:
        assert actor.startswith("actor_curious_")


def test_the_skill_corpus_is_not_empty():
    assert len(skill_names()) > 100


# --------------------------------------------------------------------------
# Resolution
# --------------------------------------------------------------------------


def test_an_actor_without_a_dossier_is_refused():
    with pytest.raises(AttributionError) as excinfo:
        AttributionReceiptV1.from_actor(DIGEST, "actor_invented_person", SKILL)
    assert excinfo.value.code == "UNKNOWN_ACTOR"
    assert "not attribution" in str(excinfo.value)


def test_a_graph_only_actor_is_refused_because_it_has_no_dossier():
    """The naming split, made concrete.

    `actor_cc_seat01_procurator` has lineage and no dossier. Attribution to it
    fails, which is the correct behaviour and also the reason the split matters.
    """
    with pytest.raises(AttributionError) as excinfo:
        AttributionReceiptV1.from_actor(DIGEST, GRAPH_ONLY[0], SKILL)
    assert excinfo.value.code == "UNKNOWN_ACTOR"


def test_an_unknown_skill_is_refused():
    with pytest.raises(AttributionError) as excinfo:
        AttributionReceiptV1.from_actor(DIGEST, ACTOR, "not-a-skill-package")
    assert excinfo.value.code == "UNKNOWN_SKILL"


# --------------------------------------------------------------------------
# Lineage is derived, then cross-checked
# --------------------------------------------------------------------------


def test_a_fabricated_mentor_is_refused():
    """The epic's decisive mutation, written from its own sentence."""
    receipt = AttributionReceiptV1(
        artifact_digest=DIGEST,
        actor_id=ACTOR,
        skill_name=SKILL,
        mentors=("actor_never_existed",),
        anti_mentors=(),
    )
    with pytest.raises(AttributionError) as excinfo:
        receipt.verify_lineage()
    assert excinfo.value.code == "LINEAGE_NOT_IN_GRAPH"
    assert "actor_never_existed" in str(excinfo.value)


def test_a_fabricated_anti_mentor_is_refused():
    """Both lineage kinds are checked, not only the first."""
    receipt = AttributionReceiptV1(
        artifact_digest=DIGEST,
        actor_id=ACTOR,
        skill_name=SKILL,
        mentors=(),
        anti_mentors=("actor_never_existed",),
    )
    with pytest.raises(AttributionError) as excinfo:
        receipt.verify_lineage()
    assert excinfo.value.code == "LINEAGE_NOT_IN_GRAPH"


def test_a_real_actor_in_the_wrong_lineage_slot_is_refused():
    """Being in the graph is not being in *this* actor's lineage."""
    receipt = AttributionReceiptV1(
        artifact_digest=DIGEST,
        actor_id=ACTOR,
        skill_name=SKILL,
        mentors=("actor_euresis_secretary",),
        anti_mentors=(),
    )
    with pytest.raises(AttributionError):
        receipt.verify_lineage()


def test_lineage_direction_follows_the_graph_semantics():
    """`mentor` is "source formed target", so the actor is the target."""
    mentors = lineage_of(ACTOR, "mentor")
    assert ACTOR not in mentors


def test_an_unknown_edge_kind_is_refused():
    with pytest.raises(AttributionError, match="not a lineage edge kind"):
        lineage_of(ACTOR, "council_colleague")


# --------------------------------------------------------------------------
# Attribution is not a verdict
# --------------------------------------------------------------------------


@pytest.mark.parametrize("key", ["verdict", "approved", "correct", "score", "quality"])
def test_a_payload_asserting_correctness_is_refused(key):
    """The epic: "Attribution establishes who acted, not that the act was correct"."""
    with pytest.raises(AttributionError) as excinfo:
        AttributionReceiptV1.from_mapping(
            {
                "artifact_digest": DIGEST,
                "actor_id": ACTOR,
                "skill_name": SKILL,
                key: True,
            }
        )
    assert excinfo.value.code == "VERDICT_SMUGGLED"


def test_the_refusal_explains_the_boundary():
    with pytest.raises(AttributionError, match="not that the act was"):
        AttributionReceiptV1.from_mapping(
            {
                "artifact_digest": DIGEST,
                "actor_id": ACTOR,
                "skill_name": SKILL,
                "verdict": "PASS",
            }
        )


def test_a_clean_payload_parses():
    """`from_mapping` must be able to succeed, or its refusals prove nothing."""
    receipt = AttributionReceiptV1.from_mapping(
        {
            "artifact_digest": DIGEST,
            "actor_id": ACTOR,
            "skill_name": SKILL,
            "mentors": ("actor_aegidion_procurator",),
        }
    )
    assert receipt.mentors == ("actor_aegidion_procurator",)


def test_the_forbidden_set_covers_verdict_approval_and_score():
    for key in ("verdict", "approved", "score", "quality", "correct"):
        assert key in FORBIDDEN_ATTRIBUTION_KEYS


# --------------------------------------------------------------------------
# Identity
# --------------------------------------------------------------------------


def test_a_bad_artifact_digest_is_refused():
    with pytest.raises(AttributionError, match="BAD_DIGEST"):
        AttributionReceiptV1(
            artifact_digest="not-a-digest",
            actor_id=ACTOR,
            skill_name=SKILL,
            mentors=(),
            anti_mentors=(),
        )


def test_duplicate_lineage_entries_are_refused():
    with pytest.raises(AttributionError, match="duplicates"):
        AttributionReceiptV1(
            artifact_digest=DIGEST,
            actor_id=ACTOR,
            skill_name=SKILL,
            mentors=("actor_x", "actor_x"),
            anti_mentors=(),
        )


