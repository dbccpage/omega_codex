"""Separate cost fields for a candidate consolidation.

Costs are the declared per-unit prices below. A missing proof body does
not become a proof-cost of zero, and a smaller statement tree is not
proof compression.

Replay authority (``AuthorityEffect: None``): a certificate payload
digest proves byte integrity, not replay provenance.  Two evidence
classes are distinguished and never conflated:

* ``AssertedReplayBinding`` (alias ``ReplayBinding``) is a
  caller-asserted claim that a replay happened.  However complete its
  fields, it is constructed by the caller, so it can never authorize
  ``verified-relation`` or a consolidation ratio.  It is useful only
  for recording what was claimed and for refusing specific defects
  (stale, mismatched, forbidden axioms, ...) by name.
* ``CheckerValidatedReplay`` is checker-validated evidence.  It cannot
  be caller-constructed: construction requires a module-private seal
  over every bound field, and the only legitimate producer is
  ``checker_validate_replay``, which must actually replay the payload
  in a checker and mint evidence from the checker's own result.

No such payload checker exists in this tree yet, so
``checker_validate_replay`` refuses (``CheckerValidationUnavailable``)
and ``verified-relation`` is currently unreachable.  That is the
fail-closed state, not a placeholder success: ``verify.verify_pairs``
checks declaration pairs, does not replay certificate payloads, and
its ``env_digest`` is a partial replay fingerprint whose use as a
provenance binding is explicitly prohibited, so it cannot mint
full-environment evidence for a payload.  Wiring a real producer
requires a checker that (1) replays the exact payload bytes for the
claimed relation in the kernel, (2) records a full-environment
manifest digest (not a partial fingerprint), toolchain identity, and
its own checker identity and version from the checker side, not from
caller-supplied strings, (3) audits axioms, and (4) mints only on a
passed result bound to payload digest, relation, manifest digest,
toolchain, checker identity/version, and checker result.

Trust boundary: the seal stops API-level self-authorization and
field tampering (``dataclasses.replace``, ``object.__setattr__``,
unpickling under a fresh process secret).  It is not a defence
against malicious code running in the same process, which can read
module privates; no in-process Python object can be.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import secrets
from dataclasses import dataclass, field

from .ir import CHILD_POS

DECLARED_ENCODING_COSTS = {
    "source_byte": 1,
    "expression_node": 1,
    "statement_node": 1,
    "proof_node": 1,
    "certificate_byte": 1,
}

FULL_ENVIRONMENT_KIND = "full-environment-manifest"

CHECKER_RESULT_PASSED = "passed"
CHECKER_RESULT_FAILED = "failed"

# Axiom markers that disqualify a replay.  ``sorryAx`` is an admitted
# proof; ``Lean.ofReduceBool`` is the axiom ``native_decide`` depends
# on, which the verifier's fragment gate already bans.  Standard
# axioms recorded by the verifier (``propext``, ``Classical.choice``,
# ``Quot.sound``) are not forbidden here.
FORBIDDEN_AXIOM_MARKERS = ("sorryAx", "Lean.ofReduceBool")

CHECKER_VALIDATION_UNAVAILABLE_REASON = (
    "no certificate-payload checker is available: verify.verify_pairs "
    "checks declaration pairs and does not replay certificate "
    "payloads, and its env_digest is a partial replay fingerprint "
    "prohibited as a provenance binding, so full-environment "
    "checker-validated replay evidence cannot be minted in this tree"
)


class CheckerValidationUnavailable(RuntimeError):
    """Raised when checker-validated replay evidence cannot be minted."""


def _normalize_binding_fields(obj, replay_passed):
    """Resolve the deprecated ``replay_passed`` alias; freeze axioms."""
    if isinstance(obj.checker_result, bool):
        # Legacy positional/keyword spelling: True meant passed.
        object.__setattr__(
            obj, "checker_result",
            CHECKER_RESULT_PASSED if obj.checker_result
            else CHECKER_RESULT_FAILED)
    if replay_passed is not None:
        derived = (CHECKER_RESULT_PASSED if replay_passed
                   else CHECKER_RESULT_FAILED)
        if obj.checker_result and obj.checker_result != derived:
            raise ValueError(
                "replay_passed and checker_result disagree: "
                f"{replay_passed!r} vs {obj.checker_result!r}")
        object.__setattr__(obj, "checker_result", derived)
    object.__setattr__(
        obj, "replay_passed", obj.checker_result == CHECKER_RESULT_PASSED)
    axioms = obj.axioms or ()
    if isinstance(axioms, str):
        axioms = (axioms,)
    object.__setattr__(obj, "axioms", tuple(axioms))


@dataclass(frozen=True)
class AssertedReplayBinding:
    """Caller-asserted replay claim.  Never authorizes verification.

    Every field is caller-supplied, including ``checker_result``,
    ``checker_id``/``checker_version``, ``toolchain``, and
    ``environment_manifest_digest``.  ``compression_account`` checks
    the claim for named defects and then refuses it as
    ``caller-asserted-replay`` even when every field is present and
    consistent.  ``replay_passed`` is a deprecated alias input for
    ``checker_result`` (``True`` -> ``"passed"``, ``False`` ->
    ``"failed"``); after construction it mirrors the result.
    """

    payload_digest: str
    relation: str
    checker_result: str = ""
    environment_kind: str = ""
    environment_manifest_digest: str = ""
    toolchain: str = ""
    checker_id: str = ""
    checker_version: str = ""
    axioms: tuple = ()
    stale: bool = False
    replay_passed: bool | None = field(default=None, repr=False)

    def __post_init__(self):
        _normalize_binding_fields(self, self.replay_passed)


# Backwards-compatible name.  It is, and always was, caller-asserted;
# the old behaviour of letting it authorize ``verified-relation`` was
# the self-authorization defect this module now refuses.
ReplayBinding = AssertedReplayBinding


_SEAL_KEY = secrets.token_bytes(32)
_BOUND_FIELDS = (
    "payload_digest", "relation", "checker_result", "environment_kind",
    "environment_manifest_digest", "toolchain", "checker_id",
    "checker_version", "axioms", "stale",
)


def _seal_for(fields) -> str:
    canonical = json.dumps(
        {name: (list(fields[name]) if name == "axioms" else fields[name])
         for name in _BOUND_FIELDS},
        sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hmac.new(_SEAL_KEY, canonical.encode("utf-8"),
                    hashlib.sha256).hexdigest()


def _seal_valid(evidence) -> bool:
    try:
        fields = {name: getattr(evidence, name) for name in _BOUND_FIELDS}
        seal = evidence._seal
    except AttributeError:
        return False
    if not isinstance(seal, str) or not seal:
        return False
    return hmac.compare_digest(seal, _seal_for(fields))


@dataclass(frozen=True)
class CheckerValidatedReplay:
    """Checker-validated replay evidence, bound and sealed.

    Binds payload digest, relation, environment manifest digest,
    toolchain identity, checker identity and version, checker result,
    axioms, and staleness under a module-private seal.  Direct
    construction without a valid seal raises ``TypeError``; the only
    legitimate producer is ``checker_validate_replay``.
    """

    payload_digest: str
    relation: str
    checker_result: str = ""
    environment_kind: str = ""
    environment_manifest_digest: str = ""
    toolchain: str = ""
    checker_id: str = ""
    checker_version: str = ""
    axioms: tuple = ()
    stale: bool = False
    replay_passed: bool | None = field(default=None, repr=False)
    _seal: str = field(default="", repr=False, compare=False)

    def __post_init__(self):
        _normalize_binding_fields(self, self.replay_passed)
        if not _seal_valid(self):
            raise TypeError(
                "CheckerValidatedReplay cannot be caller-constructed; "
                "validated evidence is minted only by "
                "checker_validate_replay from an actual checker result")


def _mint_checker_validated(**fields) -> CheckerValidatedReplay:
    """Mint sealed evidence.  Private: only a real checker may call."""
    fields.setdefault("checker_result", "")
    fields.setdefault("environment_kind", "")
    fields.setdefault("environment_manifest_digest", "")
    fields.setdefault("toolchain", "")
    fields.setdefault("checker_id", "")
    fields.setdefault("checker_version", "")
    fields.setdefault("axioms", ())
    fields.setdefault("stale", False)
    fields["axioms"] = tuple(fields["axioms"] or ())
    seal = _seal_for(fields)
    return CheckerValidatedReplay(**fields, _seal=seal)


def checker_validate_replay(payload, relation, *, environment=None):
    """Replay ``payload`` for ``relation`` and mint validated evidence.

    This is the sole legitimate producer of ``CheckerValidatedReplay``.
    It currently always refuses with ``CheckerValidationUnavailable``:
    no checker in this tree replays certificate payloads in a full
    environment (see module docstring), and simulating one -- or
    trusting caller-supplied checker/toolchain/manifest strings --
    would recreate the self-authorization defect.  ``environment`` is
    accepted so the future wiring has a stable seam; it is not
    consulted and confers nothing today.
    """
    if not isinstance(payload, str) or not payload:
        raise ValueError("payload must be a non-empty string")
    if relation not in VERIFIED_CONSOLIDATION_RELATIONS:
        raise ValueError(f"not a verifiable relation: {relation!r}")
    raise CheckerValidationUnavailable(
        CHECKER_VALIDATION_UNAVAILABLE_REASON)


VERIFIED_CONSOLIDATION_RELATIONS = frozenset({
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
})


def node_count(tree) -> int:
    if not isinstance(tree, list) or not tree:
        return 0
    total = 1
    for index in CHILD_POS.get(tree[0], ()):
        if index < len(tree):
            total += node_count(tree[index])
    return total


def _nodes(trees):
    if trees is None:
        return None
    return sum(node_count(tree) for tree in trees)


def _positive_int(value):
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def _exact_ratio(collection_cost, denominator):
    """Exact integer ratio ``[collection, denominator]`` or ``None``.

    Retained for the verified path; never reported for unverified
    accounts.  Integers only -- no float enters the exact pair.
    """
    if _positive_int(collection_cost) and _positive_int(denominator):
        return [collection_cost, denominator]
    return None


def _forbidden_axiom(axioms):
    """Return the refusal status for a forbidden axiom, else ``None``."""
    for axiom in axioms or ():
        text = str(axiom)
        if "sorryAx" in text:
            return "sorryAx"
        if any(marker in text for marker in FORBIDDEN_AXIOM_MARKERS):
            return "forbidden-axiom"
    return None


def _evidence_candidates(replay_evidence, digest):
    if replay_evidence is None:
        return []
    if isinstance(replay_evidence, dict):
        item = replay_evidence.get(digest)
        return [] if item is None else [item]
    if isinstance(replay_evidence,
                  (AssertedReplayBinding, CheckerValidatedReplay)):
        replay_evidence = (replay_evidence,)
    return [item for item in replay_evidence or ()
            if getattr(item, "payload_digest", None) == digest]


def _evidence_for(replay_evidence, digest):
    """Evidence bound to ``digest``; validated preferred over asserted."""
    candidates = _evidence_candidates(replay_evidence, digest)
    for item in candidates:
        if isinstance(item, CheckerValidatedReplay):
            return item
    return candidates[0] if candidates else None


def _evidence_class(replay_evidence):
    items = []
    if isinstance(replay_evidence, dict):
        items = list(replay_evidence.values())
    elif isinstance(replay_evidence,
                    (AssertedReplayBinding, CheckerValidatedReplay)):
        items = [replay_evidence]
    elif replay_evidence:
        items = list(replay_evidence)
    if any(isinstance(item, CheckerValidatedReplay) for item in items):
        return "checker-validated"
    if any(isinstance(item, AssertedReplayBinding) for item in items):
        return "caller-asserted"
    return "none"


def _certificate_refusal(item, relation, replay_evidence=None,
                         expected_environment_manifest_digest=None,
                         expected_toolchain=None):
    """Refuse a certificate that is not checker-validated for ``relation``.

    Fail-closed at every step: a self-hashed payload, a caller-asserted
    binding (however complete), missing checker evidence, or any
    mismatch between the bound fields and the certificate / expected
    environment refuses by name.  Only sealed
    ``CheckerValidatedReplay`` with every bound field present and
    matching returns ``None``.
    """
    if not isinstance(item, dict):
        return "bogus-certificate"
    if item.get("stale") is True:
        return "stale-certificate"
    refusal = _forbidden_axiom(item.get("axioms") or [])
    if refusal:
        return refusal
    if item.get("relation") != relation:
        return "unrelated-certificate"
    if item.get("replay") == "failed-rfl":
        return "failed-rfl"
    payload = item.get("payload")
    digest = item.get("digest")
    if not isinstance(payload, str) or not isinstance(digest, str):
        return "bogus-certificate"
    actual = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    if actual != digest:
        # Changed payload (or a digest copied from another payload).
        return "bogus-certificate"
    if replay_evidence is None:
        return "replay-evidence-unbound"
    evidence = _evidence_for(replay_evidence, actual)
    if evidence is None:
        return "replay-evidence-unbound"
    if not isinstance(evidence,
                      (AssertedReplayBinding, CheckerValidatedReplay)):
        # A dict / duck-typed record is caller-asserted data, not
        # evidence of either class.
        return "replay-evidence-unbound"
    if evidence.payload_digest != actual:
        return "replay-evidence-unbound"
    if evidence.stale:
        return "stale-certificate"
    refusal = _forbidden_axiom(evidence.axioms)
    if refusal:
        return refusal
    if evidence.relation != relation:
        return "unrelated-certificate"
    if evidence.checker_result == CHECKER_RESULT_FAILED:
        return "failed-rfl"
    if (evidence.checker_result != CHECKER_RESULT_PASSED
            or not isinstance(evidence.checker_id, str)
            or not evidence.checker_id
            or not isinstance(evidence.checker_version, str)
            or not evidence.checker_version
            or not isinstance(evidence.environment_manifest_digest, str)
            or not evidence.environment_manifest_digest
            or not isinstance(evidence.toolchain, str)
            or not evidence.toolchain):
        return "checker-evidence-missing"
    if evidence.environment_kind != FULL_ENVIRONMENT_KIND:
        return "environment-mismatch"
    if (("environment_manifest_digest" in item
            and item["environment_manifest_digest"]
            != evidence.environment_manifest_digest)
            or (expected_environment_manifest_digest is not None
                and expected_environment_manifest_digest
                != evidence.environment_manifest_digest)):
        return "environment-mismatch"
    if (("toolchain" in item and item["toolchain"] != evidence.toolchain)
            or (expected_toolchain is not None
                and expected_toolchain != evidence.toolchain)):
        return "toolchain-mismatch"
    if isinstance(evidence, AssertedReplayBinding):
        # Complete and consistent, but caller-constructed: a claim,
        # not a check.  This is the self-authorization refusal.
        return "caller-asserted-replay"
    if not _seal_valid(evidence):
        return "checker-evidence-invalid"
    return None


def compression_account(*, source_bytes, expressions, statements, proofs,
                        certificates, relation, statements_before=None,
                        collection_cost=None, generator_cost=None,
                        substitution_cost=None, adapter_cost=None,
                        residual_cost=None, replay_cost=None,
                        replay_bindings=None, replay_evidence=None,
                        expected_environment_manifest_digest=None,
                        expected_toolchain=None):
    """Report one account. ``kolmogorov_claimed`` stays false.

    ``proofs is None`` means the bodies were not extracted, so proof
    savings stay unmeasured. A bare string is not a certificate. A
    numeric consolidation ratio is ``collection / (generator +
    substitutions + adapters + certificate + residual)`` and is reported
    only when each of those costs is a positive integer on a
    checker-validated certificate. ``replay_evidence`` (alias
    ``replay_bindings``) may be a single evidence record, an iterable
    of records, or a dict keyed by payload digest; asserted records
    never reach ``verified-relation``. ``expected_*`` state the
    account's current environment: evidence bound to a different
    manifest digest or toolchain refuses as mismatched/stale rather
    than verifying against a superseded environment.
    ``consolidation_ratio_exact`` is ``[collection_cost, denominator]``
    as exact integers when that verified ratio is measured, else
    ``None`` -- never a verified ratio for an unverified account.
    ``replay_cost`` is recorded separately and is not folded
    into that ratio.
    """
    if replay_bindings is not None and replay_evidence is not None:
        raise ValueError(
            "pass only one of replay_bindings / replay_evidence")
    if replay_evidence is None:
        replay_evidence = replay_bindings
    if replay_evidence is not None and not isinstance(
            replay_evidence,
            (dict, AssertedReplayBinding, CheckerValidatedReplay)):
        # Materialize one-shot iterables: evidence is consulted for
        # refusal, provenance, and evidence class.
        replay_evidence = list(replay_evidence)
    costs = dict(DECLARED_ENCODING_COSTS)
    source_cost = None if source_bytes is None else (
        source_bytes * costs["source_byte"])
    expression_nodes = _nodes(expressions)
    statement_nodes = _nodes(statements)
    statement_nodes_before = _nodes(statements_before)
    statement_cost = None if statement_nodes is None else (
        statement_nodes * costs["statement_node"])
    statement_cost_before = None if statement_nodes_before is None else (
        statement_nodes_before * costs["statement_node"])
    if proofs is None:
        proof_nodes = None
        proof_cost = None
    else:
        proof_nodes = _nodes(proofs)
        proof_cost = proof_nodes * costs["proof_node"]
    # A cost is not a compression ratio. This function has no before/after
    # proof-body pair, so the ratio stays unmeasured.
    proof_compression = "unmeasured"
    consolidation_ratio_exact = None
    if relation not in VERIFIED_CONSOLIDATION_RELATIONS:
        consolidation = None
        consolidation_ratio = None
        consolidation_status = "not-verified-mathematical-consolidation"
        certificate_cost = None
    elif not certificates:
        consolidation = None
        consolidation_ratio = "unmeasured"
        consolidation_status = "certificates-absent"
        certificate_cost = None
    else:
        refusals = [
            _certificate_refusal(
                item, relation, replay_evidence,
                expected_environment_manifest_digest, expected_toolchain)
            for item in certificates]
        refusal = next((item for item in refusals if item), None)
        if refusal is not None:
            consolidation = None
            consolidation_ratio = "unmeasured"
            consolidation_status = refusal
            certificate_cost = None
        else:
            certificate_cost = sum(
                len(item["payload"].encode("utf-8")) * costs["certificate_byte"]
                for item in certificates)
            parts = (collection_cost, generator_cost, substitution_cost,
                     adapter_cost, residual_cost)
            denominator = None
            if certificate_cost and all(
                    _positive_int(part) for part in parts):
                denominator = (generator_cost + substitution_cost
                               + adapter_cost + certificate_cost
                               + residual_cost)
            consolidation_ratio_exact = _exact_ratio(
                collection_cost, denominator)
            if consolidation_ratio_exact is not None:
                consolidation_ratio = (
                    consolidation_ratio_exact[0]
                    / consolidation_ratio_exact[1])
            else:
                consolidation_ratio = "unmeasured"
            validated = [
                _evidence_for(
                    replay_evidence,
                    hashlib.sha256(
                        item["payload"].encode("utf-8")).hexdigest())
                for item in certificates]
            consolidation = {
                "certificate_cost": certificate_cost,
                "statement_cost": statement_cost,
                "relation": relation,
                "collection_cost": collection_cost,
                "generator_cost": generator_cost,
                "substitution_cost": substitution_cost,
                "adapter_cost": adapter_cost,
                "residual_cost": residual_cost,
                "evidence_class": "checker-validated",
                "payload_digests": [
                    evidence.payload_digest for evidence in validated],
                "environment_manifest_digests": [
                    evidence.environment_manifest_digest
                    for evidence in validated],
                "toolchains": [
                    evidence.toolchain for evidence in validated],
                "checker_ids": [
                    evidence.checker_id for evidence in validated],
                "checker_versions": [
                    evidence.checker_version for evidence in validated],
                "checker_results": [
                    evidence.checker_result for evidence in validated],
            }
            consolidation_status = "verified-relation"
    return {
        "source_bytes": source_bytes,
        "source_cost": source_cost,
        "expression_nodes": expression_nodes,
        "statement_nodes": statement_nodes,
        "statement_cost": statement_cost,
        "statement_nodes_before": statement_nodes_before,
        "statement_cost_before": statement_cost_before,
        "proof_nodes": proof_nodes,
        "proof_cost": proof_cost,
        "proof_compression": proof_compression,
        "verified_mathematical_consolidation": consolidation,
        "consolidation_ratio": consolidation_ratio,
        "consolidation_ratio_exact": consolidation_ratio_exact,
        "consolidation_status": consolidation_status,
        "replay_evidence_class": _evidence_class(replay_evidence),
        "certificate_cost": certificate_cost,
        "encoding_costs": costs,
        "relation": relation,
        "collection_cost": collection_cost,
        "generator_cost": generator_cost,
        "substitution_cost": substitution_cost,
        "adapter_cost": adapter_cost,
        "residual_cost": residual_cost,
        "replay_cost": replay_cost,
        "kolmogorov_claimed": False,
    }
