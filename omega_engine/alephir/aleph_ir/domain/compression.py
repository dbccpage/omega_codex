"""Declared-cost compression accounting (domain). Layer: domain, pure. Owns compression_account: declared (not measured) cost accounting for demand-relative compression. A declared ratio is not a verified compression ratio.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass, field

from ..domain.ir import CHILD_POS
from ..domain.replay_receipt import (
    ReceiptRefused, canonical_bytes, validate_receipt,
)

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
    "no replay receipt was supplied: checker-validated evidence exists "
    "only for a SHA-256-bound aleph_ir.replay-receipt/v1 minted from a "
    "hardened verify_replay.verify_pairs run "
    "(infrastructure.replay_receipts.mint_replay_receipt); the partial "
    "env_digest is still never a provenance binding"
)

VERIFIED_CONSOLIDATION_RELATIONS = frozenset({
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
})

# Fixed refusal precedence, most severe first.  Aggregation across
# records and certificates picks the earliest status in this list,
# so the reported refusal never depends on input order.
_REFUSAL_PRECEDENCE = (
    "sorryAx",
    "forbidden-axiom",
    "stale-certificate",
    "failed-rfl",
    "malformed-replay-evidence",
    "conflicting-replay-evidence",
    "bogus-certificate",
    "invalid-digest",
    "unrelated-certificate",
    "checker-evidence-missing",
    "environment-mismatch",
    "toolchain-mismatch",
    "replay-evidence-unbound",
    "caller-asserted-replay",
    # Not a refusal: ranked last so any refusal among the certificates
    # wins the aggregate, and only an all-verified account verifies.
    "verified-relation",
)
_REFUSAL_RANK = {status: rank
                 for rank, status in enumerate(_REFUSAL_PRECEDENCE)}
_HARD_REFUSALS = frozenset(_REFUSAL_PRECEDENCE[:4])
VERIFIED_STATUS = "verified-relation"

_HEX_DIGITS = frozenset("0123456789abcdef")
_STRING_FIELDS = (
    "payload_digest", "relation", "checker_result", "environment_kind",
    "environment_manifest_digest", "toolchain", "checker_id",
    "checker_version",
)
_CLAIM_FIELDS = _STRING_FIELDS + ("axioms", "stale")
_MISSING = object()


class CheckerValidationUnavailable(RuntimeError):
    """Raised when checker-validated replay evidence cannot be minted."""


class CheckerValidationRefused(ValueError):
    """A replay receipt was offered and does not bind the request.

    ``code`` is the receipt refusal (``replay-receipt-*``), the same code
    ``aleph-ir account`` reports for the same receipt.
    """

    def __init__(self, code, detail=""):
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code


@dataclass(frozen=True)
class CheckerValidatedReplay:
    """Output of ``checker_validate_replay`` for one payload and relation.

    ``receipt_json`` is the canonical receipt; ``compression_account``
    re-validates it against ``payload_sha256`` and ``observed_toolchain``
    rather than trusting this object's fields, so constructing one by
    hand confers nothing a forged receipt would not (the receipt is
    integrity-bound, not authenticated).
    """

    payload_sha256: str
    relation: str
    observed_toolchain: str
    receipt_json: str
    receipt_sha256: str


def _encodable_str(value) -> bool:
    if not isinstance(value, str):
        return False
    try:
        value.encode("utf-8")
    except UnicodeEncodeError:
        return False
    return True


def _is_digest(value) -> bool:
    """A SHA-256 hex digest: 64 lowercase hex characters."""
    return (isinstance(value, str) and len(value) == 64
            and all(char in _HEX_DIGITS for char in value))


def _normalize_axioms(axioms):
    """Freeze axioms to a tuple of strings, or return ``None``.

    ``None`` means malformed: a non-iterable, a bytes/dict/set
    container, or a non-string / non-encodable item.  A bare string
    is one axiom, never an iterable of characters (so a certificate
    with ``axioms="sorryAx"`` is refused, not waved through).
    One-shot iterables are materialized exactly once.
    """
    if axioms is None:
        return ()
    if isinstance(axioms, str):
        axioms = (axioms,)
    elif isinstance(axioms, (bytes, dict, set, frozenset)):
        return None
    try:
        items = tuple(axioms)
    except TypeError:
        return None
    if not all(_encodable_str(item) for item in items):
        return None
    return items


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
    Construction validates field shapes (encodable strings, boolean
    ``stale``, iterable-of-strings ``axioms``) and raises
    ``ValueError`` otherwise; digest *format* is left to the account,
    which refuses a malformed digest by name so the defective claim
    remains representable as diagnostics.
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
        if isinstance(self.checker_result, bool):
            # Legacy positional/keyword spelling: True meant passed.
            object.__setattr__(
                self, "checker_result",
                CHECKER_RESULT_PASSED if self.checker_result
                else CHECKER_RESULT_FAILED)
        if self.replay_passed is not None:
            if not isinstance(self.replay_passed, bool):
                raise ValueError("replay_passed must be a bool or None")
            derived = (CHECKER_RESULT_PASSED if self.replay_passed
                       else CHECKER_RESULT_FAILED)
            if self.checker_result and self.checker_result != derived:
                raise ValueError(
                    "replay_passed and checker_result disagree: "
                    f"{self.replay_passed!r} vs {self.checker_result!r}")
            object.__setattr__(self, "checker_result", derived)
        for name in _STRING_FIELDS:
            if not _encodable_str(getattr(self, name)):
                raise ValueError(f"{name} must be an encodable string")
        if not isinstance(self.stale, bool):
            raise ValueError("stale must be a bool")
        axioms = _normalize_axioms(self.axioms)
        if axioms is None:
            raise ValueError("axioms must be an iterable of strings")
        object.__setattr__(self, "axioms", axioms)
        object.__setattr__(
            self, "replay_passed",
            self.checker_result == CHECKER_RESULT_PASSED)


# Backwards-compatible name.  It is, and always was, caller-asserted;
# the old behaviour of letting it authorize ``verified-relation`` was
# the self-authorization defect this module now refuses.
ReplayBinding = AssertedReplayBinding


def checker_validate_replay(payload, relation, receipt=None, *,
                            observed_toolchain=None):
    """Validate a hardened Lean replay receipt for ``payload``/``relation``.

    The sole producer seam for checker-validated evidence.  Without a
    receipt it refuses with ``CheckerValidationUnavailable`` (nothing is
    simulated).  With one it requires an ``aleph_ir.replay-receipt/v1``
    whose SHA-256 recomputes, whose ``payload_sha256`` is the SHA-256 of
    ``payload``, whose toolchain equals ``observed_toolchain`` (measured
    by infrastructure, ``verify_env.toolchain_string``; see
    ``replay_receipts.validate_live``), whose axioms are inside the
    standard allowlist by exact name, whose kernel/policy flags are true,
    whose two declarations differ, and whose verify class promotes
    ``relation``.  Anything else raises ``CheckerValidationRefused``.
    Malformed ``payload``/``relation`` raise ``ValueError`` first.
    """
    if not _encodable_str(payload) or not payload:
        raise ValueError("payload must be a non-empty encodable string")
    if not _encodable_str(relation) \
            or relation not in VERIFIED_CONSOLIDATION_RELATIONS:
        raise ValueError(f"not a verifiable relation: {relation!r}")
    if receipt is None:
        raise CheckerValidationUnavailable(
            CHECKER_VALIDATION_UNAVAILABLE_REASON)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    try:
        validate_receipt(receipt, payload_sha256=digest,
                         observed_toolchain=observed_toolchain,
                         relation=relation)
    except ReceiptRefused as exc:
        raise CheckerValidationRefused(exc.code, exc.detail) from None
    return CheckerValidatedReplay(
        payload_sha256=digest, relation=relation,
        observed_toolchain=observed_toolchain,
        receipt_json=canonical_bytes(receipt).decode("utf-8"),
        receipt_sha256=receipt["receipt_sha256"])


def _checker_validated(evidence, digest, relation, certificate):
    """``verified-relation`` if a checker-validated receipt binds this
    certificate, a receipt refusal code if one is offered and fails,
    else ``None``.  The receipt is re-validated here; the wrapper's own
    fields are not trusted."""
    import json as _json
    offered = [item for item in evidence
               if isinstance(item, CheckerValidatedReplay)
               and item.payload_sha256 == digest
               and item.relation == relation]
    if not offered:
        return None
    status = None
    for item in offered:
        try:
            receipt = _json.loads(item.receipt_json)
            validate_receipt(receipt, payload_sha256=digest,
                             observed_toolchain=item.observed_toolchain,
                             relation=relation)
        except (ReceiptRefused, ValueError, TypeError):
            status = status or "malformed-replay-evidence"
            continue
        if "toolchain" in certificate \
                and certificate["toolchain"] != receipt["toolchain"]:
            status = status or "toolchain-mismatch"
            continue
        return VERIFIED_STATUS
    return status


def node_count(tree) -> int:
    """Count statement/expression nodes; malformed trees count 0.

    Iterative with an ancestor set, so deep trees do not exhaust the
    recursion limit and a cyclic tree terminates (the cycle edge
    counts nothing) while a shared subtree counts at each use.
    """
    total = 0
    path = set()
    stack = [(tree, False)]
    while stack:
        node, exiting = stack.pop()
        if exiting:
            path.discard(id(node))
            continue
        if not isinstance(node, list) or not node \
                or not isinstance(node[0], str) or id(node) in path:
            continue
        total += 1
        path.add(id(node))
        stack.append((node, True))
        for index in reversed(CHILD_POS.get(node[0], ())):
            if index < len(node):
                stack.append((node[index], False))
    return total


def _materialize_trees(name, trees):
    """Materialize a tree collection once; ``None`` stays unmeasured."""
    if trees is None:
        return None
    if isinstance(trees, (str, bytes, dict)):
        raise ValueError(f"{name} must be an iterable of trees or None")
    try:
        return tuple(trees)
    except TypeError:
        raise ValueError(
            f"{name} must be an iterable of trees or None") from None


def _nodes(trees):
    if trees is None:
        return None
    return sum(node_count(tree) for tree in trees)


def _nonnegative_int(value):
    return isinstance(value, int) and not isinstance(value, bool) \
        and value >= 0


def _positive_int(value):
    return isinstance(value, int) and not isinstance(value, bool) \
        and value > 0


def _validate_cost(name, value):
    """A declared cost: ``None`` (missing/unmeasured) or an int >= 0.

    Zero is a measured/declared zero and stays distinct from
    ``None``; booleans, floats, strings, and negatives are shape
    errors, not costs.
    """
    if value is not None and not _nonnegative_int(value):
        raise ValueError(f"{name} must be a nonnegative int or None")
    return value


def _exact_ratio(collection_cost, denominator):
    """Exact integer ratio ``[collection, denominator]`` or ``None``.

    Retained as an independently tested utility for a future
    verified path; never reported for unverified accounts.  The
    denominator must be a positive integer; a zero collection cost
    is a real zero (``[0, denominator]``), distinct from a missing
    cost (``None`` -> ``None``).  Integers only -- no float enters
    the exact pair.
    """
    if _nonnegative_int(collection_cost) and _positive_int(denominator):
        return [collection_cost, denominator]
    return None


def _forbidden_axiom(axioms):
    """Refusal status for a forbidden axiom, else ``None``.

    ``sorryAx`` outranks other forbidden markers regardless of the
    order axioms are listed in.
    """
    if any("sorryAx" in axiom for axiom in axioms):
        return "sorryAx"
    if any(marker in axiom for axiom in axioms
           for marker in FORBIDDEN_AXIOM_MARKERS):
        return "forbidden-axiom"
    return None


def _normalize_evidence(replay_evidence):
    """Materialize evidence once as ``(address, item)`` entries.

    ``address`` is the dict key a record was filed under, or ``None``
    for unaddressed records.  A dict-addressed record is applicable
    only under its own payload digest; filing a record under a
    different key does not make it evidence for that key.  A single
    record, an iterable of records (one-shot generators included,
    consumed exactly once), a dict keyed by payload digest, and
    ``None`` are accepted; a string/bytes or non-iterable container
    is a shape error.  Items that are not ``AssertedReplayBinding``
    (plain dicts, lists, ...) are preserved as non-evidence: they
    cannot verify anything and leave the account unbound.
    """
    if replay_evidence is None:
        return ()
    if isinstance(replay_evidence, AssertedReplayBinding):
        return ((None, replay_evidence),)
    if isinstance(replay_evidence, dict):
        entries = tuple(replay_evidence.items())
        for address, _item in entries:
            if not _encodable_str(address):
                raise ValueError(
                    "replay evidence dict keys must be digest strings")
        return entries
    if isinstance(replay_evidence, (str, bytes)):
        raise ValueError(
            "replay evidence must be a record, an iterable of "
            "records, a dict keyed by payload digest, or None")
    try:
        items = tuple(replay_evidence)
    except TypeError:
        raise ValueError(
            "replay evidence must be a record, an iterable of "
            "records, a dict keyed by payload digest, or None") from None
    return tuple((None, item) for item in items)


def _binding_well_formed(item) -> bool:
    """All bound fields present and correctly shaped.

    Catches partially initialized objects (``object.__new__`` without
    ``__init__``) and post-construction tampering, which bypass the
    constructor's validation.  Unset defaulted fields read as the
    dataclass defaults, which is exactly the equivalent sparse
    claim, so those refuse on their (missing) merits instead.
    """
    for name in _STRING_FIELDS:
        if not _encodable_str(getattr(item, name, _MISSING)):
            return False
    axioms = getattr(item, "axioms", _MISSING)
    if not isinstance(axioms, tuple) \
            or not all(_encodable_str(axiom) for axiom in axioms):
        return False
    return isinstance(getattr(item, "stale", _MISSING), bool)


def _bound_tuple(item):
    return tuple(getattr(item, name) for name in _CLAIM_FIELDS)


def _evidence_candidates(entries, digest):
    """Well-formed asserted records bound to ``digest``, any relation."""
    return tuple(
        item for address, item in entries
        if address in (None, digest)
        and isinstance(item, AssertedReplayBinding)
        and _binding_well_formed(item)
        and item.payload_digest == digest)


def _evidence_for(entries, digest, relation):
    """Applicable evidence: well-formed, digest and relation matching."""
    return tuple(item for item in _evidence_candidates(entries, digest)
                 if item.relation == relation)


def _evidence_class(applicable):
    """Class of the applicable evidence only; unrelated is ``none``."""
    return "caller-asserted" if applicable else "none"


def _record_refusal(item, certificate):
    """Diagnostic refusal for one applicable asserted record.

    Always a refusal: the best a caller-asserted claim can reach is
    ``caller-asserted-replay``.  Manifest/toolchain disagreement is
    between the certificate's claim and the binding's claim; neither
    side is independent evidence of the current environment.
    """
    if item.stale:
        return "stale-certificate"
    refusal = _forbidden_axiom(item.axioms)
    if refusal:
        return refusal
    if item.checker_result == CHECKER_RESULT_FAILED:
        return "failed-rfl"
    if item.checker_result != CHECKER_RESULT_PASSED \
            or not item.checker_id or not item.checker_version \
            or not item.environment_manifest_digest \
            or not item.toolchain:
        return "checker-evidence-missing"
    if not _is_digest(item.environment_manifest_digest):
        return "invalid-digest"
    if item.environment_kind != FULL_ENVIRONMENT_KIND:
        return "environment-mismatch"
    if "environment_manifest_digest" in certificate \
            and certificate["environment_manifest_digest"] \
            != item.environment_manifest_digest:
        return "environment-mismatch"
    if "toolchain" in certificate \
            and certificate["toolchain"] != item.toolchain:
        return "toolchain-mismatch"
    return "caller-asserted-replay"


def _evidence_refusal(entries, digest, relation, certificate):
    """Order-independent refusal from all evidence for one payload."""
    applicable = _evidence_for(entries, digest, relation)
    malformed_applicable = any(
        address in (None, digest)
        and isinstance(item, AssertedReplayBinding)
        and not _binding_well_formed(item)
        and getattr(item, "payload_digest", None) == digest
        and getattr(item, "relation", None) == relation
        for address, item in entries)
    if applicable:
        statuses = [_record_refusal(item, certificate)
                    for item in applicable]
        if malformed_applicable:
            statuses.append("malformed-replay-evidence")
        distinct_claims = {_bound_tuple(item) for item in applicable}
        if len(distinct_claims) > 1 \
                and not _HARD_REFUSALS.intersection(statuses):
            # Disagreeing claims about the same payload and relation
            # are a conflict, not a race the first record wins.
            # Identical duplicates are one claim repeated.
            statuses.append("conflicting-replay-evidence")
        return min(statuses, key=_REFUSAL_RANK.__getitem__)
    statuses = []
    if malformed_applicable:
        statuses.append("malformed-replay-evidence")
    for address, item in entries:
        if address not in (None, digest) \
                or not isinstance(item, AssertedReplayBinding):
            continue
        if not _binding_well_formed(item):
            # A malformed record filed for this payload, or one too
            # partial to establish what it binds, is named as such
            # rather than silently ignored.
            if getattr(item, "payload_digest", None) == digest \
                    or not _encodable_str(
                        getattr(item, "payload_digest", _MISSING)):
                statuses.append("malformed-replay-evidence")
            continue
        if item.payload_digest == digest:
            # Well-formed, this payload, a different relation.
            statuses.append("unrelated-certificate")
        elif not _is_digest(item.payload_digest):
            statuses.append("invalid-digest")
    if not statuses:
        return "replay-evidence-unbound"
    return min(statuses, key=_REFUSAL_RANK.__getitem__)


def _certificate_refusal(item, relation, entries, checker_evidence=()):
    """``(refusal_status, applicable_evidence)`` for one certificate.

    Every certificate refuses: payload integrity plus a
    caller-asserted claim cannot reach ``verified-relation``.
    Applicable evidence is reported for the evidence class even when
    the certificate itself is stale or forbidden, provided the
    payload integrity check passes; a tampered payload makes no
    evidence applicable to it.
    """
    if not isinstance(item, dict):
        return "bogus-certificate", ()
    payload = item.get("payload")
    digest = item.get("digest")
    integrity_ok = _encodable_str(payload) and bool(payload) \
        and _is_digest(digest) \
        and hashlib.sha256(payload.encode("utf-8")).hexdigest() == digest
    applicable = _evidence_for(entries, digest, relation) \
        if integrity_ok else ()
    stale = item.get("stale", False)
    if not isinstance(stale, bool):
        return "bogus-certificate", applicable
    if stale:
        return "stale-certificate", applicable
    axioms = _normalize_axioms(item.get("axioms"))
    if axioms is None:
        return "bogus-certificate", applicable
    refusal = _forbidden_axiom(axioms)
    if refusal:
        return refusal, applicable
    if item.get("relation") != relation:
        return "unrelated-certificate", applicable
    if item.get("replay") == "failed-rfl":
        return "failed-rfl", applicable
    if not _encodable_str(payload) or not payload:
        return "bogus-certificate", applicable
    if not _is_digest(digest):
        return "invalid-digest", applicable
    if not integrity_ok:
        # Changed payload (or a digest copied from another payload).
        return "bogus-certificate", applicable
    checked = _checker_validated(checker_evidence, digest, relation, item)
    if checked is not None:
        return checked, applicable
    return _evidence_refusal(entries, digest, relation, item), applicable


def _normalize_certificates(certificates):
    """Materialize certificates once.

    Returns ``(tuple, malformed_container)``.  ``None`` and an empty
    iterable mean absent; a bare string/dict or a non-iterable is a
    malformed container and refuses as ``bogus-certificate`` rather
    than being iterated character-by-character or key-by-key.
    """
    if certificates is None:
        return (), False
    if isinstance(certificates, (str, bytes, dict)):
        return (), True
    try:
        return tuple(certificates), False
    except TypeError:
        return (), True


def compression_account(*, source_bytes, expressions, statements, proofs,
                        certificates, relation, statements_before=None,
                        collection_cost=None, generator_cost=None,
                        substitution_cost=None, adapter_cost=None,
                        residual_cost=None, replay_cost=None,
                        replay_bindings=None, replay_evidence=None,
                        checker_evidence=None):
    """Report one account. ``kolmogorov_claimed`` stays false.

    ``proofs is None`` means the bodies were not extracted, so proof
    savings stay unmeasured; ``proofs=[]`` is a measured zero, and
    the two stay distinct, as do zero and missing (``None``) costs.
    Encoding costs are declared, not measured.  A bare string is
    not a certificate.  ``replay_evidence`` (alias
    ``replay_bindings``; pass only one) may be a single asserted
    record, an iterable of records, or a dict keyed by payload
    digest.  No ``expected_*`` environment parameters are accepted:
    caller-supplied expected values are not independent evidence of
    the current environment and must not enable verification (see
    module docstring).  ``verified_mathematical_consolidation`` is
    always ``None``, ``consolidation_ratio`` is ``None`` for a
    non-verifiable relation and ``"unmeasured"`` otherwise, and
    ``consolidation_ratio_exact`` is ``None`` unless every certificate
    is bound by a ``checker_validate_replay`` result in
    ``checker_evidence`` (ALEPHIR_REFACTOR_004): then the status is
    ``verified-relation``, ``verified_mathematical_consolidation`` is
    ``True``, ``certificate_cost`` is the certificate payload bytes and
    the exact ratio is ``[collection_cost, generator + substitution +
    adapter + certificate + residual]`` when every cost is declared.
    Caller-asserted evidence still never verifies.  ``replay_cost`` is
    recorded separately and is not folded into any ratio.
    """
    if not _encodable_str(relation):
        raise ValueError("relation must be a string")
    if replay_bindings is not None and replay_evidence is not None:
        raise ValueError(
            "pass only one of replay_bindings / replay_evidence")
    if replay_evidence is None:
        replay_evidence = replay_bindings
    entries = _normalize_evidence(replay_evidence)
    if checker_evidence is None:
        checker_evidence = ()
    elif isinstance(checker_evidence, CheckerValidatedReplay):
        checker_evidence = (checker_evidence,)
    else:
        try:
            checker_evidence = tuple(checker_evidence)
        except TypeError:
            raise ValueError(
                "checker_evidence must be a CheckerValidatedReplay, an "
                "iterable of them, or None") from None
    source_bytes = _validate_cost("source_bytes", source_bytes)
    collection_cost = _validate_cost("collection_cost", collection_cost)
    generator_cost = _validate_cost("generator_cost", generator_cost)
    substitution_cost = _validate_cost(
        "substitution_cost", substitution_cost)
    adapter_cost = _validate_cost("adapter_cost", adapter_cost)
    residual_cost = _validate_cost("residual_cost", residual_cost)
    replay_cost = _validate_cost("replay_cost", replay_cost)
    expressions = _materialize_trees("expressions", expressions)
    statements = _materialize_trees("statements", statements)
    statements_before = _materialize_trees(
        "statements_before", statements_before)
    proofs = _materialize_trees("proofs", proofs)
    certificates, malformed_certificates = _normalize_certificates(
        certificates)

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
    proof_nodes = _nodes(proofs)
    proof_cost = None if proof_nodes is None else (
        proof_nodes * costs["proof_node"])
    # A cost is not a compression ratio. This function has no before/after
    # proof-body pair, so the ratio stays unmeasured.
    proof_compression = "unmeasured"

    applicable = ()
    if relation not in VERIFIED_CONSOLIDATION_RELATIONS:
        consolidation_ratio = None
        consolidation_status = "not-verified-mathematical-consolidation"
    elif malformed_certificates:
        consolidation_ratio = "unmeasured"
        consolidation_status = "bogus-certificate"
    elif not certificates:
        consolidation_ratio = "unmeasured"
        consolidation_status = "certificates-absent"
    else:
        results = [_certificate_refusal(item, relation, entries,
                                        checker_evidence)
                   for item in certificates]
        consolidation_status = min(
            (status for status, _applicable in results),
            key=_REFUSAL_RANK.__getitem__)
        consolidation_ratio = "unmeasured"
        applicable = tuple(
            item for _status, items in results for item in items)
    verified = consolidation_status == VERIFIED_STATUS
    certificate_cost = None
    ratio_exact = None
    if verified:
        certificate_cost = sum(len(item["payload"].encode("utf-8"))
                               for item in certificates)
        parts = (generator_cost, substitution_cost, adapter_cost,
                 certificate_cost, residual_cost)
        if all(part is not None for part in parts):
            ratio_exact = _exact_ratio(collection_cost, sum(parts))
        consolidation_ratio = ratio_exact if ratio_exact is not None \
            else "unmeasured"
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
        "verified_mathematical_consolidation": True if verified else None,
        "consolidation_ratio": consolidation_ratio,
        "consolidation_ratio_exact": ratio_exact,
        "consolidation_status": consolidation_status,
        "replay_evidence_class": ("checker-validated" if verified
                                  else _evidence_class(applicable)),
        "certificate_cost": certificate_cost,
        "encoding_costs": costs,
        "encoding_cost_basis": "declared-not-measured",
        "relation": relation,
        "collection_cost": collection_cost,
        "generator_cost": generator_cost,
        "substitution_cost": substitution_cost,
        "adapter_cost": adapter_cost,
        "residual_cost": residual_cost,
        "replay_cost": replay_cost,
        "kolmogorov_claimed": False,
    }
