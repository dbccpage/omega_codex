"""SHA-256-bound replay receipts (ALEPHIR_REFACTOR_004). Layer: domain, pure.

AuthorityEffect: None.

A replay receipt (``aleph_ir.replay-receipt/v1``) records one hardened
TARGET 001 Lean check (``verify_replay.verify_pairs``): which declarations
were compared, the relation the elaborated contract promoted, the full-name
axiom census, the toolchain, and digests of the checked source, the checked
log and the verifier code. ``receipt_sha256`` is SHA-256 over the receipt
without that field, serialized with sorted keys, compact separators and
UTF-8 (``ensure_ascii=False``) -- the same bytes Rust ``serde_json`` emits,
so ``aleph-ir account`` recomputes the same digest
(``src/alephir/src/domain/accounting.rs``).

The receipt is integrity-bound, not authenticated: there is no signature,
so anyone who can run SHA-256 can seal a receipt. Validation therefore
checks binding and consistency (payload digest, observed toolchain, axiom
allowlist by exact full name, kernel and policy flags, non-circular pair,
class-to-relation mapping); it does not prove the receipt came from a Lean
process, and it never establishes verified consolidation (final repair
F01/F02). That trust boundary is recorded in ALEPHIR_REFACTOR_004_RECEIPT.md.
"""
from __future__ import annotations

import hashlib
import json

REPLAY_RECEIPT_SCHEMA = "aleph_ir.replay-receipt/v1"
STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
AXIOM_POLICY_NAME = "standard-mathematical"

# verify_replay class -> the consolidation relation it promotes.  Only
# full-domain classes; conditional/specialized/vacuous never consolidate.
VERIFIED_CLASS_RELATION = {
    "exact-structural": "exact structural agreement",
    "proved-propositional": "propositional equality",
    "proved-logical-iff": "logical equivalence",
}

_DIGEST_FIELDS = ("checked_source_sha256", "checked_log_sha256",
                  "verifier_sha256")
_HEX = frozenset("0123456789abcdef")


class ReceiptRefused(ValueError):
    """A receipt that does not bind what it is offered for."""

    def __init__(self, code, detail=""):
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code
        self.detail = detail


def is_digest(value) -> bool:
    return isinstance(value, str) and len(value) == 64 \
        and all(char in _HEX for char in value)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def receipt_digest(receipt: dict) -> str:
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    return hashlib.sha256(canonical_bytes(body)).hexdigest()


def seal(body: dict) -> dict:
    """Return ``body`` with ``receipt_sha256`` set over the rest."""
    sealed = {k: v for k, v in body.items() if k != "receipt_sha256"}
    sealed["receipt_sha256"] = receipt_digest(sealed)
    return sealed


def validate_receipt(receipt, *, payload_sha256, observed_toolchain,
                     relation=None):
    """Check a receipt; return it unchanged or raise ``ReceiptRefused``.

    Check order (and refusal codes) are the Rust ``validate_receipt``'s:
    schema, digest, payload, toolchain, axioms, flags, circularity,
    class/relation, digest fields.  ``relation``, when given, must be the
    relation the receipt promotes.
    """
    if not isinstance(receipt, dict) \
            or receipt.get("schema") != REPLAY_RECEIPT_SCHEMA:
        raise ReceiptRefused("replay-receipt-schema", "schema")
    declared = receipt.get("receipt_sha256")
    if not is_digest(declared) or receipt_digest(receipt) != declared:
        raise ReceiptRefused("replay-receipt-digest-mismatch",
                             "receipt_sha256 does not recompute")
    if receipt.get("payload_sha256") != payload_sha256:
        raise ReceiptRefused("replay-receipt-payload-mismatch",
                             "receipt is bound to a different payload")
    toolchain = receipt.get("toolchain")
    if not isinstance(toolchain, str) or not toolchain \
            or not isinstance(observed_toolchain, str) \
            or toolchain != observed_toolchain:
        raise ReceiptRefused("replay-receipt-toolchain-mismatch",
                             f"{toolchain!r} vs {observed_toolchain!r}")
    axioms = receipt.get("axioms")
    if not isinstance(axioms, list) \
            or not all(isinstance(a, str) for a in axioms):
        raise ReceiptRefused("replay-receipt-schema", "axioms")
    outside = sorted(a for a in axioms if a not in STANDARD_AXIOMS)
    if outside or receipt.get("axiom_policy") != AXIOM_POLICY_NAME:
        raise ReceiptRefused("replay-receipt-axiom-outside-allowlist",
                             str(outside))
    if not all(receipt.get(k) is True for k in
               ("kernel_checked", "policy_checked", "edge_promoted")):
        raise ReceiptRefused("replay-receipt-not-kernel-checked")
    left, right = receipt.get("left"), receipt.get("right")
    if not isinstance(left, str) or not isinstance(right, str) \
            or not left or not right or left == right:
        raise ReceiptRefused("replay-receipt-circular")
    cls = receipt.get("verify_class")
    promoted = VERIFIED_CLASS_RELATION.get(cls) if isinstance(cls, str) \
        else None
    if promoted is None or receipt.get("relation") != promoted \
            or (relation is not None and relation != promoted):
        raise ReceiptRefused("replay-receipt-relation",
                             f"{cls!r} -> {receipt.get('relation')!r}")
    for key in _DIGEST_FIELDS:
        if not is_digest(receipt.get(key)):
            raise ReceiptRefused("replay-receipt-schema", key)
    return receipt
