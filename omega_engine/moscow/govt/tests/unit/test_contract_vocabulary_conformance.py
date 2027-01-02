"""The contract corpus and the code must use one vocabulary.

Two fields carry the whole governance system: ``authority_effect`` and the
declared ``refusals.may_emit``. Both had drifted.

- ``authority_effect`` is spelled eight ways across the corpus for five
  concepts, and the kernel uses a ninth (PascalCase). A gate comparing string
  equality could not have worked.
- The solver contract declares three refusal codes; the Rust emitted entirely
  different names, so a gate keyed on ``finding_kind`` would have matched
  nothing.

These tests do not require the corpus to be *spelled* consistently. They require
that every declared value **parses to a known concept**, and that the Rust
refusal vocabulary is exactly the declared one. Normalizing 643 YAML files is a
separate, reviewable change; making the vocabulary enforceable is this one.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib

import pytest
import yaml

from omega_engine_governance.contracts.authority_effect import (
    AuthorityEffectValue,
    AuthorityRung,
    UnknownAuthorityEffect,
    is_ladder_rung,
    parse_authority_effect,
    rung_at_or_below,
)

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
_CONTRACTS = _REPO_ROOT / "omega_engine_governance" / "contracts"
_REFUSAL_CLASS_RS = (
    _REPO_ROOT / "omega_engine" / "crates_rs" / "omega_types" / "src" / "refusal_class.rs"
)


def _contracts() -> list[pathlib.Path]:
    return sorted(_CONTRACTS.rglob("*.contract.yaml"))


def _load(path: pathlib.Path) -> dict:
    try:
        return yaml.safe_load(path.read_text(encoding="utf-8")) or {}
    except yaml.YAMLError:
        return {}


# --------------------------------------------------------------------------
# authority_effect
# --------------------------------------------------------------------------


def test_the_corpus_is_large_enough_to_be_meaningful() -> None:
    """Guard the degenerate pass: an empty glob would make everything below green."""
    assert len(_contracts()) > 500


def test_every_declared_authority_effect_parses() -> None:
    """No contract may carry a value the code cannot classify."""
    offenders = []
    for path in _contracts():
        descriptor = _load(path).get("descriptor") or {}
        if "authority_effect" not in descriptor:
            continue
        try:
            parse_authority_effect(descriptor["authority_effect"])
        except UnknownAuthorityEffect as error:
            offenders.append(f"{path.relative_to(_REPO_ROOT)}: {error}")

    assert not offenders, "unparseable authority_effect values:\n" + "\n".join(offenders)


def test_known_spellings_collapse_to_the_kernel_vocabulary() -> None:
    assert parse_authority_effect("none") is AuthorityEffectValue.NONE
    assert parse_authority_effect("None") is AuthorityEffectValue.NONE
    assert parse_authority_effect(None) is AuthorityEffectValue.NONE
    assert parse_authority_effect("evidence_only") is AuthorityEffectValue.EVIDENCE_ONLY
    assert parse_authority_effect("fact_only") is AuthorityEffectValue.FACT_ONLY
    assert parse_authority_effect("StateTransition") is AuthorityEffectValue.STATE_TRANSITION
    assert (
        parse_authority_effect("authorizes_transition") is AuthorityEffectValue.STATE_TRANSITION
    )


def test_an_unrecognised_spelling_raises_rather_than_defaulting() -> None:
    """The one direction this field must never fail in.

    Defaulting a typo to NONE would make it read as "carries no authority",
    which is precisely the smuggling the firewall exists to prevent.
    """
    for bad in ("nonee", "None ish", "authorized", "", "  "):
        with pytest.raises(UnknownAuthorityEffect):
            parse_authority_effect(bad)
    with pytest.raises(UnknownAuthorityEffect):
        parse_authority_effect(42)


def test_requests_decision_is_not_a_ladder_rung() -> None:
    """It is a different axis and must not be ordered against effects."""
    value = parse_authority_effect("requests_decision")
    assert value is AuthorityEffectValue.REQUESTS_DECISION
    assert not is_ladder_rung(value)
    with pytest.raises(UnknownAuthorityEffect):
        rung_at_or_below(value, AuthorityRung.STATE_TRANSITION)


def test_the_ladder_orders_as_declared() -> None:
    assert rung_at_or_below(AuthorityEffectValue.NONE, AuthorityRung.NONE)
    assert rung_at_or_below(AuthorityEffectValue.NONE, AuthorityRung.STATE_TRANSITION)
    assert rung_at_or_below(AuthorityEffectValue.EVIDENCE_ONLY, AuthorityRung.FACT_ONLY)
    assert not rung_at_or_below(AuthorityEffectValue.FACT_ONLY, AuthorityRung.EVIDENCE_ONLY)
    assert not rung_at_or_below(
        AuthorityEffectValue.STATE_TRANSITION, AuthorityRung.FACT_ONLY
    )


def test_almost_every_contract_declares_no_authority() -> None:
    """The estate's baseline. A drift here is a governance event, not a typo."""
    counts: dict[AuthorityEffectValue, int] = {}
    for path in _contracts():
        descriptor = _load(path).get("descriptor") or {}
        if "authority_effect" not in descriptor:
            continue
        value = parse_authority_effect(descriptor["authority_effect"])
        counts[value] = counts.get(value, 0) + 1

    # A proportion, not a count. This asserted `> 700`, which measured the size
    # of the estate rather than its authority discipline: thinning the corpus
    # failed the test without a single contract changing what it declares.
    declared = sum(counts.values())
    assert declared > 0, "no contract declares an authority_effect at all"
    shape = {k.name: v for k, v in counts.items()}

    none_share = counts.get(AuthorityEffectValue.NONE, 0) / declared
    assert none_share > 0.85, f"only {none_share:.1%} of {declared} carry None; {shape}"

    # The claim that actually matters. EvidenceOnly is not authority -- it is
    # the rung below FactOnly -- so the invariant is that the rungs which DO
    # confer authority stay exceptional, not that every other value is absent.
    authority_bearing = counts.get(AuthorityEffectValue.FACT_ONLY, 0) + counts.get(
        AuthorityEffectValue.STATE_TRANSITION, 0
    )
    assert authority_bearing <= 10, (
        f"{authority_bearing} contracts declare an authority-bearing effect; {shape}"
    )
    # Transition authority is exceptional and must stay that way.
    assert counts.get(AuthorityEffectValue.STATE_TRANSITION, 0) <= 5


# --------------------------------------------------------------------------
# refusal vocabulary
# --------------------------------------------------------------------------

#: The governed refusal classes every crate contract declares.
GOVERNED_CLASSES = {
    "REFUSAL_INVALID_ARGUMENTS",
    "REFUSAL_GATE_FAILED",
    "REFUSAL_INVARIANT_BREACH",
}

#: The Routing Axis, declared verbatim in
#: `.claude/rules/authority/rl_gtla_rules_rubric.md` sections 4 and 6. These are
#: PascalCase BY DOCTRINE and are not refusal codes at all -- they are terminal
#: routing values on a different axis.
ROUTING_TERMINALS = {
    "CheckPassed",
    "RequiresLift",
    "Repair",
    "Refusal",
    "NoRule",
    "BudgetUnknown",
    "Refused",
}

#: Contracts currently recording Routing Axis values under `refusals.may_emit`.
#:
#: This is axis collapse. Rubric section 4 requires the Diagnostic, Routing,
#: Extension and Authority axes to stay separate with zero implicit coercions,
#: and a routing terminal filed as a refusal has crossed two of them. The set is
#: frozen here as a ratchet rather than repaired in place: fixing it means
#: moving values to a `terminals` block, which changes contract shape and
#: belongs in its own reviewed change. What this must not do is grow.
KNOWN_AXIS_COLLAPSE = {
    "contracts_omega_engine_crates/engine/multipath_iterator.contract.yaml",
}


#: PascalCase refusal codes that are NOT Routing Axis terminals.
#:
#: A third naming convention, confined to three contracts. They are not renamed
#: here because at least one is consumed as a literal string elsewhere
#: (`DetectorInadequate` in `crates/discrete_deformation_algebra/dda_demos.py`),
#: so a sweep would break working code. Frozen as a ratchet: the set may shrink
#: when a code is migrated together with its consumers, and must never grow.
KNOWN_PASCAL_REFUSAL_CODES = {
    "BudgetExhausted",
    "Cancelled",
    "DetectorInadequate",
    "Incomparable",
    "Invalid",
    "InvalidActionLicense",
    "InvalidInputFormat",
    "LicenseExpired",
    "LicenseTargetMismatch",
    "MissingActionLicense",
    "PreconditionsUnsatisfied",
    "StateVersionMismatch",
    "TransitionExecutionFailure",
    "TriRefused(NumericUndecidable)",
}


def _relative(path: pathlib.Path) -> str:
    return str(path.relative_to(_CONTRACTS)).replace("\\", "/")


def _refusals(path: pathlib.Path) -> list[str]:
    descriptor = _load(path).get("descriptor") or {}
    values = (descriptor.get("refusals") or {}).get("may_emit") or []
    return [value for value in values if isinstance(value, str)]


def _rust_refusal_codes() -> set[str]:
    """The codes `RefusalClass::code` returns, read from the Rust source."""
    import re

    text = _REFUSAL_CLASS_RS.read_text(encoding="utf-8")
    body = text.split("pub const fn code(self)", 1)[1].split("}", 1)[0]
    return set(re.findall(r'"(REFUSAL_[A-Z_]+)"', body))


def test_rust_declares_exactly_the_governed_refusal_classes() -> None:
    """Both directions.

    A missing class means the Rust cannot emit a refusal the contract promises.
    An extra one means the Rust can emit a class no contract admits, which is a
    silent widening of a governed vocabulary.
    """
    rust = _rust_refusal_codes()
    assert rust, "could not read RefusalClass::code from the Rust source"
    assert rust == GOVERNED_CLASSES


def test_the_governed_classes_are_the_dominant_vocabulary() -> None:
    uses = 0
    for path in _contracts():
        uses += sum(1 for code in _refusals(path) if code in GOVERNED_CLASSES)
    assert uses > 250, f"governed classes used only {uses} times; vocabulary may have drifted"


def test_every_refusal_code_is_in_an_admitted_convention() -> None:
    """Three admitted shapes, plus a frozen set of legacy exceptions.

    - `REFUSAL_*` is a governed class.
    - `SCREAMING_SNAKE` is a domain-specific refusal code.
    - PascalCase is admissible only as a declared Routing Axis terminal.
    - `FW-SCREAMING-KEBAB` is the Symbol Game firewall refusal vocabulary.

    Anything outside those, and outside the frozen legacy set, is a fifth
    convention nobody decided on.

    The `FW-` shape was admitted on 2026-09-04, and the distinction matters:
    it was not a convention nobody decided on, it was one this test had never
    been told about. Seven codes -- `FW-CARRIER-CODEPOINT`,
    `FW-CARRIER-MISMATCH`, `FW-DUPLICATE-KEY`, `FW-MOVE`,
    `FW-PRESENTATION-UNKNOWN`, `FW-STATEMENT-ILL-FORMED`, `FW-UNKNOWN-FIELD` --
    are used consistently across the Symbol Game contract packet, are
    enumerable from source, and are the subject of a standing public claim
    about that module's refusal surface.

    Admitted narrowly. `FW-` and nothing else: the pattern below will not
    accept a second kebab-case prefix invented later, which is what the rule
    is actually for.
    """
    import re

    offenders = []
    for path in _contracts():
        for code in _refusals(path):
            if code in GOVERNED_CLASSES or code in ROUTING_TERMINALS:
                continue
            if code in KNOWN_PASCAL_REFUSAL_CODES:
                continue
            if re.fullmatch(r"[A-Z][A-Z0-9_]*", code):
                continue
            if re.fullmatch(r"FW-[A-Z][A-Z0-9]*(-[A-Z][A-Z0-9]*)*", code):
                continue
            offenders.append(f"{_relative(path)}: {code!r}")

    assert not offenders, "refusal codes in no admitted convention:\n" + "\n".join(offenders)


def test_the_legacy_pascal_code_set_is_still_accurate() -> None:
    """A stale ratchet hides regressions, so it must shrink honestly."""
    import re

    present = set()
    for path in _contracts():
        for code in _refusals(path):
            if code in GOVERNED_CLASSES or code in ROUTING_TERMINALS:
                continue
            if not re.fullmatch(r"[A-Z][A-Z0-9_]*", code):
                present.add(code)

    retired = KNOWN_PASCAL_REFUSAL_CODES - present
    assert not retired, (
        f"these codes are gone; tighten the ratchet by removing them: {sorted(retired)}"
    )


def test_routing_terminals_are_not_recorded_as_refusals_beyond_the_known_set() -> None:
    """The ratchet on axis collapse.

    Rubric section 4 forbids collapsing the Routing and Diagnostic axes. Three
    contracts already do it; this fails if a fourth appears.
    """
    collapsing = set()
    for path in _contracts():
        if any(code in ROUTING_TERMINALS for code in _refusals(path)):
            collapsing.add(_relative(path))

    new = collapsing - KNOWN_AXIS_COLLAPSE
    assert not new, (
        "new contracts record Routing Axis terminals under refusals.may_emit, "
        f"collapsing two axes: {sorted(new)}"
    )


def test_the_known_axis_collapse_set_is_still_accurate() -> None:
    """A stale ratchet is worse than none: it would hide a regression.

    If an entry is repaired, remove it from KNOWN_AXIS_COLLAPSE so the ratchet
    tightens rather than silently permitting a relapse.
    """
    collapsing = set()
    for path in _contracts():
        if any(code in ROUTING_TERMINALS for code in _refusals(path)):
            collapsing.add(_relative(path))

    repaired = KNOWN_AXIS_COLLAPSE - collapsing
    assert not repaired, (
        f"these no longer collapse axes; tighten the ratchet by removing them: {sorted(repaired)}"
    )


def test_every_governed_class_declared_anywhere_exists_in_rust() -> None:
    declared = set()
    for path in _contracts():
        declared.update(code for code in _refusals(path) if code.startswith("REFUSAL_"))
    missing = declared - _rust_refusal_codes()
    assert not missing, f"contracts declare refusal classes Rust cannot emit: {sorted(missing)}"


# --------------------------------------------------------------------------
# the bug this work started from
# --------------------------------------------------------------------------


def test_promotion_classifies_both_spellings_of_none_identically() -> None:
    """The live misclassification: 99 contracts spell it "None"."""
    from omega_engine_governance.contracts.certificate_promotion import (
        PromotionVerdict,
        evaluate_certificate_promotion,
    )

    for spelling in ("none", "None", None):
        decision = evaluate_certificate_promotion(spelling)
        assert decision.verdict is PromotionVerdict.EVIDENCE_ONLY, spelling
        assert decision.authority_granted is False


def test_promotion_never_grants_authority_whatever_is_declared() -> None:
    """The firewall itself, independent of spelling."""
    from omega_engine_governance.contracts.certificate_promotion import (
        evaluate_certificate_promotion,
    )

    for spelling in ("none", "None", "evidence_only", "fact_only", "StateTransition"):
        assert evaluate_certificate_promotion(spelling).authority_granted is False


def test_promotion_refuses_an_unrecognised_effect() -> None:
    from omega_engine_governance.contracts.certificate_promotion import (
        evaluate_certificate_promotion,
    )

    with pytest.raises(UnknownAuthorityEffect):
        evaluate_certificate_promotion("authorized")
