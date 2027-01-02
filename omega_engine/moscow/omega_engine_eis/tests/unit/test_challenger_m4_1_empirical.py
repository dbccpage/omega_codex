"""Empirical Challenger 1 Stress Harness: Features 15 & 16.

Adversarial stress-testing of:
1. Syntax Autoimmunity & NormalizedMatcher Central Tolerance
2. ReDoS & Safe Regex Subset Fuzzing
3. Two-Signal Collapse Attack Scenarios & Observer Casing Vulnerability
4. Monotone Host Refusal & Independence Fences
"""

from __future__ import annotations

from fractions import Fraction
import time

import pytest

from omega_engine_epistemic_immune_system.domain.danger_gate import (
    DangerDecision,
    DangerSeverity,
    Signal1Match,
    Signal2Danger,
    TwoSignalRegulatorV1,
)
from omega_engine_epistemic_immune_system.domain.danger_signals import (
    SignalIndependenceRefusal,
    signal1_digest,
)
from omega_engine_epistemic_immune_system.domain.normalize import (
    NORMALIZER_VERSION_HASH,
    normalize_python,
)
from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import (
    NormalizedMatcher,
    ThymusGate,
)
from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule

# ==============================================================================
# SECTION 1: Syntax Autoimmunity Stress Tests
# ==============================================================================

def test_syntax_autoimmunity_clean_fixtures_with_surface_quirks() -> None:
    """Ensure clean self fixtures with surface quirks are NOT falsely rejected (zero false positive apoptosis)."""
    quirky_clean_fixtures = [
        "\ufeffdef math_operation():\r\n    x = -4/1\r\n    return x\r\n",
        "```python\ndef compute_ratio():\n    val = 8/2\n    return val\n```",
        "```\ndef calculate_metric():\r\n    ratio = 10/5\r\n    return ratio\r\n```",
        "def clean_helper():    \n    res = -12/3    \n    return res    \n",
        "\ufeff```python\r\ndef standalone_check():\r\n    return True\r\n```\r\n",
    ]

    gate = ThymusGate(self_panel=quirky_clean_fixtures)
    matcher = NormalizedMatcher(matcher_id="normalized_py")

    # A legitimate detector rule targeting an evil pattern (e.g. backdoor eval)
    legit_rule = DetectorRule(
        rule_id="RULE-MALICIOUS-EXEC",
        target_epitope="HAL-BACKDOOR",
        match_pattern=r"os\.system\([a-z_]{1,10}\)",
        matcher_id="normalized_py",
    )

    res = gate.evaluate_rule(legit_rule, matcher=matcher)
    assert res.is_admitted is True, f"Legitimate rule was falsely rejected: {res.rationale}"
    assert res.autoimmune_violations == 0
    assert res.self_fixtures_tested == len(quirky_clean_fixtures)
    assert res.matcher_id == "normalized_py"
    assert res.normalizer_version_hash == NORMALIZER_VERSION_HASH


def test_syntax_autoimmunity_prevents_false_negatives_on_autoreactive_rules() -> None:
    """Without normalization, a rule targeting `^def target_func` misses fenced fixtures (false negative).

    With NormalizedMatcher, it uncurls the fence and catches the self-reactivity (true positive apoptosis).
    """
    fenced_fixture = "```python\ndef target_func():\n    return 42\n```"
    gate = ThymusGate(self_panel=[fenced_fixture])

    # Rule targeting target_func
    rule = DetectorRule(
        rule_id="RULE-AUTOREACTIVE",
        target_epitope="HAL-TARGET",
        match_pattern=r"def target_func\(\):",
        matcher_id="normalized_py",
    )

    matcher = NormalizedMatcher(matcher_id="normalized_py")
    res = gate.evaluate_rule(rule, matcher=matcher)

    assert res.is_admitted is False, "Auto-reactive rule was erroneously admitted!"
    assert res.autoimmune_violations == 1
    assert "Autoimmune apoptosis" in res.rationale


def test_normalizer_value_preservation_refuses_destructive_transforms() -> None:
    """Trailing whitespace inside triple-quoted strings must NOT be stripped (would alter AST/semantics)."""
    code_with_docstring_spaces = 'def doc_func():\n    """Multiline\n    literal with trailing spaces    \n    """\n    return 1\n'
    norm = normalize_python(code_with_docstring_spaces)
    # The normalization must refuse strip_trailing_whitespace to protect value preservation
    assert any("strip_trailing_whitespace" in r for r in norm.refused)
    assert norm.text == code_with_docstring_spaces


# ==============================================================================
# SECTION 2: ReDoS & Safe Regex Subset Fuzzing
# ==============================================================================

@pytest.mark.parametrize(
    "pattern,expected_code",
    [
        # Nested quantifiers
        (r"(a+)+", "PATTERN_NESTED_QUANTIFIER"),
        (r"(a*)*", "PATTERN_NESTED_QUANTIFIER"),
        (r"(a{1,5}){1,5}", "PATTERN_NESTED_QUANTIFIER"),
        (r"((a{1,2}){1,2}){1,2}", "PATTERN_NESTED_QUANTIFIER"),
        (r"(a|b+)+", "PATTERN_QUANTIFIED_ALTERNATION"),
        (r"(foo{1,3}){1,3}", "PATTERN_NESTED_QUANTIFIER"),
        # Unbounded repeats
        (r"a*", "PATTERN_UNBOUNDED_REPEAT"),
        (r"a+", "PATTERN_UNBOUNDED_REPEAT"),
        (r"a*b*c*", "PATTERN_UNBOUNDED_REPEAT"),
        (r".*", "PATTERN_UNBOUNDED_REPEAT"),
        (r".+", "PATTERN_UNBOUNDED_REPEAT"),
        (r"\w+!", "PATTERN_UNBOUNDED_REPEAT"),
        (r"a{1,}", "PATTERN_UNBOUNDED_REPEAT"),
        (r"a{0,}", "PATTERN_UNBOUNDED_REPEAT"),
        (r"(a|b)+", "PATTERN_UNBOUNDED_REPEAT"),
        # Quantified alternations
        (r"(foo|bar){1,5}", "PATTERN_QUANTIFIED_ALTERNATION"),
        (r"(first|second)*", "PATTERN_QUANTIFIED_ALTERNATION"),
        # Backreferences
        (r"(a)\1", "PATTERN_BACKREFERENCE"),
        (r"(?P<word>abc)(?P=word)", "PATTERN_BACKREFERENCE"),
        # Zero-width matches
        (r"a{0,5}", "PATTERN_ZERO_WIDTH"),
        (r"", "PATTERN_EMPTY"),
        (r"   ", "PATTERN_EMPTY"),
        # Pattern length > 256
        ("a" * 257, "PATTERN_TOO_LONG"),
        # Repeat bound > 64
        (r"a{1,65}", "PATTERN_REPEAT_BOUND"),
    ],
)
def test_safe_pattern_rejects_unsafe_constructs(pattern: str, expected_code: str) -> None:
    """Assert that compile_safe_pattern rejects unsafe ReDoS and unbounded regexes."""
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(pattern)
    assert exc.value.code == expected_code, f"Expected code {expected_code}, got {exc.value.code}"


def test_safe_pattern_choice_product_limit() -> None:
    """Assert that choice product > 256 is strictly refused."""
    # Each (a_i|b_i) is branch factor 2. 9 branches = 2^9 = 512 > 256
    branches_9 = "".join(f"(a{i}|b{i})" for i in range(9))
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(branches_9)
    assert exc.value.code == "PATTERN_CHOICE_PRODUCT"

    # Repeat bound choice product: prefix + {0, 16} + {0, 16} -> count 17 * 17 = 289 > 256
    repeat_product_prefixed = r"x a{0,16} b{0,16}"
    with pytest.raises(UnsafePatternRefusal) as exc:
        compile_safe_pattern(repeat_product_prefixed)
    assert exc.value.code == "PATTERN_CHOICE_PRODUCT"


def test_safe_pattern_linear_matching_benchmark() -> None:
    """Admitted patterns must execute in strictly linear time without exponential backtracking."""
    admitted = compile_safe_pattern(r"find_[a-z]{1,10}_call")

    # Pathological non-matching subject (50,000 characters)
    subject = "find_abc_cal" * 4000 + "find_xyz_cal!"

    t0 = time.perf_counter()
    m = admitted.search(subject)
    duration = time.perf_counter() - t0

    assert m is None
    # Must complete well under 0.2s on 50,000 chars (linear time)
    assert duration < 0.2, f"Matching took too long: {duration:.4f}s (possible backtracking)"


# ==============================================================================
# SECTION 3: Two-Signal Collapse Attack Tests & Flaw Witness
# ==============================================================================

@pytest.mark.parametrize(
    "observer_id",
    [
        "MODEL",
        "LLM",
        "AGENT",
        "DETECTOR",
        "MATCHER",
        "model",
        "llm",
        "Agent",
        "Detector",
        "Matcher",
        "derived_from_signal1",
    ],
)
def test_two_signal_collapse_forbidden_observers_rejected(observer_id: str) -> None:
    """Adversarial Signal 2 observers attempting to simulate host danger must raise TWO_SIGNAL_COLLAPSE."""
    regulator = TwoSignalRegulatorV1()
    content = "def sensitive(): pass"
    match = Signal1Match(epitope_name="token", pattern_matched="sensitive", confidence=Fraction(1))
    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id=observer_id,
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "0" * 64,
        defect_count=1,
    )

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_collapse_casing_vulnerability_witness() -> None:
    """EMPIRICAL CHALLENGER VULNERABILITY WITNESS:

    When observer_id is 'DERIVED_FROM_SIGNAL1' (uppercase or mixed-case like 'Derived_From_Signal1'):
    In danger_gate.py:
        FORBIDDEN_DANGER_OBSERVERS = {"MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER", "derived_from_signal1"}
        danger.observer_id in FORBIDDEN_DANGER_OBSERVERS is False because 'DERIVED_FROM_SIGNAL1' is uppercase!
    In danger_signals.py:
        FORBIDDEN_DANGER_OBSERVERS = ("MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER")
        assert_signals_independent does NOT include 'derived_from_signal1' in its forbidden observers!
    RESULT:
        'DERIVED_FROM_SIGNAL1' completely bypasses TWO_SIGNAL_COLLAPSE and triggers DangerDecision.QUARANTINED!
    """
    regulator = TwoSignalRegulatorV1()
    content = "def sensitive(): pass"
    match = Signal1Match(epitope_name="token", pattern_matched="sensitive", confidence=Fraction(1))
    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="DERIVED_FROM_SIGNAL1",  # Uppercase bypass!
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "0" * 64,
        defect_count=1,
    )

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_collapse_detector_self_observation() -> None:
    """Signal 2 reported by the same matcher that produced Signal 1 must raise TWO_SIGNAL_COLLAPSE."""
    regulator = TwoSignalRegulatorV1()
    content = "def test(): pass"
    match = Signal1Match(epitope_name="token", pattern_matched="test", confidence=Fraction(1))
    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="my_custom_detector",
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "0" * 64,
        defect_count=1,
    )

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="my_custom_detector")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_collapse_evidence_digest_reuse() -> None:
    """Reusing Signal 1 match digest as Signal 2 evidence digest is caught as TWO_SIGNAL_COLLAPSE."""
    regulator = TwoSignalRegulatorV1()
    content = "def test(): pass"
    match = Signal1Match(epitope_name="token", pattern_matched="test", confidence=Fraction(1), offset=4)
    s1_digest = signal1_digest([match])

    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="host.audit_runner",
        severity=DangerSeverity.HIGH,
        evidence_digest=s1_digest,  # Spoofed: identical to Signal 1 digest
        defect_count=1,
    )

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_collapse_overlapping_spans() -> None:
    """Signal 1 match span overlapping Signal 2 evidence span is caught as TWO_SIGNAL_COLLAPSE."""
    regulator = TwoSignalRegulatorV1()
    content = "def test_function(): pass"
    match = Signal1Match(
        epitope_name="token",
        pattern_matched="test_function",
        confidence=Fraction(1),
        offset=4,  # span: [4, 17)
    )

    danger = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="host.audit_runner",
        severity=DangerSeverity.HIGH,
        evidence_digest="sha256:" + "1" * 64,
        evidence_spans=((0, 10),),  # overlaps [4, 17)
        defect_count=1,
    )

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger, detector_id="det_1", offsets_are_content=True)
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_collapse_derived_flags() -> None:
    """Explicitly marked derived flags on Signal2Danger must be refused immediately."""
    regulator = TwoSignalRegulatorV1()
    content = "code"
    match = Signal1Match(epitope_name="token", pattern_matched="code", confidence=Fraction(1))

    danger_derived = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="host.runner",
        severity=DangerSeverity.HIGH,
        is_derived=True,
    )
    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger_derived, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"

    danger_derived_from = Signal2Danger(
        danger_type="REPLAY_FAILURE",
        observer_id="host.runner",
        severity=DangerSeverity.HIGH,
        derived_from="signal1",
    )
    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, (match,), danger_derived_from, detector_id="det_1")
    assert exc.value.code == "TWO_SIGNAL_COLLAPSE"


# ==============================================================================
# SECTION 4: Monotone Host Refusal Tests
# ==============================================================================

@pytest.mark.parametrize(
    "danger_type",
    [
        "REPLAY_FAILURE",
        "MALFORMED_PAYLOAD",
        "MANIFEST_CONTAMINATION",
        "PROTECTED_FIELD_VIOLATION",
    ],
)
def test_monotone_host_refusal_without_signal1_holds_unconditionally(danger_type: str) -> None:
    """Host danger alone without any Signal 1 match is DIAGNOSTIC_ONLY; the host keeps HOLD_OR_REPAIR."""
    regulator = TwoSignalRegulatorV1()
    content = "clean harmless code that triggered host check"
    danger = Signal2Danger(
        danger_type=danger_type,
        observer_id="host.ast_parse",
        severity=DangerSeverity.LOW,
        evidence_digest="sha256:" + "f" * 64,
        defect_count=1,
    )

    outcome = regulator.evaluate(content, matches=(), danger=danger, detector_id="det_1")
    assert outcome.decision == DangerDecision.DIAGNOSTIC_ONLY
    assert outcome.action == "HOLD_OR_REPAIR"
    assert outcome.signal1_matches == ()
    assert outcome.signal2_danger is not None
    assert outcome.normalized_content is None  # Lockdown halts normalization/release


def test_monotone_host_refusal_unregistered_danger_kind_refused() -> None:
    """If Signal 2 uses an unregistered danger kind (including default 'danger'), it is refused."""
    regulator = TwoSignalRegulatorV1()
    content = "clean code"
    # Default danger_type in Signal2Danger is "danger", which is not in HOST_DANGER_SIGNAL_KINDS
    danger = Signal2Danger(observer_id="host.ast_parse")

    with pytest.raises(SignalIndependenceRefusal) as exc:
        regulator.evaluate(content, matches=(), danger=danger, detector_id="det_1")
    assert exc.value.code == "UNREGISTERED_DANGER_KIND"
