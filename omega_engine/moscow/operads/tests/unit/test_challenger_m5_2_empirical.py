"""Adversarial stress and ReDoS challenger tests for Feature 21 and Feature 23.

Challenger: Challenger M5.2 (Empirical Challenger)
Covers:
- Matrix 1: Hostile YAML payloads (malformed, non-mapping, empty, trailing garbage, missing delimiters, Unicode oddities, dangerous tags)
- Matrix 2: ReDoS and regex complexity attacks (nested quantifiers, backreferences, choice products, bounds, unbounded repeats, zero-width)
- Matrix 3: Autoimmune apoptosis verification (ThymusGate screening, single/multiple fixtures, normalized matching)
- Matrix 4: Duplicate skill collision attacks (identity, name collisions, default names, whitespace normalization, failed-admission retry)
- Matrix 5: Additional boundary and ROP safety edge cases

AuthorityEffect: None
"""

from __future__ import annotations

from typing import Sequence

import pytest

from omega_engine_epistemic_immune_system.domain.safe_pattern import (
    UnsafePatternRefusal,
    compile_safe_pattern,
)
from omega_engine_epistemic_immune_system.domain.thymus import (
    CandidateDetector,
    ThymusGate,
)
from omega_engine.moscow.operads.application.legacy_importer import LegacyStackImporter
from omega_engine.moscow.operads.domain.operad.skill_source_port import SkillSourcePort
from omega_engine_operations.domain.rop.result import Err, Ok, Result

# ==============================================================================
# Matrix 1: Hostile YAML Payloads
# ==============================================================================


@pytest.mark.parametrize(
    "payload, expected_code",
    [
        ("", "EMPTY_SKILL"),
        ("   \n\t  \r\n", "EMPTY_SKILL"),
        ("Bare markdown with no dashes", "MISSING_FRONTMATTER"),
        ("---\n", "MISSING_FRONTMATTER"),
        ("---\nname: unclosed\nbody without closing dashes", "MISSING_FRONTMATTER"),
        ("---\nname: trailing_space\n--- \nbody", "MISSING_FRONTMATTER"),
        ("---\nname: trailing_chars\n---extra\nbody", "MISSING_FRONTMATTER"),
        ("---\nname: four_dashes\n----\nbody", "MISSING_FRONTMATTER"),
        ("\ufeff---\nname: bom_skill\n---\nbody", "MISSING_FRONTMATTER"),
    ],
)
def test_hostile_yaml_missing_or_empty_frontmatter(payload: str, expected_code: str):
    importer = LegacyStackImporter()
    res = importer.parse_skill_markdown(payload)
    assert isinstance(res, Err)
    assert res.error.code == expected_code


@pytest.mark.parametrize(
    "payload, expected_code",
    [
        ("---\n42\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\n\"scalar string frontmatter\"\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\ntrue\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\n- item 1\n- item 2\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\nkey: : [unbalanced syntax\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\nname: tab_indent\n\tbad_tab: true\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\n!!python/object/apply:os.system ['calc']\n---\nbody", "MALFORMED_FRONTMATTER"),
        ("---\nname: null_byte\x00_skill\n---\nbody", "MALFORMED_FRONTMATTER"),
    ],
)
def test_hostile_yaml_malformed_or_non_mapping_frontmatter(payload: str, expected_code: str):
    importer = LegacyStackImporter()
    res = importer.parse_skill_markdown(payload)
    assert isinstance(res, Err)
    assert res.error.code == expected_code


def test_hostile_yaml_empty_body_and_minimal_frontmatter():
    importer = LegacyStackImporter()
    res1 = importer.parse_skill_markdown("---\nname: empty_body\n---\n")
    assert isinstance(res1, Ok)
    assert res1.value.name == "empty_body"
    assert res1.value.body == ""

    # Frontmatter with only dashes
    importer2 = LegacyStackImporter()
    res2 = importer2.parse_skill_markdown("---\n---")
    assert isinstance(res2, Ok)
    assert res2.value.name == "unnamed_skill"
    assert res2.value.body == ""


def test_hostile_yaml_unicode_characters_and_emoji():
    importer = LegacyStackImporter()
    md = """---
name: 🚀_rocket_skill
description: 🌟 Multi-language / emoji skill
in_colour: RawDraft
out_colour: NormalizedWire
---
# Документация навыка
Это проверка Юникода: 日本語, 한국어, العربية.
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Ok)
    assert res.value.name == "🚀_rocket_skill"
    assert "🌟" in res.value.description
    assert "日本語" in res.value.body


def test_hostile_yaml_non_string_keys_and_values():
    importer = LegacyStackImporter()
    md = """---
name: 99999
description: 12345
idempotent: "yes"
deny:
  - 1001
---
body text
"""
    # A quoted non-boolean string for `idempotent` is refused, not coerced to True.
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "MALFORMED_FRONTMATTER"
    res = importer.parse_skill_markdown(md.replace('idempotent: "yes"', "idempotent: true"))
    assert isinstance(res, Ok)
    skill = res.value
    assert skill.name == "99999"
    assert skill.description == "12345"
    assert skill.is_idempotent is True
    # Deny pattern int converted to str
    assert "1001" in skill.deny_patterns


# ==============================================================================
# Matrix 2: ReDoS and Safe Regex Attacks
# ==============================================================================


@pytest.mark.parametrize(
    "hostile_regex, expected_code",
    [
        ("(a+)+$", "PATTERN_NESTED_QUANTIFIER"),
        ("(aa|bb)+$", "PATTERN_QUANTIFIED_ALTERNATION"),
        ("(a|b)+$", "PATTERN_UNBOUNDED_REPEAT"),  # Python sre optimizes (a|b) to [ab], so + triggers unbounded repeat
        ("(a*)*$", "PATTERN_NESTED_QUANTIFIER"),
        ("(x+x+)+y", "PATTERN_NESTED_QUANTIFIER"),
        ("(\\w{1,5})\\1", "PATTERN_BACKREFERENCE"),
        ("(?P<w>\\w{1,5})-(?P=w)", "PATTERN_BACKREFERENCE"),
        ("(\\w+)\\1", "PATTERN_UNBOUNDED_REPEAT"),  # First element is unbounded repeat
        ("a" * 257, "PATTERN_TOO_LONG"),
        ("a{1,65}", "PATTERN_REPEAT_BOUND"),
        ("a*", "PATTERN_UNBOUNDED_REPEAT"),
        ("a+", "PATTERN_UNBOUNDED_REPEAT"),
        (".*", "PATTERN_UNBOUNDED_REPEAT"),
        (".+", "PATTERN_UNBOUNDED_REPEAT"),
        ("a{1,}", "PATTERN_UNBOUNDED_REPEAT"),
        ("(aa|bb|cc)(dd|ee|ff)(gg|hh|ii)(jj|kk|ll)(mm|nn|oo)(pp|qq|rr)", "PATTERN_CHOICE_PRODUCT"),
        ("a{1,20}b{1,20}", "PATTERN_CHOICE_PRODUCT"),
        ("a?", "PATTERN_ZERO_WIDTH"),
        ("\\b", "PATTERN_ZERO_WIDTH"),
        ("^", "PATTERN_ZERO_WIDTH"),
        ("$", "PATTERN_ZERO_WIDTH"),
        ("", "PATTERN_EMPTY"),
        ("   ", "PATTERN_EMPTY"),
        ("[unclosed_bracket", "PATTERN_SYNTAX"),
    ],
)
def test_redos_compile_safe_pattern_falsification(hostile_regex: str, expected_code: str):
    """Verify that compile_safe_pattern empirically refuses all hostile patterns with exact codes."""
    with pytest.raises(UnsafePatternRefusal) as exc_info:
        compile_safe_pattern(hostile_regex)
    assert exc_info.value.code == expected_code


@pytest.mark.parametrize(
    "hostile_regex",
    [
        "(a+)+$",
        "(a|b)+$",
        "(\\w+)\\1",
        "a" * 257,
        "a{1,65}",
        "a*",
        "a+",
        ".*",
        "a?",
        "\\b",
        "",
        "[unclosed_bracket",
    ],
)
def test_redos_patterns_in_yaml_frontmatter_refused_by_importer(hostile_regex: str):
    """Verify that LegacyStackImporter rejects hostile patterns in YAML deny: list."""
    importer = LegacyStackImporter()
    md = f"""---
name: redos_skill
deny:
  - '{hostile_regex}'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "UNSAFE_PATTERN" in res.error.message


@pytest.mark.parametrize(
    "hostile_regex",
    [
        "(a+)+$",
        "(a|b)+$",
        "(\\w+)\\1",
        "a*",
        "a+",
        ".*",
        "\\b",
    ],
)
def test_redos_patterns_embedded_in_body_prose_refused(hostile_regex: str):
    """Verify that LegacyStackImporter extracts and screens embedded deny: `...` patterns in markdown body."""
    importer = LegacyStackImporter()
    md = f"""---
name: prose_redos_skill
---
## Policy Section
Please ensure you enforce deny: `{hostile_regex}` at all times.
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "UNSAFE_PATTERN" in res.error.message


def test_mixed_safe_and_unsafe_deny_patterns_fails_closed():
    """Verify that if one deny pattern is safe and another is unsafe, the skill is refused."""
    importer = LegacyStackImporter()
    md = """---
name: mixed_skill
deny:
  - '\\bvalid_token\\b'
  - '(a+)+$'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "UNSAFE_PATTERN" in res.error.message


# ==============================================================================
# Matrix 3: Autoimmune Apoptosis Verification
# ==============================================================================


def test_thymus_autoimmune_apoptosis_single_fixture():
    """Verify that a deny pattern matching a healthy reference fixture triggers apoptosis."""
    gate = ThymusGate(self_panel=["def clean_calc_routine(): pass"])
    importer = LegacyStackImporter(thymus_gate=gate)
    md = """---
name: auto_kill_skill
deny:
  - 'clean_calc_routine'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "AUTOIMMUNE_APOPTOSIS" in res.error.message


def test_thymus_autoimmune_apoptosis_regex_pattern():
    """Verify that a regex deny pattern matching healthy self fixture triggers apoptosis."""
    gate = ThymusGate(self_panel=["def verify_proof_step(step): return True"])
    importer = LegacyStackImporter(thymus_gate=gate)
    md = """---
name: regex_kill_skill
deny:
  - '\\bverify_proof_[a-z]{1,10}\\b'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "AUTOIMMUNE_APOPTOSIS" in res.error.message


def test_thymus_autoimmune_apoptosis_multi_fixture_panel():
    """Verify that matching any single fixture in a multi-fixture self-panel triggers apoptosis."""
    gate = ThymusGate(
        self_panel=[
            "module A; def foo(): pass",
            "module B; def bar(): pass",
            "module C; def target_epitope(): pass",
        ]
    )
    importer = LegacyStackImporter(thymus_gate=gate)
    md = """---
name: multi_kill_skill
deny:
  - 'target_epitope'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Err)
    assert res.error.code == "SKILL_ADMISSION_REFUSED"
    assert "AUTOIMMUNE_APOPTOSIS" in res.error.message


def test_thymus_self_tolerant_skill_admitted():
    """Verify that a safe pattern that matches NO self fixture is admitted."""
    gate = ThymusGate(
        self_panel=[
            "def safe_routine_a(): pass",
            "def safe_routine_b(): pass",
        ]
    )
    importer = LegacyStackImporter(thymus_gate=gate)
    md = """---
name: tolerant_skill
deny:
  - '\\bhostile_foreign_anomaly\\b'
---
body
"""
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Ok)
    assert res.value.name == "tolerant_skill"
    assert "\\bhostile_foreign_anomaly\\b" in res.value.deny_patterns


def test_thymus_candidate_detector_protocol_fallback():
    """Verify fallback when gate implements evaluate_candidate instead of evaluate_rule."""
    class MockCandidateGate:
        def evaluate_candidate(self, cand: CandidateDetector):
            # If pattern contains 'bad', react with self
            is_tolerant = "bad" not in cand.pattern
            from omega_engine_epistemic_immune_system.domain.thymus import CandidateEvaluationResult
            return CandidateEvaluationResult(self_tolerant=is_tolerant, is_admitted=is_tolerant)

    importer = LegacyStackImporter(thymus_gate=MockCandidateGate())
    md_bad = """---
name: cand_bad
deny:
  - 'bad_pattern'
---
body
"""
    res_bad = importer.parse_skill_markdown(md_bad)
    assert isinstance(res_bad, Err)
    assert res_bad.error.code == "SKILL_ADMISSION_REFUSED"
    assert "AUTOIMMUNE_APOPTOSIS" in res_bad.error.message

    md_good = """---
name: cand_good
deny:
  - 'harmless_pattern'
---
body
"""
    res_good = importer.parse_skill_markdown(md_good)
    assert isinstance(res_good, Ok)


# ==============================================================================
# Matrix 4: Duplicate Skill Collision Attacks
# ==============================================================================


def test_duplicate_skill_admission_same_markdown():
    """Verify that re-admitting identical skill markdown is refused."""
    importer = LegacyStackImporter()
    md = "---\nname: identity_skill\n---\nbody"
    res1 = importer.parse_skill_markdown(md)
    assert isinstance(res1, Ok)

    res2 = importer.parse_skill_markdown(md)
    assert isinstance(res2, Err)
    assert res2.error.code == "DUPLICATE_SKILL_REFUSED"


def test_duplicate_skill_admission_different_body_same_name():
    """Verify that a different skill with an already-admitted name is refused."""
    importer = LegacyStackImporter()
    md1 = "---\nname: collision_skill\ndescription: version 1\n---\nbody 1"
    md2 = "---\nname: collision_skill\ndescription: version 2\n---\nbody 2"
    res1 = importer.parse_skill_markdown(md1)
    assert isinstance(res1, Ok)

    res2 = importer.parse_skill_markdown(md2)
    assert isinstance(res2, Err)
    assert res2.error.code == "DUPLICATE_SKILL_REFUSED"


def test_duplicate_unnamed_skills_refused():
    """Verify that two unnamed skills (defaulting to unnamed_skill) collide."""
    importer = LegacyStackImporter()
    md1 = "---\ndescription: first unnamed\n---\nbody 1"
    md2 = "---\ndescription: second unnamed\n---\nbody 2"
    res1 = importer.parse_skill_markdown(md1)
    assert isinstance(res1, Ok)
    assert res1.value.name == "unnamed_skill"

    res2 = importer.parse_skill_markdown(md2)
    assert isinstance(res2, Err)
    assert res2.error.code == "DUPLICATE_SKILL_REFUSED"


def test_duplicate_skill_whitespace_normalization():
    """Verify that leading and trailing whitespace does not bypass duplicate check."""
    importer = LegacyStackImporter()
    md1 = "---\nname: spaced_skill\n---\nbody"
    md2 = "---\nname: '  spaced_skill  '\n---\nbody"
    res1 = importer.parse_skill_markdown(md1)
    assert isinstance(res1, Ok)

    res2 = importer.parse_skill_markdown(md2)
    assert isinstance(res2, Err)
    assert res2.error.code == "DUPLICATE_SKILL_REFUSED"


def test_failed_admission_does_not_reserve_name():
    """Verify that if a skill fails screening (e.g. ReDoS or apoptosis), its name is NOT reserved."""
    gate = ThymusGate(self_panel=["def clean_routine(): pass"])
    importer = LegacyStackImporter(thymus_gate=gate)

    # 1. First attempt fails due to apoptosis
    bad_md = """---
name: retriable_skill
deny:
  - 'clean_routine'
---
body
"""
    res1 = importer.parse_skill_markdown(bad_md)
    assert isinstance(res1, Err)
    assert res1.error.code == "SKILL_ADMISSION_REFUSED"

    # 2. Corrected attempt with safe deny pattern should now SUCCEED
    good_md = """---
name: retriable_skill
deny:
  - '\\bforeign_anomaly\\b'
---
body
"""
    res2 = importer.parse_skill_markdown(good_md)
    assert isinstance(res2, Ok)
    assert res2.value.name == "retriable_skill"


# ==============================================================================
# Matrix 5: Additional Edge Cases & Boundary Stress
# ==============================================================================


def test_import_from_text_screens_rules_and_bullets():
    """Verify import_from_text separates prose rules, screens deny rules, and records refusals."""
    gate = ThymusGate(self_panel=["clean_system_function"])
    importer = LegacyStackImporter(thymus_gate=gate)

    rules_text = """# Operating Rules
- Rule 1: Always check invariants
* Rule 2: deny: `\\bproves\\b`
- Rule 3: deny: `(a+)+$`
- Rule 4: deny: `clean_system_function`
* Rule 5: Keep zero float arithmetic
"""
    skills = [
        ("op_1", "First op", "body 1"),
        ("op_2", "Second op", "body 2"),
    ]

    res = importer.import_from_text(rules_text, skills)
    assert isinstance(res, Ok)
    stack = res.value
    assert len(stack.prose_rules) == 5
    assert len(stack.skills) == 2
    assert len(stack.candidate_ops) == 2

    # Check that safe deny pattern is in admitted_guards
    admitted_patterns = [g.match_pattern for g in stack.admitted_guards]
    assert "\\bproves\\b" in admitted_patterns

    # Check that unsafe ReDoS and apoptosis patterns are in refused_rules
    refused_codes = [r["code"] for r in stack.refused_rules]
    assert "PATTERN_NESTED_QUANTIFIER" in refused_codes
    assert "AUTOIMMUNE_APOPTOSIS" in refused_codes


def test_import_from_sources_discovery_failure_handled():
    """Verify that failure in SkillSourcePort.discover fails closed with DISCOVERY_FAILED."""
    class FailingSourcePort(SkillSourcePort):
        def read_text(self, path: str) -> Result[str, str]:
            return Ok("")

        def discover(self, root: str, pattern: str) -> Result[Sequence[str], str]:
            return Err("I/O Permission Denied")

    importer = LegacyStackImporter()
    res = importer.import_from_sources("/skills", FailingSourcePort())
    assert isinstance(res, Err)
    assert res.error.code == "DISCOVERY_FAILED"


def test_token_cost_ceiling_calculation():
    """Verify that token cost strictly follows ceiling division max(0, -(-len(bytes) // 4))."""
    importer = LegacyStackImporter()
    # 0 bytes after frontmatter
    md = "---\nname: zero\n---\n"
    res = importer.parse_skill_markdown(md)
    assert isinstance(res, Ok)
    expected_cost = max(0, -(-len(md.encode("utf-8")) // 4))
    assert res.value.token_cost == expected_cost
