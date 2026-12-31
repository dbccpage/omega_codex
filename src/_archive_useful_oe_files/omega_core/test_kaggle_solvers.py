#!/usr/bin/env python3
"""Tests for kaggle_solvers.py -- deterministic solvers and prompt templates.

Covers:
  - CIPHER_VOCABULARY: 77 words, length distribution, uniqueness
  - solve_cipher(): character mapping, vocabulary inference, full solve
  - solve_numeral(): Arabic-to-Roman including subtractive forms
  - solve_unit(): interval intersection, rounding, fallback
  - solve_gravity(): g computation, trailing-zero strip, format flexibility
  - PROMPT_TEMPLATES: all 7 exist, size limits, no forbidden jargon
"""

import os
import sys

sys.path.insert(0, os.path.dirname(__file__))

from kaggle_solvers import (
    CIPHER_VOCABULARY,
    PROMPT_TEMPLATES,
    solve_cipher,
    solve_gravity,
    solve_numeral,
    solve_unit,
)


# ═══════════════════════════════════════════════════════════════════════════════
# CIPHER_VOCABULARY
# ═══════════════════════════════════════════════════════════════════════════════


def test_cipher_vocabulary_count():
    """Vocabulary contains exactly 77 words."""
    assert len(CIPHER_VOCABULARY) == 77, f"Expected 77, got {len(CIPHER_VOCABULARY)}"


def test_cipher_vocabulary_sorted():
    """Vocabulary is sorted alphabetically."""
    assert CIPHER_VOCABULARY == sorted(CIPHER_VOCABULARY)


def test_cipher_vocabulary_unique():
    """No duplicate words in vocabulary."""
    assert len(set(CIPHER_VOCABULARY)) == len(CIPHER_VOCABULARY)


def test_cipher_vocabulary_all_lowercase():
    """All words are lowercase."""
    for w in CIPHER_VOCABULARY:
        assert w == w.lower(), f"'{w}' is not lowercase"


def test_cipher_vocabulary_known_words():
    """Spot-check known vocabulary words."""
    for word in ["alice", "dragon", "wizard", "the", "in", "wonderland"]:
        assert word in CIPHER_VOCABULARY, f"'{word}' missing from vocabulary"


def test_cipher_vocabulary_unique_length_words():
    """Words with unique lengths exist (important for cipher inference)."""
    by_len = {}
    for w in CIPHER_VOCABULARY:
        by_len.setdefault(len(w), []).append(w)
    # "in" is length 2, should be unique at that length
    assert len(by_len.get(2, [])) == 1, "Expected exactly 1 word of length 2"
    assert by_len[2][0] == "in"
    # "discovers" is length 9, should be unique
    assert len(by_len.get(9, [])) == 1, "Expected exactly 1 word of length 9"
    assert by_len[9][0] == "discovers"


# ═══════════════════════════════════════════════════════════════════════════════
# solve_numeral
# ═══════════════════════════════════════════════════════════════════════════════


def test_solve_numeral_basic():
    """Basic Roman numeral conversions."""
    prompt = "In the Wonderland numeral system:\n1 -> I\n5 -> V\n10 -> X\nNow, write the number 7 in the Wonderland numeral system."
    assert solve_numeral(prompt) == "VII"


def test_solve_numeral_subtractive_iv():
    """Subtractive form IV = 4."""
    prompt = "numeral system\nNow, write the number 4"
    assert solve_numeral(prompt) == "IV"


def test_solve_numeral_subtractive_ix():
    """Subtractive form IX = 9."""
    prompt = "numeral system\nNow, write the number 9"
    assert solve_numeral(prompt) == "IX"


def test_solve_numeral_subtractive_xl():
    """Subtractive form XL = 40."""
    prompt = "numeral system\nNow, write the number 40"
    assert solve_numeral(prompt) == "XL"


def test_solve_numeral_subtractive_xc():
    """Subtractive form XC = 90."""
    prompt = "numeral system\nNow, write the number 90"
    assert solve_numeral(prompt) == "XC"


def test_solve_numeral_subtractive_cd():
    """Subtractive form CD = 400."""
    prompt = "numeral system\nNow, write the number 400"
    assert solve_numeral(prompt) == "CD"


def test_solve_numeral_subtractive_cm():
    """Subtractive form CM = 900."""
    prompt = "numeral system\nNow, write the number 900"
    assert solve_numeral(prompt) == "CM"


def test_solve_numeral_complex():
    """Complex number with multiple subtractive forms."""
    prompt = "numeral system\nNow, write the number 1994"
    assert solve_numeral(prompt) == "MCMXCIV"


def test_solve_numeral_large():
    """Large number: 3888 = MMMDCCCLXXXVIII."""
    prompt = "numeral system\nNow, write the number 3888"
    assert solve_numeral(prompt) == "MMMDCCCLXXXVIII"


def test_solve_numeral_one():
    """Smallest: 1 = I."""
    prompt = "numeral system\nNow, write the number 1"
    assert solve_numeral(prompt) == "I"


def test_solve_numeral_none_on_bad_prompt():
    """Returns None for unparseable prompt."""
    assert solve_numeral("no number here") is None


# ═══════════════════════════════════════════════════════════════════════════════
# solve_cipher
# ═══════════════════════════════════════════════════════════════════════════════


def test_solve_cipher_simple():
    """Simple cipher with all mappings available from examples."""
    prompt = (
        "Here are the encryption rules:\n"
        "ypq -> the\n"
        "nby -> cat\n"
        "Now decrypt: ypq nby"
    )
    result = solve_cipher(prompt)
    assert result == "the cat"


def test_solve_cipher_vocabulary_inference():
    """Cipher that requires vocabulary inference for unmapped characters."""
    # "xz" maps to "in" (unique length-2 word)
    prompt = (
        "Here are the encryption rules:\n"
        "abc -> the\n"
        "Now decrypt: xz"
    )
    result = solve_cipher(prompt)
    # "xz" has length 2 -> only "in" fits
    assert result == "in"


def test_solve_cipher_returns_none_no_examples():
    """Returns None if no example pairs found."""
    result = solve_cipher("Just some text without pairs")
    assert result is None


def test_solve_cipher_returns_none_no_test():
    """Returns None if no test line found."""
    result = solve_cipher("abc -> the\nNo decrypt instruction here")
    assert result is None


# ═══════════════════════════════════════════════════════════════════════════════
# solve_unit
# ═══════════════════════════════════════════════════════════════════════════════


def test_solve_unit_basic():
    """Basic unit conversion with consistent factor."""
    prompt = (
        "In this unit conversion:\n"
        "1.00 units becomes 2.50\n"
        "2.00 units becomes 5.00\n"
        "4.00 units becomes 10.00\n"
        "Now convert: 3.00"
    )
    result = solve_unit(prompt)
    assert result == "7.50"


def test_solve_unit_rounding():
    """Unit conversion where rounding matters."""
    prompt = (
        "In this unit conversion:\n"
        "1.00 units becomes 3.33\n"
        "2.00 units becomes 6.67\n"
        "3.00 units becomes 10.00\n"
        "Now convert: 1.50"
    )
    result = solve_unit(prompt)
    assert result is not None
    # Factor ~3.333, 1.50 * 3.333 ≈ 5.00
    assert "." in result  # should have decimal places


def test_solve_unit_returns_none_no_examples():
    """Returns None with no examples."""
    result = solve_unit("Some random text")
    assert result is None


def test_solve_unit_returns_none_no_test():
    """Returns None with examples but no test value."""
    prompt = "1.00 units becomes 2.50\n2.00 units becomes 5.00"
    result = solve_unit(prompt)
    assert result is None


def test_solve_unit_single_example():
    """Unit conversion with just one example."""
    prompt = (
        "In this unit conversion:\n"
        "5.00 units becomes 12.50\n"
        "Now convert: 8.00"
    )
    result = solve_unit(prompt)
    # Factor = 2.5, 8.0 * 2.5 = 20.0
    assert result == "20.00"


# ═══════════════════════════════════════════════════════════════════════════════
# solve_gravity
# ═══════════════════════════════════════════════════════════════════════════════


def test_solve_gravity_basic():
    """Basic gravity computation with known g."""
    # g=10: d = 0.5 * 10 * t^2
    # t=1: d=5.0, t=2: d=20.0
    prompt = (
        "In this gravitational environment:\n"
        "t = 1.00 s, distance = 5.00\n"
        "t = 2.00 s, distance = 20.00\n"
        "Determine the distance at t = 3.00"
    )
    result = solve_gravity(prompt)
    # g=10, d = 0.5*10*9 = 45.0
    assert result is not None
    assert float(result) == 45.0


def test_solve_gravity_non_integer_g():
    """Gravity with non-integer g."""
    # g=9.8: t=1: d=4.90, t=2: d=19.60
    prompt = (
        "In this gravitational environment:\n"
        "t = 1.00 s, distance = 4.90\n"
        "t = 2.00 s, distance = 19.60\n"
        "Calculate the distance at t = 3.00"
    )
    result = solve_gravity(prompt)
    assert result is not None
    # g=9.8, d = 0.5*9.8*9 = 44.1
    assert float(result) == 44.1


def test_solve_gravity_trailing_zero_strip():
    """Gravity output strips trailing zeros (competition format)."""
    # g=10: t=1: d=5.00, t=2: d=20.00
    prompt = (
        "In this gravitational environment:\n"
        "t = 1.00 s, distance = 5.00\n"
        "t = 2.00 s, distance = 20.00\n"
        "Find the distance at t = 4.00"
    )
    result = solve_gravity(prompt)
    # g=10, d = 0.5*10*16 = 80.0
    assert result is not None
    assert result == "80.0"  # trailing zero stripped: 80.00 -> 80.0


def test_solve_gravity_returns_none_no_examples():
    """Returns None with no examples."""
    result = solve_gravity("Some random text")
    assert result is None


def test_solve_gravity_returns_none_no_test():
    """Returns None with examples but no test time."""
    prompt = "t = 1.00 s, distance = 5.00\nt = 2.00 s, distance = 20.00"
    result = solve_gravity(prompt)
    assert result is None


# ═══════════════════════════════════════════════════════════════════════════════
# PROMPT_TEMPLATES
# ═══════════════════════════════════════════════════════════════════════════════

_EXPECTED_CATEGORIES = ["numeral", "cipher", "unit", "gravity", "bit", "numeric_equation", "symbol_equation"]
_FORBIDDEN_JARGON = ["omega", "sheaf", "coboundary", "morphism", "topos", "functor"]


def test_prompt_templates_all_categories_exist():
    """All 7 categories have a prompt template."""
    for cat in _EXPECTED_CATEGORIES:
        assert cat in PROMPT_TEMPLATES, f"Missing template for '{cat}'"


def test_prompt_templates_count():
    """Exactly 7 templates."""
    assert len(PROMPT_TEMPLATES) == 7


def test_prompt_templates_non_empty():
    """All templates are non-empty strings."""
    for cat, template in PROMPT_TEMPLATES.items():
        assert isinstance(template, str), f"Template for '{cat}' is not a string"
        assert len(template.strip()) > 0, f"Template for '{cat}' is empty"


def test_prompt_templates_size_limit():
    """Each template is under 2000 characters."""
    for cat, template in PROMPT_TEMPLATES.items():
        assert len(template) < 2000, f"Template '{cat}' is {len(template)} chars (limit 2000)"


def test_prompt_templates_contain_boxed():
    r"""Each template contains \boxed instruction."""
    for cat, template in PROMPT_TEMPLATES.items():
        assert "\\boxed" in template, f"Template '{cat}' missing \\boxed instruction"


def test_prompt_templates_no_forbidden_jargon():
    """No template contains forbidden domain jargon."""
    for cat, template in PROMPT_TEMPLATES.items():
        for forbidden in _FORBIDDEN_JARGON:
            assert forbidden not in template.lower(), (
                f"Template '{cat}' contains forbidden term '{forbidden}'"
            )


def test_prompt_templates_cipher_has_vocabulary():
    """Cipher template includes vocabulary reference."""
    cipher_template = PROMPT_TEMPLATES["cipher"]
    # Should contain either "vocabulary" or actual word list entries
    assert "vocabulary" in cipher_template.lower() or "alice" in cipher_template.lower(), (
        "Cipher template missing vocabulary reference"
    )


# ═══════════════════════════════════════════════════════════════════════════════
# Runner
# ═══════════════════════════════════════════════════════════════════════════════


def _run_all_tests():
    """Discover and run all test_ functions in this module."""
    import inspect

    module = sys.modules[__name__]
    tests = [
        (name, obj)
        for name, obj in inspect.getmembers(module, inspect.isfunction)
        if name.startswith("test_")
    ]

    passed = 0
    failed = 0
    errors = []

    for name, fn in sorted(tests):
        try:
            fn()
            passed += 1
            print(f"  PASS: {name}")
        except Exception as e:
            failed += 1
            errors.append((name, e))
            print(f"  FAIL: {name}: {e}")

    print(f"\n{'=' * 60}")
    print(f"  Results: {passed} passed, {failed} failed, {passed + failed} total")
    print(f"{'=' * 60}")

    if errors:
        print("\nFailed tests:")
        for name, e in errors:
            print(f"  {name}: {e}")
        sys.exit(1)
    else:
        print("\nPASS: All tests passed.")


if __name__ == "__main__":
    _run_all_tests()
