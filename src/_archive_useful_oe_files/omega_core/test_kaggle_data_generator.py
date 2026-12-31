#!/usr/bin/env python3
"""Tests for kaggle_data_generator.py expanded puzzle types."""

import os
import sys

sys.path.insert(0, os.path.dirname(__file__))

from kaggle_data_generator import (
    GeneratorConfig,
    _int_to_roman,
    _roman_to_int,
    _shift_word,
    generate_bit_puzzle,
    generate_algebra_puzzle,
    generate_dataset,
    generate_encryption_puzzle,
    generate_numeral_puzzle,
    generate_symbol_puzzle,
    generate_unit_puzzle,
    format_prompt,
    parse_domain_mix,
    verify_puzzle,
)
import random


# ---------------------------------------------------------------------------
# Encryption puzzle tests
# ---------------------------------------------------------------------------


def test_encryption_generation():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_encryption_puzzle("enc_001", rng, config)
    assert puzzle.domain == "encryption"
    assert len(puzzle.examples) >= 3
    assert verify_puzzle(puzzle), "Encryption puzzle failed verification"


def test_encryption_easy():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="easy")
    puzzle = generate_encryption_puzzle("enc_easy", rng, config)
    assert verify_puzzle(puzzle)


def test_encryption_hard():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="hard")
    puzzle = generate_encryption_puzzle("enc_hard", rng, config)
    assert verify_puzzle(puzzle)


def test_shift_word_correctness():
    assert _shift_word("abc", 1) == "bcd"
    assert _shift_word("xyz", 3) == "abc"
    assert _shift_word("ABC", 1) == "BCD"
    assert _shift_word("hello", 0) == "hello"


# ---------------------------------------------------------------------------
# Numeral system conversion tests
# ---------------------------------------------------------------------------


def test_numeral_generation():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_numeral_puzzle("num_001", rng, config)
    assert puzzle.domain == "numeral"
    assert len(puzzle.examples) >= 3
    assert verify_puzzle(puzzle), "Numeral puzzle failed verification"


def test_numeral_easy():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="easy")
    puzzle = generate_numeral_puzzle("num_easy", rng, config)
    assert verify_puzzle(puzzle)


def test_numeral_hard():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="hard")
    puzzle = generate_numeral_puzzle("num_hard", rng, config)
    assert verify_puzzle(puzzle)


def test_roman_conversion_roundtrip():
    for n in [1, 4, 9, 14, 42, 99, 399, 1000, 3999]:
        roman = _int_to_roman(n)
        assert _roman_to_int(roman) == n, f"Roundtrip failed for {n}: {roman}"


# ---------------------------------------------------------------------------
# Unit conversion tests
# ---------------------------------------------------------------------------


def test_unit_generation():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_unit_puzzle("unit_001", rng, config)
    assert puzzle.domain == "unit"
    assert len(puzzle.examples) >= 3
    assert verify_puzzle(puzzle), "Unit puzzle failed verification"


def test_unit_easy():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="easy")
    puzzle = generate_unit_puzzle("unit_easy", rng, config)
    assert verify_puzzle(puzzle)


def test_unit_hard():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="hard")
    puzzle = generate_unit_puzzle("unit_hard", rng, config)
    assert verify_puzzle(puzzle)


# ---------------------------------------------------------------------------
# Symbol transformation tests
# ---------------------------------------------------------------------------


def test_symbol_generation():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_symbol_puzzle("sym_001", rng, config)
    assert puzzle.domain == "symbol"
    assert len(puzzle.examples) >= 3
    assert verify_puzzle(puzzle), "Symbol puzzle failed verification"


def test_symbol_easy():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="easy")
    puzzle = generate_symbol_puzzle("sym_easy", rng, config)
    assert verify_puzzle(puzzle)


def test_symbol_hard():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="hard")
    puzzle = generate_symbol_puzzle("sym_hard", rng, config)
    assert verify_puzzle(puzzle)


# ---------------------------------------------------------------------------
# Existing domains still work (backward compatibility)
# ---------------------------------------------------------------------------


def test_bit_still_works():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_bit_puzzle("bit_001", rng, config)
    assert puzzle.domain == "bit"
    assert verify_puzzle(puzzle)


def test_algebra_still_works():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")
    puzzle = generate_algebra_puzzle("alg_001", rng, config)
    assert puzzle.domain == "algebra"
    assert verify_puzzle(puzzle)


# ---------------------------------------------------------------------------
# Deterministic output (same seed -> same puzzles)
# ---------------------------------------------------------------------------


def test_deterministic_output():
    config = GeneratorConfig(num_puzzles=20, seed=123)
    puzzles1 = generate_dataset(config)
    puzzles2 = generate_dataset(config)

    assert len(puzzles1) == len(puzzles2)
    for p1, p2 in zip(puzzles1, puzzles2):
        assert p1.id == p2.id
        assert p1.test_output == p2.test_output
        assert p1.domain == p2.domain


# ---------------------------------------------------------------------------
# Domain mix parsing
# ---------------------------------------------------------------------------


def test_parse_domain_mix_legacy():
    mix = parse_domain_mix("0.5")
    assert mix == {"bit": 0.5, "algebra": 0.5}


def test_parse_domain_mix_new_format():
    mix = parse_domain_mix("bit:0.3,encryption:0.7")
    assert mix == {"bit": 0.3, "encryption": 0.7}


def test_parse_domain_mix_all_domains():
    mix = parse_domain_mix("bit:0.17,algebra:0.17,encryption:0.17,numeral:0.17,unit:0.17,symbol:0.15")
    assert len(mix) == 6
    assert "symbol" in mix


# ---------------------------------------------------------------------------
# Compound transforms (3+ chained operations)
# ---------------------------------------------------------------------------


def test_compound_3_plus_steps():
    from kaggle_data_generator import make_compound_transform
    rng = random.Random(42)
    fn, name, cot = make_compound_transform(rng, "hard")
    assert "Compound:" in name
    # Hard difficulty should produce 3-4 steps
    step_count = name.count(" then ") + 1
    assert step_count >= 3, f"Expected 3+ steps, got {step_count}: {name}"
    # Verify the compound transform is deterministic
    result1 = fn(42)
    result2 = fn(42)
    assert result1 == result2


# ---------------------------------------------------------------------------
# Full dataset generation with all 6 domains
# ---------------------------------------------------------------------------


def test_full_dataset_all_domains():
    config = GeneratorConfig(num_puzzles=60, seed=42)
    puzzles = generate_dataset(config)
    assert len(puzzles) == 60

    # All 6 domains should be present
    domains_seen = set(p.domain for p in puzzles)
    expected = {"bit", "algebra", "encryption", "numeral", "unit", "symbol"}
    assert domains_seen == expected, f"Missing domains: {expected - domains_seen}"

    # 100% verification
    verified = sum(1 for p in puzzles if verify_puzzle(p))
    assert verified == 60, f"Only {verified}/60 puzzles verified"


# ---------------------------------------------------------------------------
# format_prompt includes domain header
# ---------------------------------------------------------------------------


def test_format_prompt_has_domain_header():
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="medium")

    enc = generate_encryption_puzzle("enc", rng, config)
    prompt = format_prompt(enc)
    assert "encryption" in prompt.lower()

    num = generate_numeral_puzzle("num", rng, config)
    prompt = format_prompt(num)
    assert "numeral system" in prompt.lower()

    unit = generate_unit_puzzle("unit", rng, config)
    prompt = format_prompt(unit)
    assert "unit conversion" in prompt.lower()

    sym = generate_symbol_puzzle("sym", rng, config)
    prompt = format_prompt(sym)
    assert "transformation rules" in prompt.lower()


# ---------------------------------------------------------------------------
# Edge cases
# ---------------------------------------------------------------------------


def test_single_puzzle_per_domain():
    """Each domain can generate exactly 1 puzzle."""
    config = GeneratorConfig(num_puzzles=6, seed=42)
    puzzles = generate_dataset(config)
    assert len(puzzles) == 6


def test_empty_transform_doesnt_crash():
    """Symbol puzzle with minimal symbols."""
    rng = random.Random(42)
    config = GeneratorConfig(difficulty="easy")
    puzzle = generate_symbol_puzzle("sym_edge", rng, config)
    assert len(puzzle.test_output) > 0


# ---------------------------------------------------------------------------
# Run all tests
# ---------------------------------------------------------------------------


def run_tests():
    import inspect

    test_functions = [
        (name, obj)
        for name, obj in inspect.getmembers(sys.modules[__name__])
        if name.startswith("test_") and callable(obj)
    ]

    passed = 0
    failed = 0
    for name, func in sorted(test_functions):
        try:
            func()
            passed += 1
            print(f"  PASS: {name}")
        except Exception as e:
            failed += 1
            print(f"  FAIL: {name} -- {e}")

    total = passed + failed
    print(f"\n{passed}/{total} tests passed")
    if failed > 0:
        sys.exit(1)
    print("PASS: All tests passed.")


if __name__ == "__main__":
    run_tests()
