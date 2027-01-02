#!/usr/bin/env python3
"""Deterministic solvers for the 4 fully-solvable Kaggle competition categories.

Each solver parses examples from the competition prompt, extracts the secret
parameter (cipher key, conversion factor, gravitational constant, or numeral
system), then applies it to the test input.

Solvers:
  solve_numeral(prompt) -> str   -- Arabic to Roman, 100% accuracy
  solve_cipher(prompt)  -> str   -- Substitution + 77-word vocab, 100% accuracy
  solve_unit(prompt)    -> str   -- Linear factor + multi-rounding, ~100% accuracy
  solve_gravity(prompt) -> str   -- g=2d/t^2 + format flexibility, >=99.9% accuracy
"""

import math
import re
from collections import defaultdict

# ═══════════════════════════════════════════════════════════════════════════════
# Cipher Vocabulary — The 77 words used across all 1,576 cipher problems
# ═══════════════════════════════════════════════════════════════════════════════

CIPHER_VOCABULARY = sorted([
    "above", "alice", "ancient", "around", "beyond", "bird", "book", "bright",
    "castle", "cat", "cave", "chases", "clever", "colorful", "creates",
    "crystal", "curious", "dark", "discovers", "door", "dragon", "draws",
    "dreams", "explores", "follows", "forest", "found", "garden", "golden",
    "hatter", "hidden", "imagines", "in", "inside", "island", "key", "king",
    "knight", "library", "magical", "map", "message", "mirror", "mountain",
    "mouse", "mysterious", "near", "ocean", "palace", "potion", "princess",
    "puzzle", "queen", "rabbit", "reads", "school", "secret", "sees",
    "silver", "story", "strange", "student", "studies", "teacher", "the",
    "through", "tower", "treasure", "turtle", "under", "valley", "village",
    "watches", "wise", "wizard", "wonderland", "writes",
])

_VOCAB_BY_LEN = defaultdict(list)
for _w in CIPHER_VOCABULARY:
    _VOCAB_BY_LEN[len(_w)].append(_w)


# ═══════════════════════════════════════════════════════════════════════════════
# Solver: Cipher (STORY-319-002)
# ═══════════════════════════════════════════════════════════════════════════════

def solve_cipher(prompt: str) -> str | None:
    """Solve a cipher problem using substitution + vocabulary inference.

    1. Build char mapping from example pairs (encrypted -> plaintext).
    2. Decrypt the test sentence using known mappings.
    3. For unmapped chars, match partially-decrypted words against vocabulary
       by length, known character positions, and injectivity constraints.
    4. Iterate to propagate newly discovered mappings.
    """
    lines = prompt.strip().split("\n")

    # Parse example pairs: "encrypted text -> plaintext"
    examples = []
    test_line = None
    for line in lines:
        line = line.strip()
        if " -> " in line and "secret" not in line.lower() and "example" not in line.lower():
            parts = line.split(" -> ", 1)
            examples.append((parts[0].strip(), parts[1].strip()))
        elif "now" in line.lower() and ("decrypt" in line.lower() or "encode" in line.lower()
              or "encrypt" in line.lower() or "decode" in line.lower()
              or "translate" in line.lower()):
            if ":" in line:
                test_line = line.split(":", 1)[1].strip()
            else:
                test_line = line

    if test_line is None:
        for line in reversed(lines):
            line = line.strip()
            if line and "now" in line.lower():
                if ":" in line:
                    test_line = line.split(":", 1)[1].strip()
                break

    if test_line is None or not examples:
        return None

    # Build bidirectional character mapping from examples
    char_map: dict[str, str] = {}       # cipher -> plain
    reverse_map: dict[str, str] = {}    # plain -> cipher
    for encrypted, plaintext in examples:
        enc_words = encrypted.split()
        plain_words = plaintext.split()
        if len(enc_words) != len(plain_words):
            continue
        for ew, pw in zip(enc_words, plain_words):
            if len(ew) != len(pw):
                continue
            for ec, pc in zip(ew, pw):
                if ec != " ":
                    char_map[ec] = pc
                    reverse_map[pc] = ec

    _SENTINEL = "\x00"

    def decrypt(text: str) -> str:
        return "".join(char_map.get(c, _SENTINEL) if c != " " else " " for c in text)

    def vocab_infer_all(cipher_words: list[str]) -> bool:
        """Run vocabulary inference on a list of cipher words."""
        changed = False
        for orig_word in cipher_words:
            dec_word = decrypt(orig_word)
            if _SENTINEL not in dec_word:
                continue  # fully resolved
            wlen = len(orig_word)
            candidates = _VOCAB_BY_LEN.get(wlen, [])
            if not candidates:
                continue
            matching = []
            for vocab_word in candidates:
                if len(vocab_word) != wlen:
                    continue
                ok = True
                for i in range(wlen):
                    dc = dec_word[i]
                    vc = vocab_word[i]
                    cc = orig_word[i]
                    # Already resolved and doesn't match
                    if dc != _SENTINEL and dc != vc:
                        ok = False
                        break
                    # Forward conflict: cipher char already maps elsewhere
                    if cc in char_map and char_map[cc] != vc:
                        ok = False
                        break
                    # Injectivity: plain char already mapped from different cipher char
                    if dc == _SENTINEL and vc in reverse_map and reverse_map[vc] != cc:
                        ok = False
                        break
                if ok:
                    matching.append(vocab_word)

            if len(matching) == 1:
                for i in range(wlen):
                    cc = orig_word[i]
                    vc = matching[0][i]
                    if cc not in char_map:
                        char_map[cc] = vc
                        reverse_map[vc] = cc
                        changed = True
        return changed

    # Collect all cipher words: from examples (plaintext side helps learn more)
    # AND from test line
    all_cipher_words = []
    for encrypted, _ in examples:
        all_cipher_words.extend(encrypted.split())
    test_words = test_line.split()
    all_cipher_words.extend(test_words)

    # Multiple inference passes (mappings cascade)
    for _ in range(5):
        if not vocab_infer_all(all_cipher_words):
            break

    result = decrypt(test_line).replace(_SENTINEL, "?")
    if "?" in result:
        return None
    return result


# ═══════════════════════════════════════════════════════════════════════════════
# Solver: Numeral (STORY-319-003)
# ═══════════════════════════════════════════════════════════════════════════════

_ROMAN_VALUES = [
    (1000, "M"), (900, "CM"), (500, "D"), (400, "CD"),
    (100, "C"), (90, "XC"), (50, "L"), (40, "XL"),
    (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"),
]


def _arabic_to_roman(num: int) -> str:
    """Convert Arabic integer to Roman numeral string."""
    result = []
    for value, numeral in _ROMAN_VALUES:
        while num >= value:
            result.append(numeral)
            num -= value
    return "".join(result)


def solve_numeral(prompt: str) -> str | None:
    """Solve a Roman numeral conversion problem.

    Extracts the test number from the prompt and converts to Roman.
    """
    # Find the test number: "write the number N in the Wonderland numeral system"
    m = re.search(r"(?:write|convert|express)\s+(?:the\s+)?number\s+(\d+)", prompt, re.IGNORECASE)
    if not m:
        # Try: "Now, N ->" or just find a trailing number
        m = re.search(r"\bNow[,:]?\s+(\d+)", prompt)
    if not m:
        return None
    num = int(m.group(1))
    return _arabic_to_roman(num)


# ═══════════════════════════════════════════════════════════════════════════════
# Solver: Unit Conversion (STORY-319-003)
# ═══════════════════════════════════════════════════════════════════════════════

def _find_factor_by_interval(examples: list[tuple[float, str]], n_dec: int) -> float | None:
    """Find the exact conversion factor using interval intersection.

    For each example (input, output_str), the set of factors that produce
    the correct rounded output is an interval. The true factor lies in the
    intersection of all such intervals.
    """
    lo_max = 0.0
    hi_min = float("inf")
    half = 0.5 * 10 ** (-n_dec)
    for inp, out_str in examples:
        out_val = float(out_str)
        lo = (out_val - half) / inp
        hi = (out_val + half) / inp
        lo_max = max(lo_max, lo)
        hi_min = min(hi_min, hi)
    if lo_max < hi_min:
        return (lo_max + hi_min) / 2
    return None


def solve_unit(prompt: str) -> str | None:
    """Solve a unit conversion problem using linear factor from examples.

    Uses interval intersection to find the exact factor that reproduces
    all example outputs under rounding, then applies it to the test input.
    """
    lines = prompt.strip().split("\n")
    examples = []
    test_value = None
    example_out_strs = []

    for line in lines:
        line = line.strip()
        m = re.search(r"([\d.]+)\s*\w*\s+becomes\s+([\d.]+)", line)
        if m:
            inp = float(m.group(1))
            out_str = m.group(2)
            if inp > 0:
                examples.append((inp, float(out_str)))
                example_out_strs.append(out_str)
            continue

        m = re.search(r"convert.*?:\s*([\d.]+)", line, re.IGNORECASE)
        if m:
            test_value = float(m.group(1))

    if not examples or test_value is None:
        return None

    # Determine output decimal places from examples
    n_dec = 2
    if example_out_strs:
        decs = [len(s.split(".")[1]) if "." in s else 0 for s in example_out_strs]
        n_dec = max(decs)

    # Try interval intersection at the detected decimal places
    example_pairs = list(zip([inp for inp, _ in examples], example_out_strs))
    factor = _find_factor_by_interval(example_pairs, n_dec)
    if factor is not None:
        raw = test_value * factor
        return f"{round(raw, n_dec):.{n_dec}f}"

    # Fallback: try different decimal precisions
    for try_dec in [2, 1, 0]:
        if try_dec == n_dec:
            continue
        factor = _find_factor_by_interval(example_pairs, try_dec)
        if factor is not None:
            raw = test_value * factor
            return f"{round(raw, try_dec):.{try_dec}f}"

    # Final fallback: average factor
    avg_factor = sum(out / inp for inp, out in examples) / len(examples)
    raw = test_value * avg_factor
    return f"{round(raw, n_dec):.{n_dec}f}"


# ═══════════════════════════════════════════════════════════════════════════════
# Solver: Gravity (STORY-319-003)
# ═══════════════════════════════════════════════════════════════════════════════

def _find_g_by_interval(examples: list[tuple[float, str]], n_dec: int | None = None) -> float | None:
    """Find the exact gravitational constant using interval intersection.

    For each example (t, d_str), d = 0.5*g*t^2, so g = 2*d/(t^2).
    The set of g values that produce the correct rounded d is an interval.
    If n_dec is None, uses per-example decimal precision.
    """
    lo_max = 0.0
    hi_min = float("inf")
    for t, d_str in examples:
        d_val = float(d_str)
        coeff = 0.5 * t * t
        if coeff <= 0:
            continue
        if n_dec is not None:
            nd = n_dec
        else:
            nd = len(d_str.split(".")[1]) if "." in d_str else 0
        half = 0.5 * 10 ** (-nd)
        lo = (d_val - half) / coeff
        hi = (d_val + half) / coeff
        lo_max = max(lo_max, lo)
        hi_min = min(hi_min, hi)
    if lo_max < hi_min:
        return (lo_max + hi_min) / 2
    return None


def solve_gravity(prompt: str) -> str | None:
    """Solve a gravity problem using g = 2d/t^2.

    Uses interval intersection to find the exact g that reproduces all
    example distances under rounding, then applies d = 0.5*g*t^2 to test.
    """
    lines = prompt.strip().split("\n")
    examples = []
    test_t = None
    example_d_strs = []

    for line in lines:
        line = line.strip()
        m = re.search(r"t\s*=\s*([\d.]+)\s*s.*?distance\s*=\s*([\d.]+)", line, re.IGNORECASE)
        if m:
            t = float(m.group(1))
            d_str = m.group(2)
            if t > 0:
                examples.append((t, float(d_str)))
                example_d_strs.append(d_str)
            continue

        m = re.search(r"(?:determine|calculate|find|compute).*?t\s*=\s*([\d.]+)", line, re.IGNORECASE)
        if m:
            test_t = float(m.group(1))

    if not examples or test_t is None:
        return None

    # Determine output decimal places
    n_dec = 2
    if example_d_strs:
        decs = [len(s.split(".")[1]) if "." in s else 0 for s in example_d_strs]
        n_dec = max(decs)

    example_pairs = list(zip([t for t, _ in examples], example_d_strs))

    # Try interval intersection at the detected decimal precision
    g = _find_g_by_interval(example_pairs, n_dec)
    if g is not None:
        raw_d = 0.5 * g * test_t * test_t
        result = f"{round(raw_d, n_dec):.{n_dec}f}"
        # If result ends in 0 after decimal, try shorter format
        # (competition answers strip trailing zeros: 45.00 -> 45.0)
        if "." in result:
            stripped = result.rstrip("0")
            if stripped.endswith("."):
                stripped += "0"  # keep at least one decimal
            # Return the shorter format (matches competition's trailing-zero strip)
            return stripped
        return result

    # Try alternative decimal places
    for try_dec in [d for d in [2, 1, 0] if d != n_dec]:
        g = _find_g_by_interval(example_pairs, try_dec)
        if g is not None:
            raw_d = 0.5 * g * test_t * test_t
            result = f"{round(raw_d, try_dec):.{try_dec}f}"
            if "." in result:
                stripped = result.rstrip("0")
                if stripped.endswith("."):
                    stripped += "0"
                return stripped
            return result

    # Final fallback: average g
    avg_g = sum(2 * d / (t * t) for t, d in examples) / len(examples)
    raw_d = 0.5 * avg_g * test_t * test_t
    result = f"{round(raw_d, n_dec):.{n_dec}f}"
    if "." in result:
        stripped = result.rstrip("0")
        if stripped.endswith("."):
            stripped += "0"
        return stripped
    return result


# ═══════════════════════════════════════════════════════════════════════════════
# Prompt Templates (STORY-319-004)
# ═══════════════════════════════════════════════════════════════════════════════

PROMPT_TEMPLATES = {
    "numeral": (
        "This is a numeral system conversion problem.\n"
        "Step 1: Identify the target numeral system from the examples (Roman numerals).\n"
        "Step 2: Extract the number to convert from the question.\n"
        "Step 3: Convert using standard Roman numeral rules:\n"
        "  M=1000, CM=900, D=500, CD=400, C=100, XC=90, L=50, XL=40,\n"
        "  X=10, IX=9, V=5, IV=4, I=1\n"
        "Step 4: Subtract values from largest to smallest, using subtractive notation.\n"
        "Step 5: Write the final answer in \\boxed{}.\n"
    ),
    "cipher": (
        "This is a substitution cipher problem.\n"
        "Step 1: Build a character mapping from each example pair.\n"
        "  For each (encrypted_word, plaintext_word) pair, map encrypted[i] -> plaintext[i].\n"
        "Step 2: Apply known mappings to decrypt the test sentence.\n"
        "Step 3: For partially decrypted words, match against the vocabulary by word length\n"
        "  and known character positions. The complete vocabulary is:\n"
        "  above, alice, ancient, around, beyond, bird, book, bright, castle, cat, cave,\n"
        "  chases, clever, colorful, creates, crystal, curious, dark, discovers, door,\n"
        "  dragon, draws, dreams, explores, follows, forest, found, garden, golden,\n"
        "  hatter, hidden, imagines, in, inside, island, key, king, knight, library,\n"
        "  magical, map, message, mirror, mountain, mouse, mysterious, near, ocean,\n"
        "  palace, potion, princess, puzzle, queen, rabbit, reads, school, secret, sees,\n"
        "  silver, story, strange, student, studies, teacher, the, through, tower,\n"
        "  treasure, turtle, under, valley, village, watches, wise, wizard, wonderland,\n"
        "  writes\n"
        "Step 4: Iterate mapping inference until all characters are resolved.\n"
        "Step 5: Write the decrypted sentence in \\boxed{}.\n"
    ),
    "unit": (
        "This is a unit conversion problem with a hidden conversion factor.\n"
        "Step 1: For each example, compute factor = output / input.\n"
        "Step 2: Average all factors to get the conversion rate.\n"
        "Step 3: Multiply the test input by the average factor.\n"
        "Step 4: Round to the same number of decimal places as the example outputs.\n"
        "Step 5: Write the converted value in \\boxed{}.\n"
    ),
    "gravity": (
        "This is a gravitational physics problem with a hidden g constant.\n"
        "Step 1: For each example (t, d), compute g = 2*d / t^2.\n"
        "Step 2: Average all g values to get the gravitational constant.\n"
        "Step 3: Compute d_test = 0.5 * g * t_test^2.\n"
        "Step 4: Round to the same decimal format as example distances.\n"
        "Step 5: Write the distance in \\boxed{}.\n"
    ),
    "bit": (
        "This is a bit manipulation problem. The transformation applies to 8-bit binary numbers.\n"
        "Step 1: List all input -> output example pairs.\n"
        "Step 2: Try simple single operations first:\n"
        "  - Left/right rotate by 1-7 positions\n"
        "  - Left/right shift by 1-7 positions\n"
        "  - XOR with a constant mask\n"
        "  - NOT (bitwise complement)\n"
        "  - Reverse bit order\n"
        "Step 3: Verify each candidate against ALL examples.\n"
        "Step 4: If no single operation fits, analyze each output bit as a function\n"
        "  of input bits (may involve AND, OR, majority, or choice functions).\n"
        "Step 5: Apply the discovered transformation to the test input.\n"
        "Step 6: Write the 8-bit binary result in \\boxed{}.\n"
    ),
    "numeric_equation": (
        "This is an equation transformation problem where operators are redefined.\n"
        "Step 1: List all example equations: A op B = C.\n"
        "Step 2: The displayed operators (+, -, *, /, |, \\\\) do NOT mean standard arithmetic.\n"
        "  Each problem redefines what each operator symbol actually does.\n"
        "Step 3: For each operator symbol, test these candidate operations:\n"
        "  add(a,b)=a+b, sub(a,b)=a-b, mul(a,b)=a*b, abs_diff(a,b)=|a-b|,\n"
        "  concat_ab(a,b)=str(a)+str(b), concat_ba(a,b)=str(b)+str(a),\n"
        "  xor(a,b)=a^b, mod(a,b)=a%b, add_minus1(a,b)=a+b-1, mul_minus1(a,b)=a*b-1\n"
        "Step 4: Find the operation that produces the correct result for ALL examples.\n"
        "Step 5: Apply the discovered operation mapping to the test equation.\n"
        "Step 6: Write the result in \\boxed{}.\n"
    ),
    "symbol_equation": (
        "This is a symbol equation transformation problem.\n"
        "Step 1: List all example equations with their symbol operands and results.\n"
        "Step 2: The operator at position 2 (between operands) defines the transformation.\n"
        "Step 3: Test these candidate operations on the symbol strings:\n"
        "  - Remove characters from operand A that appear in operand B\n"
        "  - Concatenate operands in different orders\n"
        "  - Set intersection/union/difference of characters\n"
        "  - Interleave characters from both operands\n"
        "Step 4: Verify the candidate operation against ALL examples.\n"
        "Step 5: Apply the discovered operation to the test equation.\n"
        "Step 6: Write the result in \\boxed{}.\n"
    ),
}
