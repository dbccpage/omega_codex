#!/usr/bin/env python3
"""MUSE-IR-004 cp1 (e): executable counterexample in the actual Python machinery.

K(x) = position-equality report: first-occurrence labels (aleph_ir.obstruction
.partition_word) together with the position-equality relation.  Marked variant
K_P(x) here is only a membership mask; it is used with singleton P.
For multiple named probes the CP3 marked report also preserves the probe name.

Run: python3 omega_engine_one_aleph_ir/distinctions/counterexample.py from repository root.
AuthorityEffect: None. Finite executable evidence only.
"""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from aleph_ir.obstruction import partition_word, llr_append_example, find_obstructions
from aleph_ir.refine import llr_append_refinement
from aleph_ir import llr

ref = llr.reference_sweep()  # last-occurrence oracle (canonical/decode)


def relation(x):
    return tuple(tuple(x[i] == x[j] for j in range(len(x))) for i in range(len(x)))


def K(x):
    """Position-equality report: first-occurrence labels + equality relation."""
    labels = partition_word(x)
    # labels and relation determine each other; keep both, assert agreement
    assert relation(x) == tuple(
        tuple(labels[i] == labels[j] for j in range(len(x))) for i in range(len(x)))
    return (labels, relation(x))


def K_marked(x, P):
    return (K(x), tuple(v in P for v in x))


def K_last(x):
    """Lean partitionWord analogue: word of last-literal canonical form."""
    word, _dict = ref.canonical(list(x))
    return tuple(word)


# --- 1. [7] and [8] have the same K; appending 7 separates -----------------
assert K([7]) == K([8]) == ((0,), ((True,),))
assert K([7, 7]) == ((0, 0), ((True, True), (True, True)))
assert K([8, 7]) == ((0, 1), ((True, False), (False, True)))
assert K([7, 7]) != K([8, 7])
# same for the last-literal word (Lean partitionWord): labels may differ in
# general, the induced relation does not
assert K_last([7]) == K_last([8]) == (0,)
assert K_last([7, 7]) != K_last([8, 7])
for x in ([8, 7, 8], [7, 8, 9, 8], [9, 9, 7]):
    lab = partition_word(x)
    assert relation(x) == tuple(tuple(lab[i] == lab[j] for j in range(len(x)))
                                 for i in range(len(x)))
    lw = K_last(x)
    assert relation(x) == tuple(tuple(lw[i] == lw[j] for j in range(len(x)))
                                 for i in range(len(x)))
print("1. K([7])=K([8])=(0,); append 7: K([7,7])=(0,0) != K([8,7])=(0,1)")

# existing machinery agrees: no word-only append decoder (729 functions)
ex = llr_append_example()
assert ex["merged_by_word"] and ex["separated_after_append"]
assert ex["append_decoder_on_words_alone"]["functions_enumerated"] == 729
assert ex["append_decoder_on_words_alone"]["functions_satisfying"] == 0
obs = find_obstructions([(7,), (8,)], {(7,): K([7]), (8,): K([8])},
                        protected={"append_7": {(7,): K([7, 7]), (8,): K([8, 7])}})
assert obs.obstructed
print("   llr_append_example: 0/729 word decoders; find_obstructions obstructed")

# --- 2. P={7}: [8],[9] indistinguishable under P-suffixes (and fresh) -------
P = {7}
assert K_marked([8], P) == K_marked([9], P)
count = 0
for alphabet in [(7,), (7, 10)]:  # P-suffixes; P + one fresh literal 10
    for n in range(5):            # length <= 4
        for suffix in itertools.product(alphabet, repeat=n):
            assert K_marked([8, *suffix], P) == K_marked([9, *suffix], P), suffix
            assert K_last([8, *suffix]) == K_last([9, *suffix]), suffix
            count += 1
print(f"2. P={{7}}: [8],[9] same K_P under {count} suffixes "
      "(alphabets {7} and {7,10}, length<=4)")
# Reasoning (not enumeration): the transposition swapping 8<->9 and fixing
# every other literal, in particular 7 and any fresh literal, maps [8]+s to
# [9]+s whenever s contains neither 8 nor 9.  K and the P-marks are invariant
# under any literal relabelling fixing P pointwise, so the equality holds for
# suffixes of every length over literals outside {8,9}.  Boundary: a suffix
# mentioning 8 separates, so this is relative to the P/fresh demand, not to
# unrestricted append:
assert K_marked([8, 8], P) != K_marked([9, 8], P)
print("   boundary: suffix [8] separates K([8,8])=(0,0) from K([9,8])=(0,1)")

# --- 3. 4-state absorbing fixture vs unbounded append -----------------------
X, result = llr_append_refinement()
assert X == [(7,), (8,), (7, 7), (8, 7)] and result.injective
# In the fixture append_7 is absorbing on post-append states by construction:
# transition (8,7)->(8,7).  True append is not absorbing and has no finite
# closed carrier around these states:
assert K([8, 7]) != K([8, 7, 7])           # (0,1) vs (0,1,1)
states = [tuple([8] + [7] * n) for n in range(6)]
assert len(set(states)) == 6 and len({K(s) for s in states}) == 6
# Injectivity of refinement on the 4-state closed fixture therefore does not
# transfer to the unbounded append system: [8] vs [9] above are merged by K_P
# and no P-suffix separates them, while unrestricted append does.
print("3. llr_append_refinement: injective on 4-state absorbing fixture "
      f"{X}; true append_7: (8,7)->(8,7,7), K changes; unbounded orbit distinct")
print("RESULT pass")
