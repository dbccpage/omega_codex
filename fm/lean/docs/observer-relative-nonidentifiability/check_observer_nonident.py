#!/usr/bin/env python3
"""Exact finite controls for 0.2.3.1.7.ObserverRelativeNonidentifiability.

Scope: exhaustive over all finite models with forward, reverse : Bool -> Bool
(16 models; forward 1=visible/0=hidden, reverse 0=u/1=v), all admissible
subsets thereof (2^16), all one-bit receipts/decoders for the fixed pair and
for three reverse values, and the C9 completion configurations (restriction
law, conditional minimum existence, non-uniqueness, degenerates). Witness
agreement (vacuous on the empty class) is checked separately from
witness-relative identifiability (nonempty class plus agreement). Exact
integers/booleans only; no floats. This checker is able to fail: every
check explicitly raises AssertionError on failure, and `verdict` is exercised on both the uncoupled
class (not identifiable) and the coupled subclass (identifiable), so a
checker that always answered one way would fail the positive-detection
control. It verifies the finite statements' scope; it does not verify the
general (arbitrary-type) Lean theorems, which the kernel checks.
"""
from itertools import product

# Model = (forward0, forward1, reverse0, reverse1), each 0/1.
MODELS = list(product((0, 1), repeat=4))
M0 = (1, 0, 0, 0)  # transcript visible/hidden; reverse u,u
M1 = (1, 0, 0, 1)  # transcript visible/hidden; reverse u,v
TRANSCRIPT = (1, 0)


def transcript(m):
    return (m[0], m[1])


def answer(m):
    return m[3]


def residual(admissible):
    return {answer(m) for m in admissible}


def identifiable(admissible):
    return len(residual(admissible)) == 1


def verdict(admissible):
    return "IDENTIFIABLE" if identifiable(admissible) else "NOT-IDENTIFIABLE"


def coupled(m):
    # reverse c = 1 - forward c  (visible->u=0, hidden->v=1)
    return m[2] == 1 - m[0] and m[3] == 1 - m[1]


checks = 0


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(msg)


def main():
    # C5 core: transcript class, residual, no decoder (exhaustive decoders).
    consistent = [m for m in MODELS if transcript(m) == TRANSCRIPT]
    check(len(consistent) == 4, "transcript class size")
    check(M0 in consistent and M1 in consistent, "M0/M1 consistent")
    check(transcript(M0) == transcript(M1), "transcript agreement")
    check(answer(M0) != answer(M1), "reverse disagreement")
    check(residual(consistent) == {0, 1}, "residual is {u,v}")
    check(verdict(consistent) == "NOT-IDENTIFIABLE", "uncoupled verdict")
    decoders = list(product((0, 1), repeat=4))  # maps transcript(2 bits)->bit
    def decode(d, t):
        return d[t[0] * 2 + t[1]]
    check(not any(all(decode(d, transcript(m)) == answer(m) for m in (M0, M1))
                  for d in decoders), "no decoder on pair")
    check(not any(all(decode(d, transcript(m)) == answer(m) for m in MODELS)
                  for d in decoders), "no decoder over uncoupled class")

    # Positive detection: coupling flips the verdict on the same transcript.
    coupled_consistent = [m for m in consistent if coupled(m)]
    check(coupled_consistent == [M1], "only M1 coupled+consistent")
    check(residual(coupled_consistent) == {1}, "coupled residual {v}")
    check(verdict(coupled_consistent) == "IDENTIFIABLE", "coupled verdict flips")
    check(coupled(M1) and not coupled(M0), "M1 coupled, M0 not")

    # C3 both directions, exhaustive witness existence.
    fwd_changes = lambda m: m[0] != m[1]
    rev_changes = lambda m: m[2] != m[3]
    check(any(fwd_changes(m) and not rev_changes(m) for m in MODELS),
          "forward change without reverse change exists")
    check(any(fwd_changes(m) and rev_changes(m) for m in MODELS),
          "forward change with reverse change exists")
    check(any(rev_changes(m) and not fwd_changes(m) for m in MODELS),
          "reverse change without forward change exists")
    check(all(fwd_changes(m) for m in consistent),
          "every consistent model has forward change, yet reverse unsettled")

    # C2 constancy not certified: same sampled pair, constant vs changing state.
    scenarios = []
    for fwd in product((0, 1), repeat=4):      # forward(context,state)
        for state in product((0, 1), repeat=2):  # stateAt(context)
            sampled = (fwd[0 * 2 + state[0]], fwd[1 * 2 + state[1]])
            scenarios.append((sampled, state[0] == state[1]))
    check(any(s == (1, 0) and const for s, const in scenarios),
          "sampled pair with constant state")
    check(any(s == (1, 0) and not const for s, const in scenarios),
          "sampled pair with changing state")

    # C4 witness: irreflexivity does not imply completeness.
    trivial = lambda p, q: False
    ne = lambda p, q: p != q
    check(all(not trivial(p, p) for p in (0, 1)), "trivial witness irreflexive")
    check(not any(trivial(p, q) for p in (0, 1) for q in (0, 1)),
          "trivial witness distinguishes nothing")
    check(ne(1, 0) and not ne(1, 1), "inequality witness on sampled pair")

    # C7 criterion exhaustive over all admissible subsets of the 16 models:
    # identifiable iff nonempty and answer constant; empty class not
    # identifiable despite vacuous agreement; two values block; singleton ok.
    for mask in range(1 << len(MODELS)):
        adm = [MODELS[i] for i in range(len(MODELS)) if mask >> i & 1]
        nonempty_const = bool(adm) and all(answer(m) == answer(adm[0]) for m in adm)
        check(identifiable(adm) == nonempty_const,
              f"criterion at mask {mask}")
    check(residual([]) == set() and not identifiable([]), "empty class")
    check(all(identifiable([m]) for m in MODELS), "singleton classes")
    # Witness agreement vs witness-relative identifiability: agreement is
    # vacuous on the empty class, identifiability additionally requires a
    # nonempty admissible class (inconsistent evidence identifies nothing).
    wit_agrees = lambda w, adm: all(not w(y, z) for y in residual(adm)
                                    for z in residual(adm))
    wit_id = lambda w, adm: bool(adm) and wit_agrees(w, adm)
    def nonempty_const_for(adm):
        return bool(adm) and all(answer(m) == answer(adm[0]) for m in adm)
    for w in (trivial, ne):
        check(wit_agrees(w, []) and not wit_id(w, []),
              "empty class: vacuous agreement, not witness-identifiable")
        check(residual([]) == set() and not identifiable([]),
              "inconsistent evidence: empty residual, not identifiable")
    for mask in range(1 << len(MODELS)):
        adm = [MODELS[i] for i in range(len(MODELS)) if mask >> i & 1]
        for w in (trivial, ne):
            expected = bool(adm) if w is trivial else nonempty_const_for(adm)
            check(wit_id(w, adm) == expected,
                  f"witness-identifiable independently predicted at {mask}")
            check(not identifiable(adm) or wit_id(w, adm),
                  f"exact => witness-identifiable at mask {mask}")
    # Nonempty two-value residual: trivial witness sees it as
    # witness-identifiable; inequality witness does not.
    check(wit_id(trivial, consistent) and not identifiable(consistent),
          "incomplete witness: witness-identifiable, not exact")
    check(not wit_agrees(ne, consistent) and not wit_id(ne, consistent),
          "distinguishing witness blocks")

    # C10: fixed pair one-bit receipt suffices; constant receipt fails;
    # three reverse values defeat every one-bit receipt (exhaustive).
    receipt = lambda m: answer(m)
    check(any(all(d[(transcript(m), receipt(m))] == answer(m) for m in (M0, M1))
              for d in [dict(zip(product(product((0, 1), repeat=2), (0, 1)), vals))
                        for vals in product((0, 1), repeat=8)]),
          "one-bit receipt separates pair")
    for bit in (0, 1):
        check(not any(all(d[(transcript(m), bit)] == answer(m) for m in (M0, M1))
                      for d in [dict(zip(product(product((0, 1), repeat=2), (0, 1)), vals))
                                for vals in product((0, 1), repeat=8)]),
              f"constant receipt {bit} fails")
    for r in product((0, 1), repeat=3):        # receipt Fin3 -> Bool
        for d in product((0, 1, 2), repeat=2):  # decode Bool -> Fin3
            check(not all(d[r[i]] == i for i in range(3)),
                  f"one bit cannot separate three: r={r} d={d}")

    # C9 completion with restriction law: extensions only restrict the
    # original admissible class; they cannot introduce models or answers.
    # (a) No-restriction extension of a non-identifiable query does not
    # complete; completing extensions must exclude an admissible model.
    # (The Lean identity theorem empty_extension_completes_of_identifiable
    # was removed; this is its substantive replacement's finite shadow.)
    check(not identifiable(consistent),
          "no-restriction extension does not complete non-identifiable query")
    check(identifiable(coupled_consistent),
          "already-identifiable class needs no restriction")
    # (b) Constant cost: every completing extension is a minimum (non-unique).
    extensions = {"empty": consistent, "receipt0": [M0], "receipt1": [M1]}
    # Restriction law: every after-class is a subset of the original, so
    # every after-residual is a subset of the original residual (no new
    # answer values, completing or not).
    for w, adm in extensions.items():
        check(set(adm) <= set(consistent), f"{w} restricts original class")
        check(residual(adm) <= residual(consistent),
              f"{w} introduces no new answer values")
    completing = [w for w, adm in extensions.items() if identifiable(adm)]
    check(completing == ["receipt0", "receipt1"], "completing extensions")
    for w in completing:
        check(any(m not in extensions[w] for m in consistent),
              f"completing {w} excludes an originally admissible model")
        check(residual(extensions[w]) <= residual(consistent),
              f"completing {w}: singleton value already originally possible")
    # Conditional minimum existence (finite shadow): with separating
    # costs a minimum exists and is the cheapest completing extension;
    # existence is conditional on some extension completing.
    sep_cost = {"empty": 5, "receipt0": 3, "receipt1": 7}
    sep_minima = [w for w in completing
                  if all(sep_cost[w] <= sep_cost[o] for o in completing)]
    check(sep_minima == ["receipt0"], "separating cost: minimum exists")
    check(min(sep_cost[w] for w in completing) == 3, "minimum cost attained")
    const_cost = {w: 7 for w in extensions}
    minima = [w for w in completing
              if all(const_cost[w] <= const_cost[o] for o in completing)]
    check(len(minima) == 2, "constant cost: minimum not unique")
    # (c) Empty original class: restriction forces every after-class
    # empty, so nothing completes. Empty-after likewise.
    check(all(set(adm) <= set() for adm in [[]]),
          "empty original: only empty after-class restricts it")
    check(not identifiable([]), "empty original: no completion")
    check(not any(identifiable([]) for _ in extensions),
          "empty-after: no completion at any cost")
    # (d) Total relation trivializes quotient form on a two-value residual.
    total = lambda y, z: True
    check(any(all(total(z, y) for z in residual(consistent))
              for y in residual(consistent)),
          "total relation: quotient form vacuous despite |R|=2")
    # (e) Empty W family with non-identifiable residual: no completion exists.
    empty_family = ()
    check(not any(identifiable(adm) for adm in empty_family),
          "empty extension family admits no completion")

    print(f"PASS {checks} exact checks; uncoupled={verdict(consistent)} "
          f"coupled={verdict(coupled_consistent)} residual={sorted(residual(consistent))}")


if __name__ == "__main__":
    main()
