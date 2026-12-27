"""Checkpoint 4, item (10): transfer to held-out systems.

Three held-out cases, none used to build the core example:
  A. distinguishing word of minimal length >= 2 (BFS + enumeration proof)
  B. genuinely redundant state (merged; distinguishing witness: none)
  C. typed occurrence selection with invalid intermediate indices
     (refusal semantics; what transfers and what does not)

No LLR-specific rule anywhere: the same generic checker is applied to all
three. Run: python3 transfer.py
"""
from itertools import product

from aleph_ir.distinctions.adapter import (System, check_partition, coarsest_partition,
                  distinguishing_word, reachable_pairs)


def words_upto(alphabet, max_len):
    for n in range(max_len + 1):
        yield from product(alphabet, repeat=n)


# ---------------------------------------------------------------- A: length >= 2
def case_a():
    # x and y agree on readout now and after any single letter; only the
    # second 'a' separates them (x2 reads 1, y2 reads 0). 'b' is a self-loop
    # everywhere so the alphabet is not a singleton and enumeration is real.
    states = ["x", "y", "x1", "y1", "x2", "y2"]
    delta = {}
    nxt = {"x": "x1", "y": "y1", "x1": "x2", "y1": "y2", "x2": "x2", "y2": "y2"}
    for s in states:
        delta[(s, "a")] = nxt[s]
        delta[(s, "b")] = s
    readout = {s: (1 if s == "x2" else 0) for s in states}
    system = System(states, ["a", "b"], delta, readout, {s: False for s in states})

    w = distinguishing_word(system, "x", "y")
    assert w == ("a", "a"), w
    assert len(w) >= 2
    # Minimality by enumeration: every word of length < 2 fails to distinguish,
    # and BFS layering (core.distinguishing_word) certifies no shorter word.
    shorter = list(words_upto(system.alphabet, 1))
    assert len(shorter) == 3  # (), (a,), (b,)
    for u in shorter:
        assert system.observable(system.step("x", u)) == \
            system.observable(system.step("y", u)), u
    # And the witness itself works:
    assert system.observable(system.step("x", w)) != system.observable(system.step("y", w))
    # The generic checker accepts the coarsest marked partition and rejects
    # the naive merge of x and y (lost distinction, only visible at length 2).
    part = coarsest_partition(system)
    ok, reasons = check_partition(system, part, claim_coarsest=True)
    assert ok, reasons
    naive = (("x", "y"), ("x1", "y1"), ("x2",), ("y2",))
    ok, reasons = check_partition(system, naive, claim_coarsest=False)
    assert not ok and any("unstable" in r for r in reasons), reasons
    print(f"A length>=2: minimal distinguishing word for (x,y) = {''.join(w)!r} "
          f"(len {len(w)}); {len(shorter)} shorter words enumerated, none distinguishes; "
          f"coarsest partition {part} accepted; naive merge rejected: {reasons}")
    return {"case": "A", "witness": list(w), "partition": [list(b) for b in part]}


# ---------------------------------------------------------------- B: redundant state
def case_b():
    # p and q are genuinely redundant: same readout, same probe, and every
    # letter takes them to states that are again indistinguishable
    # ('b' swaps them, 'a' sends both to r). They must merge.
    states = ["p", "q", "r"]
    delta = {("p", "a"): "r", ("q", "a"): "r", ("r", "a"): "r",
             ("p", "b"): "q", ("q", "b"): "p", ("r", "b"): "r"}
    readout = {"p": 0, "q": 0, "r": 1}
    probe = {"p": True, "q": True, "r": False}
    system = System(states, ["a", "b"], delta, readout, probe)

    w = distinguishing_word(system, "p", "q")
    assert w is None, w  # witness: none
    closure = reachable_pairs(system, "p", "q")
    assert closure == {("p", "q"), ("q", "p"), ("r", "r")}, closure
    for (u, v) in closure:  # closure proof: observables agree on every reachable pair
        assert system.observable(u) == system.observable(v)
    part = coarsest_partition(system)
    assert part == (("p", "q"), ("r",)), part
    ok, reasons = check_partition(system, part, claim_coarsest=True)
    assert ok, reasons
    print(f"B redundant: p,q merged in {part}; distinguishing witness = None; "
          f"reachable-pair closure {sorted(closure)} agrees on readout+probe everywhere")
    return {"case": "B", "witness": None, "partition": [list(b) for b in part]}


# ---------------------------------------------------------------- C: occurrence selection
# Typed occurrences: (value, type, source). Two occurrences share value+type
# but differ in source, so source binding is testable separately from value.
OCCURRENCES = (
    (10, "Int", "A"),
    (10, "Int", "E"),
    ("x", "Str", "B"),
    (20, "Int", "C"),
)


def selection_system(readout_mode="full"):
    """Encode occurrence selection as a finite deterministic system.

    State: (remaining occurrence indices, selected indices in order, status)
    with status in {ok, refused, done}. Actions: index letters '0'..'3'
    (index into the *remaining* list) and 'F' (finish).
    An out-of-range index is a transition to the absorbing refused status;
    refusal is an observable readout, and the partial selection is NOT
    promoted to a lawful response.
    Finish is lawful iff the joint constraint holds: exactly one Int and
    exactly one Str selected. Each step can be locally valid while the
    joint constraint fails.
    readout_mode='full'   : done readout carries ordered values + sources.
    readout_mode='values' : done readout carries ordered values only
                            (source binding erased -- used to show the loss).
    """
    start = (tuple(range(len(OCCURRENCES))), (), "ok")
    alphabet = ["0", "1", "2", "3", "F"]

    def trans(state, a):
        remaining, selected, status = state
        if status != "ok":
            return state  # refused/done are absorbing
        if a == "F":
            return (remaining, selected, "done")
        i = int(a)
        if i >= len(remaining):
            return (remaining, selected, "refused")  # invalid intermediate index
        return (remaining[:i] + remaining[i + 1:], selected + (remaining[i],), "ok")

    # Generate reachable states.
    states = [start]
    seen = {start}
    frontier = [start]
    while frontier:
        nxt_frontier = []
        for st in frontier:
            for a in alphabet:
                t = trans(st, a)
                if t not in seen:
                    seen.add(t)
                    states.append(t)
                    nxt_frontier.append(t)
        frontier = nxt_frontier

    def readout(state):
        remaining, selected, status = state
        if status == "ok":
            return ("OK",)
        if status == "refused":
            return ("REFUSAL",)
        types = sorted(OCCURRENCES[i][1] for i in selected)
        if types != ["Int", "Str"]:  # joint lawful-response constraint
            return ("REFUSAL_UNLAWFUL",)
        values = tuple(OCCURRENCES[i][0] for i in selected)
        if readout_mode == "values":
            return ("LAWFUL", values)
        sources = tuple(OCCURRENCES[i][2] for i in selected)
        return ("LAWFUL", values, sources)

    name = {st: repr(st) for st in states}
    delta = {(name[st], a): name[trans(st, a)] for st in states for a in alphabet}
    system = System([name[st] for st in states], alphabet, delta,
                    {name[st]: readout(st) for st in states},
                    {name[st]: False for st in states})
    return system, name[start]


def run_selection(system, start, seq):
    end = system.step(start, tuple(seq))
    return system.readout[end]


def case_c():
    system, start = selection_system("full")
    # Invalid intermediate index: '0' selects occurrence 0 (3 remain),
    # then '3' is out of range for the remaining list -> refusal.
    assert run_selection(system, start, "03") == ("REFUSAL",)
    # The partial selection (10,) is not promoted: finishing after it is
    # unlawful, and the refused readout carries no partial values.
    assert run_selection(system, start, "0F") == ("REFUSAL_UNLAWFUL",)
    # Ordered values: selection order is visible in the lawful readout.
    assert run_selection(system, start, "01F") == ("LAWFUL", (10, "x"), ("A", "B"))
    assert run_selection(system, start, "20F") == ("LAWFUL", ("x", 10), ("B", "A"))
    # Source binding: same ordered values, different source -> different readout.
    assert run_selection(system, start, "11F") == ("LAWFUL", (10, "x"), ("E", "B"))
    # Joint constraint: two locally valid Int selections, jointly unlawful.
    assert run_selection(system, start, "00F") == ("REFUSAL_UNLAWFUL",)
    # The generic checker transfers to this encoded machine as-is.
    part = coarsest_partition(system)
    ok, reasons = check_partition(system, part, claim_coarsest=True)
    assert ok, reasons
    # Refusal is a genuine distinguishing outcome: initial state vs the state
    # after selecting occurrence 0 both read OK, but '3' separates them
    # (valid initially, refusal after one removal).
    after0 = system.step(start, ("0",))
    assert system.readout[start] == system.readout[after0] == ("OK",)
    w = distinguishing_word(system, start, after0)
    assert w == ("3",), w

    # Counterexample when refusal is NOT modelled: treat an invalid index as
    # a no-op (partial function completed by self-loop, refusal erased).
    # Then 0,3,1,F finishes lawfully in the erased model but is a refusal in
    # the real semantics -- a checker verdict on the erased model does not
    # transfer. Transfer holds only with refusal as readout/transition outcome.
    erased, estart = selection_system("full")
    # rebuild erased variant: refused states read OK and 'F' from a state that
    # would have refused instead finishes from its partial selection.
    # Simplest faithful erasure: replay the sequence with invalid = no-op.
    remaining, selected = list(range(len(OCCURRENCES))), []
    for a in "031":
        i = int(a)
        if i < len(remaining):
            selected.append(remaining.pop(i))
        # else: erased -- silently ignored
    erased_types = sorted(OCCURRENCES[i][1] for i in selected)
    assert erased_types == ["Int", "Str"]  # erased model: lawful
    assert run_selection(system, start, "031F") == ("REFUSAL",)  # real: refusal

    # Source-binding loss when readout erases sources: (0,1,F) and (1,1,F)
    # become indistinguishable in readout even though sources differ.
    vsystem, vstart = selection_system("values")
    assert run_selection(vsystem, vstart, "01F") == run_selection(vsystem, vstart, "11F")
    assert run_selection(system, start, "01F") != run_selection(system, start, "11F")

    print(f"C selection: {len(system.states)} reachable states; '03' -> REFUSAL "
          f"(invalid intermediate index); '0F' -> REFUSAL_UNLAWFUL (partial not promoted); "
          f"order and source visible in lawful readout; '00F' jointly unlawful; "
          f"distinguishing word initial vs after-'0' = '3' (refusal outcome); "
          f"erased-refusal model wrongly lawful on '031F'")
    print("C semantics that transfer (only under the encoding above): determinism, "
          "readout preservation under all selection sequences, distinguishing "
          "sequences, stable/coarsest marked partition, refusal as observable outcome.")
    print("C semantics that do NOT transfer automatically: ordered values (lost if "
          "readout is set-valued), source binding (lost if sources erased from "
          "readout -- shown above), partial selection (prefix is state, not a "
          "lawful response; refusal does not promote it), joint lawful-response "
          "constraints (checker knows them only because the finish readout encodes "
          "the joint predicate; per-step validity alone would promote '00F').")
    return {"case": "C", "states": len(system.states),
            "blocks": len(part), "refusal_witness": list(w)}


if __name__ == "__main__":
    case_a()
    case_b()
    case_c()
    print("transfer: all assertions passed")
