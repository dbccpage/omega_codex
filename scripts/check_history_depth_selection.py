#!/usr/bin/env python3
"""Finite computation: selection burden over a record-reading law class, the second
(host) readout, and the history-depth census on a two-point setting.

What is computed, and on which objects.
- Setting A: three data {0,1,2} and three operations given by value tables
  (1,2,0), (0,0,0), (1,2,2). A RECORD LAW is a table over the 9 cells (previous, active):
  each cell holds "no operation" or one of the 3 operations, so there are 4^9 = 262144
  laws. A run from a start datum keeps a tape; at each step the law is read at the cell
  (entry before the last on the tape, active datum), the start being its own predecessor;
  no operation halts the run; the run stops after the fuel (8 firings).
- SEEN RUN: the tape [0, 1, 2, 0] read from start 0 at scale 3 (the legacy protocol
  declares it as the run of the law that fires operation 0 everywhere). SURVIVORS are the
  laws whose own run replays it. The declared inputs are the pool of pairs
  (start in 0..2, scale in 1..8): 24 inputs; the readout of an input is the tape prefix
  of length scale + 1 of the run from that start. Survivors are separated by the declared
  inputs only; the residual classes are the classes of the partition by all 24 inputs.
- SELECTION BURDEN (task, comparison class, cost measure). Task: choose declared inputs
  so that the partition of the survivors by those inputs equals, in number of classes,
  the partition by the whole pool (that is, the inputs single out the survivor's residual
  class as finely as the whole pool does; it is not a task of singling out one law, and
  the residual classes are not singletons). Comparison class: subsets of the 24-input
  pool. Cost measure: the number of inputs in the subset. The minimum over that class is
  found by examining every subset of size 0, 1, 2 and 3 (path A, over one representative
  per residual class) and, independently, every subset of size at most 2 over all
  survivors together with the size-3 witness (path B).
- SECOND READOUT: the run reported with the index of the operation fired beside each
  entry. This is a HOST READOUT (the interpreter reports the index; the process does not
  write it). It is computed twice: as the partition by annotated runs (path A) and as the
  tape partition refined by the cell values at the cells a run reads (path B); the number
  of disagreements between the two partitions is reported.
- MEMORYLESS COMPARISON: the 4^3 = 64 laws that read the active datum only, the 8
  survivors of the same seen run, and the number of residual classes (1).
- Setting B (depth census): two data, operations (1,0) and (0,1), fuel 6. Depth 0 reads
  the active datum, depth 1 the pair (previous, active), depth 2 the triple (before, previous, active); a short tape
  is padded on the left with its first entry. All programs (each key holds no operation or
  one operation) are run from both starts, 3^2 + 3^4 + 3^8 = 6651 programs. Reported:
  tapes realised per depth, tapes that break the ceiling "functional in d entries" of the
  depth below, tapes the lower depth does not realise, and the short halting runs among
  them.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/record_reading/selection.py, research/record_reading/depth.py,
research/record_reading/evidence/record.json, research/record_reading/tests/test_depth.py.
The code here is written anew from what those files compute.

Bound: setting A with 4^9 = 262144 record laws (all enumerated, none sampled), starts 0..2,
scales 1..8, fuel 8, subsets of the 24-input pool of size at most 3; setting B with 2 data,
2 operations, fuel 6, depths 0, 1, 2 (6651 programs). The survivor count is also
cross-checked against a factorised count (cells fixed by the seen run times free cells).

Cost measure: laws and programs enumerated, 262144 + 64 + 6651 = 268859 (reported as
`cost`). It is not a bound on work: runs, partitions and the 2325 subsets examined in path
A (reported as `subsets_examined_path_a`) come on top.

A pass shows: at the stated bound, the recomputed counts equal EXPECTED (which equal the
legacy receipt numbers, see below); no subset of size 1 or 2 of the declared pool
separates the survivors as finely as the pool, a subset of size 3 does and is re-verified
by re-running every survivor; the fixed negative cases are refused.

A pass does not show: anything beyond the stated setting, class, pool, fuel and depths; it
does not show a minimum over other input pools, other settings, other readouts or other
fuels; it does not show that depth d+1 realises more than depth d at larger carriers or
for depths above 2; it does not make the second readout a field the process writes.

Omega Lean module: no merged module was found that defines these objects (laws on a record
class, replay of a seen run, declared inputs, windowed tape functionality). Searches are
listed in the hunk file; the counts here instantiate no Omega theorem.

AuthorityEffect: None; finite integer check. Arithmetic is integers only.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter

LABEL = "FINITE_COMPUTATION"

# ---- setting A ----
OPS_A = ((1, 2, 0), (0, 0, 0), (1, 2, 2))
N_A = 3
FUEL_A = 8
STARTS = (0, 1, 2)
SCALES = tuple(range(1, 9))
POOL = tuple((s, c) for s in STARTS for c in SCALES)
SEEN = (0, 1, 2, 0)  # start 0, scale 3
NONE = -1

# ---- setting B ----
OPS_B = ((1, 0), (0, 1))
N_B = 2
FUEL_B = 6

BOUND = ("4^9=262144 record laws on 3 data, 3 operations, fuel 8, pool of 24 inputs (starts 0..2 x "
         "scales 1..8), subsets of size <= 3; ladder on 2 data, 2 operations, fuel 6, depths 0..2")

EXPECTED = {
    "record_laws": 262144,
    "record_survivors": 32768,
    "record_survivors_factorised": 32768,
    "residual_classes": 45,
    "largest_residual_class": 4096,
    "class_of_seen_law": 4096,
    "min_burden_record": 3,
    "subsets_succeeding_size_0": 0,
    "subsets_succeeding_size_1": 0,
    "subsets_succeeding_size_2": 0,
    "subsets_succeeding_size_3": 280,
    "legacy_witness_succeeds": 1,
    "host_readout_classes": 896,
    "host_readout_largest_class": 64,
    "host_readout_path_disagreements": 0,
    "memoryless_laws": 64,
    "memoryless_survivors": 8,
    "memoryless_classes": 1,
    "memoryless_host_readout_classes": 8,
    "memoryless_min_burden": 0,
    "pathAB_subset_disagreements": 0,
    "depth0_tapes": 10,
    "depth1_tapes": 22,
    "depth2_tapes": 70,
    "depth1_breaking_lower_ceiling": 8,
    "depth2_breaking_lower_ceiling": 38,
    "depth1_not_realised_by_lower": 12,
    "depth2_not_realised_by_lower": 48,
    "depth1_short_halting_extras": 4,
    "depth2_short_halting_extras": 10,
    "ceiling_violations": 0,
    "breaking_realised_below": 0,
    "functional_criteria_disagreements": 0,
    "negative_refusals": 4,
    "cost": 268859,
}


# ------------------------------------------------------------------ setting A

def run_law(law, start, steps):
    """Tape of a record law (9 cells, index prev*3+x) after at most `steps` firings."""
    tape = [start]
    x = start
    for _ in range(steps):
        prev = tape[-2] if len(tape) >= 2 else x
        k = law[prev * N_A + x]
        if k == NONE:
            break
        x = OPS_A[k][x]
        tape.append(x)
    return tuple(tape)


def run_annotated(law, start, steps):
    """Tape plus the operation index fired at each step (HOST READOUT: the interpreter
    reports the index; the process writes only the tape)."""
    tape = [start]
    fired = []
    x = start
    for _ in range(steps):
        prev = tape[-2] if len(tape) >= 2 else x
        k = law[prev * N_A + x]
        if k == NONE:
            break
        x = OPS_A[k][x]
        tape.append(x)
        fired.append(k)
    return tuple(tape), tuple(fired)


def replays(law):
    """The replay check: the law's own run from start 0 at scale 3 reads the seen tape."""
    return run_law(law, 0, 3) == SEEN


def all_laws():
    return itertools.product((NONE, 0, 1, 2), repeat=9)


def memoryless_laws():
    for m in itertools.product((NONE, 0, 1, 2), repeat=3):
        yield tuple(m[x] for _p in range(3) for x in range(3))


def survivors_of(laws):
    return [law for law in laws if replays(law)]


def factorised_survivor_count():
    """Cells read by the seen run each admit the operations carrying the datum on; the
    other cells are free. Valid because the three cells read are distinct."""
    cells = []
    count = 1
    tape = SEEN
    for i in range(len(tape) - 1):
        prev = tape[i - 1] if i >= 1 else tape[i]
        cells.append((prev, tape[i]))
        count *= sum(1 for k in range(len(OPS_A)) if OPS_A[k][tape[i]] == tape[i + 1])
    if len(set(cells)) != len(cells):
        raise ValueError("cells read by the seen run repeat: factorisation not valid")
    return count * 4 ** (N_A * N_A - len(cells))


def signature(law):
    return tuple(run_law(law, s, 8) for s in STARTS)


def readout(sig, inp):
    s, c = inp
    return sig[s][: c + 1]


def partition_count_and_sizes(sigs, inputs):
    keys = Counter(tuple(readout(sg, i) for i in inputs) for sg in sigs)
    return len(keys), keys


def input_ids(sigs):
    """Per input, a list of small integer ids of the readout of each survivor."""
    out = {}
    for inp in POOL:
        table = {}
        out[inp] = [table.setdefault(readout(sg, inp), len(table)) for sg in sigs]
    return out


def min_burden_path_a(sigs, target):
    """Every subset of size 0..3 of the pool, evaluated over one representative per
    residual class. Returns (successes_by_size, examined, class counts per subset)."""
    reps = {}
    for sg in sigs:
        reps.setdefault(tuple(readout(sg, i) for i in POOL), sg)
    reps = list(reps.values())
    succ = {}
    counts = {}
    examined = 0
    first = None
    for size in range(4):
        n = 0
        for sub in itertools.combinations(POOL, size):
            examined += 1
            c = len({tuple(readout(sg, i) for i in sub) for sg in reps})
            counts[sub] = c
            if c == target:
                n += 1
                if first is None:
                    first = sub
        succ[size] = n
    return succ, examined, counts, first


def min_burden_path_b(sigs, target, ids):
    """Every subset of size <= 2 over ALL survivors (integer ids), no representatives."""
    counts = {}
    for size in range(3):
        for sub in itertools.combinations(POOL, size):
            cols = [ids[i] for i in sub]
            counts[sub] = len(set(zip(*cols))) if cols else 1
    return counts


def verify_separation_by_rerunning(survivor_laws, inputs, target):
    """Independent witness check: rerun every survivor at each chosen (start, scale)
    instead of reading prefixes of stored finest runs."""
    keys = set()
    for law in survivor_laws:
        keys.add(tuple(run_law(law, s, c) for s, c in inputs))
    return len(keys) == target


def reached_cells(tapes):
    out = set()
    for tape in tapes:
        for i in range(len(tape)):
            if i + 1 < len(tape) or len(tape) - 1 < 8:
                out.add(((tape[i - 1] if i >= 1 else tape[i]), tape[i]))
    return sorted(out)


def host_readout_partitions(survivor_laws):
    """Return (partition by annotated runs, partition by tapes refined by cell values at
    the cells the runs read), each as a frozenset of frozensets of survivor indices."""
    a = {}
    b = {}
    for idx, law in enumerate(survivor_laws):
        ann = tuple(run_annotated(law, s, 8) for s in STARTS)
        a.setdefault(ann, []).append(idx)
    tape_classes = {}
    for idx, law in enumerate(survivor_laws):
        tapes = tuple(run_law(law, s, 8) for s in STARTS)
        tape_classes.setdefault(tapes, []).append(idx)
    for tapes, members in tape_classes.items():
        cells = reached_cells(tapes)
        for idx in members:
            law = survivor_laws[idx]
            b.setdefault((tapes, tuple(law[p * N_A + x] for p, x in cells)), []).append(idx)
    return (frozenset(frozenset(v) for v in a.values()),
            frozenset(frozenset(v) for v in b.values()))


# ------------------------------------------------------------------ setting B

def run_depth_program(table, depth, start, fuel):
    """table: dict key-tuple (length depth+1) -> operation. Short tapes are padded on the
    left with their first entry."""
    tape = [start]
    for _ in range(fuel):
        window = ([tape[0]] * depth + tape)[-(depth + 1):]
        k = table.get(tuple(window))
        if k is None:
            break
        tape.append(OPS_B[k][tape[-1]])
    return tuple(tape)


def realised_tapes(depth):
    keys = list(itertools.product(range(N_B), repeat=depth + 1))
    tapes = set()
    programs = 0
    for vals in itertools.product((None, 0, 1), repeat=len(keys)):
        table = {k: v for k, v in zip(keys, vals) if v is not None}
        programs += 1
        for s in range(N_B):
            tapes.add(run_depth_program(table, depth, s, FUEL_B))
    return tapes, programs


def functional_dict(k, tape):
    """Functional in k entries: equal k-windows have equal successors (dictionary form)."""
    seen = {}
    for i in range(len(tape) - k):
        key = tape[i:i + k]
        if seen.setdefault(key, tape[i + k]) != tape[i + k]:
            return False
    return True


def functional_pairwise(k, tape):
    """Same criterion stated on pairs of positions (no dictionary)."""
    last = len(tape) - k
    for i in range(last):
        for j in range(i + 1, last):
            if tape[i:i + k] == tape[j:j + k] and tape[i + k] != tape[j + k]:
                return False
    return True


# ------------------------------------------------------------------ checks

def run_checks(expected=EXPECTED):
    res = {}
    # --- selection, record class
    laws = list(all_laws())
    res["record_laws"] = len(laws)
    surv = survivors_of(laws)
    res["record_survivors"] = len(surv)
    res["record_survivors_factorised"] = factorised_survivor_count()
    sigs = [signature(law) for law in surv]
    target, sizes = partition_count_and_sizes(sigs, POOL)
    res["residual_classes"] = target
    res["largest_residual_class"] = max(sizes.values())
    forever = (0,) * 9
    key = tuple(readout(signature(forever), i) for i in POOL)
    res["class_of_seen_law"] = sizes[key]

    succ, examined, counts_a, first = min_burden_path_a(sigs, target)
    for size in range(4):
        res[f"subsets_succeeding_size_{size}"] = succ[size]
    least = min((s for s in range(4) if succ[s] > 0), default=None)
    res["min_burden_record"] = least
    legacy_witness = ((0, 4), (1, 2), (2, 1))
    res["legacy_witness_succeeds"] = int(verify_separation_by_rerunning(surv, legacy_witness, target))
    res["witness_found"] = [list(i) for i in first] if first else None
    res["witness_reverified"] = bool(first) and verify_separation_by_rerunning(surv, first, target)
    res["subsets_examined_path_a"] = examined

    ids = input_ids(sigs)
    counts_b = min_burden_path_b(sigs, target, ids)
    res["pathAB_subset_disagreements"] = sum(1 for s, c in counts_b.items() if counts_a[s] != c)

    # --- host readout
    a, b = host_readout_partitions(surv)
    res["host_readout_classes"] = len(a)
    res["host_readout_largest_class"] = max(len(c) for c in a)
    res["host_readout_path_disagreements"] = len(a ^ b)
    res["host_readout_note"] = "HOST READOUT: the fired index is reported by the interpreter, not written by the process"

    # --- memoryless comparison
    mlaws = list(memoryless_laws())
    msurv = survivors_of(mlaws)
    msigs = [signature(law) for law in msurv]
    mtarget, _ = partition_count_and_sizes(msigs, POOL)
    ma, _mb = host_readout_partitions(msurv)
    msucc, _e, _c, _f = min_burden_path_a(msigs, mtarget)
    res["memoryless_laws"] = len(set(mlaws))
    res["memoryless_survivors"] = len(msurv)
    res["memoryless_classes"] = mtarget
    res["memoryless_host_readout_classes"] = len(ma)
    res["memoryless_min_burden"] = min(s for s in range(4) if msucc[s] > 0)

    # --- depth census
    realised = []
    programs = []
    for d in range(3):
        t, p = realised_tapes(d)
        realised.append(t)
        programs.append(p)
    for d in range(3):
        res[f"depth{d}_tapes"] = len(realised[d])
    violations = 0
    for d in range(3):
        violations += sum(1 for t in realised[d] if not functional_dict(d + 1, t))
    res["ceiling_violations"] = violations
    breaking_realised_below = 0
    for d in (1, 2):
        breaking = {t for t in realised[d] if not functional_dict(d, t)}
        beyond = realised[d] - realised[d - 1]
        res[f"depth{d}_breaking_lower_ceiling"] = len(breaking)
        res[f"depth{d}_not_realised_by_lower"] = len(beyond)
        extras = beyond - breaking
        res[f"depth{d}_short_halting_extras"] = len(extras)
        breaking_realised_below += len(breaking & realised[d - 1])
        if not (breaking <= beyond and all(len(t) < FUEL_B + 1 and functional_dict(d, t) for t in extras)):
            res[f"depth{d}_extras_note"] = "extras are not all short and functional: unexpected"
    res["breaking_realised_below"] = breaking_realised_below
    dis = 0
    for length in range(1, FUEL_B + 2):
        for t in itertools.product(range(N_B), repeat=length):
            for k in (1, 2, 3):
                if functional_dict(k, t) != functional_pairwise(k, t):
                    dis += 1
    res["functional_criteria_disagreements"] = dis
    res["programs_per_depth"] = programs

    # --- negative cases (each is an explicit comparison; a missed refusal changes the count)
    refusals = 0
    outside = (1,) * 9  # fires operation 1 everywhere: reads [0, 0, 0, 0]
    if not replays(outside) and outside not in set(surv):
        refusals += 1
    claimed2 = ((0, 4), (1, 2))
    if not verify_separation_by_rerunning(surv, claimed2, target) and succ[2] == 0:
        refusals += 1
    corrupted = ((0, 4), (1, 2), (1, 1))
    if not verify_separation_by_rerunning(surv, corrupted, target):
        refusals += 1
    tape = (0, 1, 1, 0)
    if tape not in realised[0] and not functional_dict(1, tape) and tape in realised[1]:
        refusals += 1
    res["negative_refusals"] = refusals
    res["negative_instances"] = {
        "law_outside_survivors": list(outside),
        "claimed_size2_input_set": [list(i) for i in claimed2],
        "corrupted_size3_witness": [list(i) for i in corrupted],
        "tape_claimed_at_depth0_needing_depth1": list(tape),
    }

    res["cost"] = len(laws) + len(mlaws) + sum(programs)
    res["label"] = LABEL
    res["bound"] = BOUND
    mism = []
    for k, v in expected.items():
        if k in res and res[k] != v:
            mism.append({"count": k, "expected": v, "got": res[k]})
        elif k not in res:
            mism.append({"count": k, "expected": v, "got": "missing"})
    res["mismatches"] = mism
    res["ok"] = not mism and res["witness_reverified"]
    return res


def main(argv=None):
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
