#!/usr/bin/env python3
"""Exact finite check: the two record_reading lifts. No program of the source rung writes the
demand tape, and the minimal programs of the next rung, counted by enablements, are 2 at
cost 3 (step0) and 16 at cost 5 (step1).

Setting (transcribed from the lift proposal of the source): three points 0, 1, 2 and three
operations in index order, op0 = (1, 2, 0) (cycle), op1 = (0, 0, 0) (constant), op2 =
(1, 2, 2) (climb), each read as a map point -> point. A program of rung w (w = 0, 1, 2) is a
table from keys to at most one operation, a key being the last w + 1 tape entries with the
active datum last; a key that reaches before the first entry repeats the earliest entry it
can reach. A run starts at the demand's first entry and makes at most len(demand) - 1 steps;
it stops at a key with no operation. A program WRITES the demand when its run tape equals it.
Move universe of rung w: every table, 4^(3^(w+1)) programs (64, 262144, 4^27).

Binding of the transcription. N, OPS, the two demands and the two answers are bound by a
SHA-256 digest of their canonical JSON ({"n", "ops", "steps": [{"id", "demand", "answer"}]},
keys sorted, answers as sorted [key, op] pairs, no spaces), the same digest that these fields
of proposals.json (setting.n, setting.ops, steps[].id, steps[].demand, steps[].answer) give.
The digest is the only check that pins each operation entry: op2 at point 2, for instance,
is used by neither demand, so a mis-transcribed op there would leave every count below
unchanged. A changed transcription is refused (R_DATA_DIGEST) before anything is run.

TASK: write the demand tape. COMPARISON CLASS: the pre-registered extension class
{rung0, rung1, rung2}, ordered by key width; the lift goes to the lowest rung with a
writer. COST MEASURE: the number of enabled keys (enablements) of the program; a lift also
adds one key width. All three are the source's choices, recorded as admissions.

What is recomputed:
 1. step0, demand (0, 1, 0, 0): all 64 rung0 programs are run; 0 write it. Independently, the
    dual witness positions (0, 2) have equal rung0 keys and different successors, which
    excludes every rung0 program without enumeration. All 262144 rung1 programs are run: the
    writers, their minimum enablement count 3 and the 2 programs attaining it.
 2. step1, demand (0, 1, 2, 0, 1, 0): all 262144 rung1 programs and all 64 rung0 programs are
    run; 0 write it. Dual witness positions (1, 4). Rung2 minima: every rung2 writer reads the
    keys of the demand's own run (5 distinct keys), so it enables at least 5; the 3^5 = 243
    programs enabling exactly those keys (one of the 3 operations on each) are run, and 16
    write the demand.
 3. The source's answers (the rung1 table of step0 and the rung2 table of step1) are replayed:
    each writes its demand and has cost 3 and 5, and the new entry (offset 1, offset 2)
    separates the dual-witness pair.
 4. Preservation: every rung0 program from every start (192 programs by start) writes the
    same tape as its lift to rung1 (the table that ignores the older entry), and every rung1
    program from every start (786432) the same tape as its lift to rung2, with fuel 3 and 5.
    These counts are structural: a lift that ignores the older entry reads the same
    operation at every step, so the equality holds for any operations whatever, and the
    counts equal 3 * 64 and 3 * 262144 by construction. They test the lift and key
    machinery, not the transcribed setting.
 5. Restriction to the diagonal keys (a, a) recovers each of the 64 rung0 programs from its
    lift. This down map is chosen here; the carrier's own "forget" map is not at the pin, so
    no licensing or non-descent verdict of the source is reproduced.

Refusal controls (each must be refused with its code): op2 transcribed as (1, 2, 1) instead
of (1, 2, 2) (R_DATA_DIGEST); an operation value outside the points (R_SETTING); key width 0 (R_KEY_WIDTH); a demand entry outside the points (R_DEMAND); the
step0 answer with key (0, 1) changed to op0 (R_ANSWER_MISMATCH); the step0 answer with one
extra unused key enabled, claimed minimal (R_NOT_MINIMAL); a dual witness pair (0, 1) that
does not collide (R_DUAL_WITNESS).

Sources (repo@pin:path):
 - PFP@8050c66900899771766f33e8f5fdd200b7dd9120:pfp/infrastructure/tower_evidence/level_engine/v1/bindings/generated/lifts/record_reading.json
   (certificates[0], certificates[1]: 0 of 64, 0 of 262144, 2 tied minima of cost 3, 16 of
   cost 5, 192 and 786432 programs by start);
 - PFP@8050c66900899771766f33e8f5fdd200b7dd9120:pfp/infrastructure/tower_evidence/level_engine/v1/lifts/record_reading/proposals.json
   (setting, demands, answers, dual witnesses; the digest above);
 - PFP@8050c66900899771766f33e8f5fdd200b7dd9120:pfp/infrastructure/tower_evidence/level_engine/v1/lifts/record_reading/CLASS.json
   (class, key padding, run rule);
 - PFP@8050c66900899771766f33e8f5fdd200b7dd9120:pfp/infrastructure/tower_evidence/level_engine/v1/tests/test_ladder.py
   (key_at examples). The engine modules that the source tests import
(engine.ladder, engine.ladder_cert) are not in the pin, so the program model is reconstructed
from these files; the carrier tree research/record_reading of 19L57G1 at
77ad2a7839aff8c9ec9b0204a5e9d6927fe8ae38 is not available here.

A pass shows: the counts 0/64, 0/262144, 2 at cost 3, 16 at cost 5, 192 and 786432 for this
setting, this demand, this class and this cost measure, and every refusal. A pass does not
show: anything about other settings or demands, any depth beyond rung2, the licensing audit
of the source (its computed depth 0), or any reading of history mechanisms beyond OWE-04's
M3 option, to which this is attached as a finite instance.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"
N = 3
OPS = ((1, 2, 0), (0, 0, 0), (1, 2, 2))
DEMAND0 = (0, 1, 0, 0)
DEMAND1 = (0, 1, 2, 0, 1, 0)
# Source answers: key (oldest first, active last) -> operation index.
ANSWER0 = {(0, 0): 0, (0, 1): 1, (1, 0): 1}
ANSWER1 = {(0, 0, 0): 0, (0, 0, 1): 0, (0, 1, 2): 0, (1, 2, 0): 0, (2, 0, 1): 1}
DUAL0 = (0, 2)
DUAL1 = (1, 4)
# SHA-256 of the canonical JSON of setting.n, setting.ops and steps[].{id, demand, answer} of
# lifts/record_reading/proposals.json at the PFP pin (see transcription()).
DATA_SHA256 = "48181ec0a2e8f463ff9c14745c53c91258a9e32bcea681056cf96e18d95f7138"


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


def transcription(n=N, ops=OPS, demands=(DEMAND0, DEMAND1), answers=(ANSWER0, ANSWER1)):
    return {"n": n, "ops": [list(op) for op in ops],
            "steps": [{"id": "step%d" % i, "demand": list(d),
                       "answer": sorted([list(k), v] for k, v in a.items())}
                      for i, (d, a) in enumerate(zip(demands, answers))]}


def data_digest(data) -> str:
    canon = json.dumps(data, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


def admit_transcription(data):
    require(data_digest(data) == DATA_SHA256, "R_DATA_DIGEST")
    return True


def admit_setting(n, ops):
    require(isinstance(n, int) and n >= 1 and len(ops) >= 1, "R_SETTING")
    for op in ops:
        require(len(op) == n and all(isinstance(x, int) and 0 <= x < n for x in op), "R_SETTING")
    return n, tuple(tuple(op) for op in ops)


def admit_demand(n, demand):
    require(len(demand) >= 1 and all(isinstance(x, int) and 0 <= x < n for x in demand), "R_DEMAND")
    return tuple(demand)


def key_at(tape, i, width):
    """Key of rung width - 1: the last `width` entries up to i, padded with the earliest."""
    require(width >= 1, "R_KEY_WIDTH")
    return tuple(tape[max(0, j)] for j in range(i - width + 1, i + 1))


def run(table, width, ops, start, fuel):
    """table: dict key -> op index (missing key: no operation)."""
    tape = [start]
    for _ in range(fuel):
        op = table.get(key_at(tape, len(tape) - 1, width))
        if op is None:
            break
        tape.append(ops[op][tape[-1]])
    return tuple(tape)


# ------------------------------------------------------------------ fast enumeration
# A program of key width w is a tuple over the N^w keys in lexicographic order, entry 0 for
# "no operation" and k + 1 for operation k.
def key_index(key):
    out = 0
    for x in key:
        out = N * out + x
    return out


def run_coded(code, width, ops, start, fuel):
    tape = [start]
    for _ in range(fuel):
        i = len(tape) - 1
        idx = 0
        for j in range(i - width + 1, i + 1):
            idx = N * idx + tape[j if j > 0 else 0]
        c = code[idx]
        if c == 0:
            break
        tape.append(ops[c - 1][tape[-1]])
    return tuple(tape)


def decode(code, width):
    keys = list(itertools.product(range(N), repeat=width))
    return {k: c - 1 for k, c in zip(keys, code) if c}


def universe(width):
    return itertools.product(range(len(OPS) + 1), repeat=N ** width)


def writers(width, demand, ops=OPS):
    """(programs run, writer count, minimum enablements, programs at the minimum)."""
    total = count = 0
    best, at_best = None, 0
    fuel = len(demand) - 1
    for code in universe(width):
        total += 1
        if run_coded(code, width, ops, demand[0], fuel) == demand:
            count += 1
            e = sum(1 for c in code if c)
            if best is None or e < best:
                best, at_best = e, 1
            elif e == best:
                at_best += 1
    return total, count, best, at_best


def run_keys(demand, width):
    return [key_at(demand, i, width) for i in range(len(demand) - 1)]


def minima_on_run_keys(width, demand, ops=OPS):
    """Programs enabling exactly the distinct keys of the demand's run, and their writers."""
    keys = sorted(set(run_keys(demand, width)))
    found = []
    for choice in itertools.product(range(len(ops)), repeat=len(keys)):
        table = dict(zip(keys, choice))
        if run(table, width, ops, demand[0], len(demand) - 1) == demand:
            found.append(table)
    return len(keys), len(found), found


def dual_witness(demand, width, pair):
    i, j = pair
    require(0 <= i < j < len(demand) - 1, "R_DUAL_WITNESS", "positions")
    require(key_at(demand, i, width) == key_at(demand, j, width), "R_DUAL_WITNESS", "keys differ")
    require(demand[i + 1] != demand[j + 1], "R_DUAL_WITNESS", "same successor")
    return True


def check_answer(table, width, demand, claimed_cost, minimum):
    require(run(table, width, OPS, demand[0], len(demand) - 1) == demand, "R_ANSWER_MISMATCH")
    require(len(table) == claimed_cost == minimum, "R_NOT_MINIMAL",
            "cost %d, claimed %d, minimum %d" % (len(table), claimed_cost, minimum))
    return True


def preservation(width):
    """Every program of key width `width` from every start against its lift to width + 1."""
    fuel = len(DEMAND0) - 1 if width == 1 else len(DEMAND1) - 1
    lift_idx = [key_index(k[1:]) for k in itertools.product(range(N), repeat=width + 1)]
    checked = agree = 0
    for code in universe(width):
        lifted = [code[j] for j in lift_idx]
        for s in range(N):
            checked += 1
            if run_coded(code, width, OPS, s, fuel) == run_coded(lifted, width + 1, OPS, s, fuel):
                agree += 1
    return checked, agree


def rollback():
    lift_idx = [key_index(k[1:]) for k in itertools.product(range(N), repeat=2)]
    diag = [key_index((a, a)) for a in range(N)]
    ok = 0
    for code in universe(1):
        lifted = [code[j] for j in lift_idx]
        ok += tuple(lifted[d] for d in diag) == code
    return ok


# ------------------------------------------------------------------ computation
def compute():
    admit_transcription(transcription())
    admit_setting(N, OPS)
    d0, d1 = admit_demand(N, DEMAND0), admit_demand(N, DEMAND1)
    s0_r0 = writers(1, d0)
    s0_r1 = writers(2, d0)
    s1_r0 = writers(1, d1)
    s1_r1 = writers(2, d1)
    k1, n1, _ = minima_on_run_keys(3, d1)
    k0, n0, _ = minima_on_run_keys(2, d0)
    pres0 = preservation(1)
    pres1 = preservation(2)
    return {
        "step0": {"rung0_programs": s0_r0[0], "rung0_writers": s0_r0[1],
                  "dual_witness": dual_witness(d0, 1, DUAL0),
                  "new_entry_separates": key_at(d0, DUAL0[0], 2) != key_at(d0, DUAL0[1], 2),
                  "rung1_programs": s0_r1[0], "rung1_writers": s0_r1[1],
                  "min_cost": s0_r1[2], "tied_minima": s0_r1[3],
                  "run_key_minima": [k0, n0],
                  "answer_ok": check_answer(ANSWER0, 2, d0, 3, s0_r1[2])},
        "step1": {"rung0_writers": s1_r0[1], "rung1_programs": s1_r1[0],
                  "rung1_writers": s1_r1[1], "dual_witness": dual_witness(d1, 2, DUAL1),
                  "new_entry_separates": key_at(d1, DUAL1[0], 3) != key_at(d1, DUAL1[1], 3),
                  "run_keys": k1, "min_cost": k1, "tied_minima": n1,
                  "answer_ok": check_answer(ANSWER1, 3, d1, 5, k1)},
        "preserved": {"rung0_by_start": list(pres0), "rung1_by_start": list(pres1)},
        "rollback_identity": rollback(),
    }


def refusal_controls():
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    changed_ops = (OPS[0], OPS[1], (1, 2, 1))
    attempt("op2_changed_transcription", "R_DATA_DIGEST",
            lambda: admit_transcription(transcription(ops=changed_ops)))
    attempt("op_out_of_range", "R_SETTING", lambda: admit_setting(3, [(1, 2, 3)]))
    attempt("key_width_zero", "R_KEY_WIDTH", lambda: key_at([0], 0, 0))
    attempt("demand_out_of_range", "R_DEMAND", lambda: admit_demand(3, [0, 3]))
    bad = dict(ANSWER0)
    bad[(0, 1)] = 0
    attempt("answer_changed_op", "R_ANSWER_MISMATCH", lambda: check_answer(bad, 2, DEMAND0, 3, 3))
    extra = dict(ANSWER0)
    extra[(2, 2)] = 1
    attempt("answer_extra_key_claimed_minimal", "R_NOT_MINIMAL",
            lambda: check_answer(extra, 2, DEMAND0, 3, 3))
    attempt("dual_witness_no_collision", "R_DUAL_WITNESS", lambda: dual_witness(DEMAND0, 1, (0, 1)))
    attempt("source_answer_accepted", None, lambda: check_answer(ANSWER0, 2, DEMAND0, 3, 3))
    return rows


EXPECTED = {
    "step0": {"rung0_programs": 64, "rung0_writers": 0, "dual_witness": True,
              "new_entry_separates": True, "rung1_programs": 262144, "rung1_writers": 8192,
              "min_cost": 3, "tied_minima": 2, "run_key_minima": [3, 2], "answer_ok": True},
    "step1": {"rung0_writers": 0, "rung1_programs": 262144, "rung1_writers": 0,
              "dual_witness": True, "new_entry_separates": True, "run_keys": 5, "min_cost": 5,
              "tied_minima": 16, "answer_ok": True},
    "preserved": {"rung0_by_start": [192, 192], "rung1_by_start": [786432, 786432]},
    "rollback_identity": 64,
    "refusals_refused": 7,
}


def run_checks(expected=EXPECTED, computed=None):
    try:
        got = computed if computed is not None else compute()
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    got = json.loads(json.dumps(got))
    mism = []
    for k, e in expected.items():
        if k != "refusals_refused" and got.get(k) != e:
            mism.append({"count": k, "got": got.get(k), "expected": e})
    rows = refusal_controls()
    refused = 0
    for name, code, raised in rows:
        if raised != code:
            mism.append({"count": "refusal:" + name, "got": raised, "expected": code})
        elif code is not None:
            refused += 1
    if refused != expected["refusals_refused"]:
        mism.append({"count": "refusals_refused", "got": refused, "expected": expected["refusals_refused"]})
    got["refusals"] = [{"name": n, "expected": c, "raised": r} for n, c, r in rows]
    return {"ok": not mism, "mismatches": mism, "label": LABEL, "source": SOURCE, "results": got}


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
