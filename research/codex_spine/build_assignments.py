#!/usr/bin/env python3
"""One-off: first sort of every DAG node onto the Codex spine (2026-11-12).

Writes dag/codex_spine.json. The sort was made by reading node titles, layer and bucket,
not by reviewing each theorem. After this run, edit dag/codex_spine.json directly and run
scripts/generate_codex_spine.py; this file is kept as the record of how the first sort was
produced. Usage: python3 research/codex_spine/build_assignments.py <repo root>
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()


def ids(spec):
    """'DER-1..4 DER-9 TFQ-0537' -> list of ids, keeping zero padding of the first bound."""
    out = []
    for tok in spec.split():
        m = re.fullmatch(r"([A-Z]+)-(\d+)\.\.(\d+)", tok)
        if not m:
            out.append(tok)
            continue
        pre, a, b = m.group(1), m.group(2), int(m.group(3))
        for k in range(int(a), b + 1):
            out.append(f"{pre}-{str(k).zfill(len(a))}")
    return out


GROUPS = {
    "R1": """OWE-01 OWE-02 OWE-05 DER-01 DER-03 DER-45 DER-86 DER-87 DER-102 DER-331 DER-333
             DER-335 TFQ-0320 TFQ-0453 TFQ-0537 TFQ-0630""",
    "R2": """OWE-03 OWE-44 OWE-45 OWE-110 DER-02 DER-04 DER-05 DER-06 DER-21 DER-46 DER-90
             DER-103 DER-104 DER-112 DER-124 DER-138 DER-140 DER-166 DER-183 DER-330 OWE-20 TFQ-0321 TFQ-0452
             TFQ-0536 TFQ-0538 TFQ-0627 TFQ-0631 TFQ-0691 TFQ-0700 TFQ-0702""",
    "R3": """OWE-04 OWE-06 OWE-07 OWE-13 OWE-26 OWE-34..36 OWE-38 OWE-40..42 DER-08..10 DER-18
             DER-23 DER-24 DER-29 DER-31 DER-32 DER-34..36 DER-60 DER-93 DER-95 DER-96 DER-126
             DER-127 DER-129 DER-134 DER-136 DER-137 DER-139 DER-145..147 DER-149 DER-156
             DER-165 DER-168 DER-172 DER-208 DER-250 DER-251 TFQ-0449 TFQ-0451 TFQ-0539
             TFQ-0541 TFQ-0550 TFQ-0551 TFQ-0574 TFQ-0594 TFQ-0634 TFQ-0648 TFQ-0650 TFQ-0652
             TFQ-0654 TFQ-0668 TFQ-0669 TFQ-0689 TFQ-0693 TFQ-0696 TFQ-0697""",
    "R4": """OWE-14..19 OWE-43 OWE-59 OWE-116 DER-07 DER-11 DER-26 DER-52 DER-69 DER-70
             DER-76..85 DER-88 DER-97..101 DER-109..111 DER-117 DER-119 DER-122 DER-125 DER-144
             DER-148 DER-151..154 DER-157 DER-160 DER-167 DER-171 DER-184 DER-185 DER-209
             DER-213 DER-219 DER-252 DER-336 TFQ-0381 TFQ-0629 TFQ-0552 TFQ-0553 TFQ-0646""",
    "R5": """OWE-10 OWE-47..49 DER-37 DER-39..41 DER-44 DER-59 DER-66 DER-67 DER-89 DER-118
             DER-158 DER-163 DER-174..177 TFQ-0322..0324 TFQ-0556 TFQ-0571 TFQ-0573 TFQ-0575
             TFQ-0597 TFQ-0628 TFQ-0635..0638 TFQ-0642..0645 TFQ-0655..0658 TFQ-0662..0664
             TFQ-0666 TFQ-0677 TFQ-0701""",
    "R6": """OWE-08 OWE-23 OWE-28..33 OWE-39 OWE-111..115 DER-12 DER-15 DER-22 DER-25 DER-28
             DER-42 DER-43 DER-57 DER-64 DER-105 DER-106 DER-121 DER-128 DER-130..133 DER-135
             DER-141 DER-162 DER-169 DER-170 DER-173 DER-195 DER-197 DER-198 DER-206 DER-256
             DER-332 TFQ-0540 TFQ-0568 TFQ-0572 TFQ-0588 TFQ-0593 TFQ-0601 TFQ-0633 TFQ-0639..0641
             TFQ-0660 TFQ-0678 TFQ-0699""",
    "R7": """IMG-10 OWE-51..57 OWE-62 OWE-63 OWE-21 OWE-22 OWE-24 OWE-25 OWE-27 DER-16 DER-17
             DER-68 DER-92 DER-108 DER-142 DER-143 DER-182 DER-186..188 DER-191..193 DER-210
             DER-211 TFQ-0591 TFQ-0647""",
    "B-GEO": """IMG-01 OWE-09 OWE-37 OWE-58 DER-13 DER-14 DER-27 DER-30 DER-38 DER-47..51
             DER-53..55 DER-71 DER-91 DER-114 DER-115 DER-120 DER-150 DER-155 DER-159 DER-161
             DER-178 DER-199 DER-202..204 DER-212 DER-214..218 DER-253..255 TFQ-0003 TFQ-0326
             TFQ-0353 TFQ-0357 TFQ-0516 TFQ-0520 TFQ-0542..0549 TFQ-0558 TFQ-0581 TFQ-0600
             TFQ-0602..0604 TFQ-0607 TFQ-0614 TFQ-0632 TFQ-0659 TFQ-0665 TFQ-0667 TFQ-0671..0673
             TFQ-0685 TFQ-0692""",
    "B-PHYS": """IMG-02..09 OWE-46 OWE-60 OWE-61 DER-61..63 DER-65 DER-94 DER-107 DER-113
             DER-116 DER-164 DER-200 DER-201 DER-205 DER-257..263 TFQ-0293 TFQ-0579 TFQ-0580
             TFQ-0585 TFQ-0586 TFQ-0595 TFQ-0596 TFQ-0605 TFQ-0606 TFQ-0608..0613
             TFQ-0615..0625 TFQ-0649 TFQ-0651 TFQ-0661 TFQ-0670 TFQ-0675 TFQ-0676
             TFQ-0679..0683 TFQ-0686..0688 TFQ-0690 TFQ-0694 TFQ-0695 TFQ-1026 TFQ-1027""",
    "B-GOV": """DER-123 DER-189 DER-190 TFQ-0570 TFQ-0589 TFQ-0590 TFQ-0592 TFQ-0626 TFQ-0653
             TFQ-0684""",
    "B-AUDIT": """OWE-12 DER-19 DER-20 DER-33 DER-56 DER-58 DER-72..75 TFQ-0319 TFQ-0325
             TFQ-0391 TFQ-0454 TFQ-0554 TFQ-0555 TFQ-0557 TFQ-0566 TFQ-0567""",
    "B-EXT": """OWE-50 DER-179..181 DER-194 DER-207 TFQ-0674 TFQ-0698""",
}

RUNGS = [
    {"key": "R1", "name": "Floor",
     "about": "One occurrence with unglued ends; the host, the pointing and the asserted pair.",
     "exit_test": "The beginning is stated as one object with a bill of what was supplied, and no smaller bill is known.",
     "status": "MET_WITH_BORROWED_TWO",
     "forced": "Given the supplied pair: the least relation on it, a != b, initiality of the oriented two-point object, and which of 32 classes of maps keep it initial (DER-102, DER-331, DER-333, DER-335).",
     "admitted": "The host logic (OWE-01) and the off-diagonal mark (OWE-02). Two-ness comes from the host's false != true and is not derived.",
     "missing": "A derivation of two-ness or a recorded proof that none exists in this setting; the pointing as data extracted from a single edge."},
    {"key": "R2", "name": "Distinction",
     "about": "Apartness, sameness, the both-ways pair, the bit, and the logic that follows.",
     "exit_test": "Boolean logic recovered from the difference, with the price of excluded middle stated.",
     "status": "PARTLY_MET",
     "forced": "The nine readings and their implication matrix (DER-103), apartness schema prices (DER-90), Boole from the two-slot carrier with NAND completeness (DER-183), exactly two characters of the exchange (DER-330).",
     "admitted": "The symmetry extension S2 inside OWE-03; excluded middle wherever a located reading is used.",
     "missing": "The four OPEN cells into the located reading (OWE-44); they are priced (Boolean comprehension) on a research page but not on the DAG."},
    {"key": "R3", "name": "Succession",
     "about": "Composition, cancellation, the swap, histories, retention and counting.",
     "exit_test": "Counting and the naturals recovered from succession of occurrences, with the composition law priced.",
     "status": "PARTLY_MET",
     "forced": "Given a step rule: no-return and growth bounds, retention as greatest bisimulation, exact reachability by additions, Grothendieck completion of a cancellative count (DER-18, DER-35, DER-149, DER-60).",
     "admitted": "The composition law and the retention axis (OWE-03), an unfreezing mechanism (OWE-04), and every step rule, which is supplied and not generated (OWE-07, OWE-13).",
     "missing": "A step that is not supplied. No node derives that anything happens next. The naturals are used from the host, not recovered."},
    {"key": "R4", "name": "Information",
     "about": "What it costs to tell things apart: probes, capacity, coding, readouts.",
     "exit_test": "Shannon's source coding bound recovered in the Codex's terms.",
     "status": "PARTLY_MET",
     "forced": "Exact probe cost n(n-1)/2 (DER-122), fixed-width coding N <= 2^w (DER-184), circuit counting (DER-185), side-record minimum (DER-209), counting forces an l1 cost on a declared window (DER-76).",
     "admitted": "The cost target (OWE-03), reciprocity and capacity conservation (OWE-14, OWE-15), a real-number host for entropy (OWE-59).",
     "missing": "Entropy and the coding theorems themselves (OWE-59 is open). Present results are counting bounds, not rates."},
    {"key": "R5", "name": "Presentation",
     "about": "Presentations, compressed presentations, emission, quotients and normal forms.",
     "exit_test": "For two presentations of one thing, sameness is decided or the price of deciding it is stated.",
     "status": "PARTLY_MET",
     "forced": "Coarsest behavioural quotient (DER-39), congruence completion as initial (DER-40), Newman's lemma and normal-form quotient (DER-89), faithful representation transport (DER-41).",
     "admitted": "The carrier of each presentation and its observer; completions and limits (OWE-10, OWE-47, OWE-48, OWE-49).",
     "missing": "A single definition of presentation, compressed presentation and emission that these nodes share. Each node carries its own."},
    {"key": "R6", "name": "Identity of presentations",
     "about": "Isomorphism, transport, natural sections, holonomy and gluing.",
     "exit_test": "A univalence statement for finite presentations, or a recorded obstruction to one.",
     "status": "NOT_MET",
     "forced": "Natural section exists iff holonomy is trivial on declared families (DER-15, DER-132), isomorphism invariance of readings (DER-105, DER-106, DER-135), groupoid coordinates (DER-256).",
     "admitted": "Record-level laws on presentation isomorphisms (OWE-30), family closure (OWE-31, OWE-32), heterogeneous crossing (OWE-29).",
     "missing": "No node states that equivalent presentations may be identified, in any form. OWE-30 shows the record-level laws are not yet in hand."},
    {"key": "R7", "name": "Own language",
     "about": "Syntax, rewriting, computation, self-description, a checker and a compiler.",
     "exit_test": "The Omega engine builds from the Codex alone.",
     "status": "NOT_MET",
     "forced": "Word rewriting and Turing simulation both ways (DER-182, DER-187), diagonal obstructions (DER-108, DER-188), class-relative self-description (DER-16).",
     "admitted": "A fixed interpreter (OWE-55), unbounded fresh marks (OWE-56), the cost model (OWE-54). Everything is checked by Lean, an outside host.",
     "missing": "Any syntax or checker of the Codex's own. IMG-10 names it and nothing implements it."},
]

BANDS = [
    {"key": "B-GEO", "name": "Obstruction geometry",
     "about": "Cochains, coboundaries, l1 repair minima and duality certificates.",
     "note": "The largest group without a rung. The ladder does not yet say where cost geometry enters; it could be a rung between Information and Presentation."},
    {"key": "B-PHYS", "name": "Physics and quantum comparisons",
     "about": "Contextuality, CHSH, Pauli and CAR algebra, gauge and Regge models, the imagined Cosmos extensions.",
     "note": "Comparisons with known theories. Under the direction of 2026-11-12 these are targets to recover later, not foundations."},
    {"key": "B-GOV", "name": "Authority and receipts",
     "about": "Authorization boundaries, evaluators, policies.",
     "note": "Carried from the governance repositories. Not part of the theory's spine."},
    {"key": "B-AUDIT", "name": "Replay, ledgers and syntheses",
     "about": "Audit records, batch syntheses and bridges between source texts.",
     "note": "Records about the work, not results of the theory."},
    {"key": "B-EXT", "name": "Outside models and analysis",
     "about": "Interval enclosures, extrapolation, routing and recurrence results.",
     "note": "Tools that assume a host with rationals or reals."},
]


def main():
    dag = json.loads((ROOT / "dag/derivation_dag.json").read_bytes().decode("utf-8"))
    known = [n["id"] for n in dag["nodes"]]
    assign = {}
    for key, spec in GROUPS.items():
        for i in ids(spec):
            if i in assign:
                sys.exit(f"{i} assigned twice: {assign[i]} and {key}")
            assign[i] = key
    unknown = sorted(set(assign) - set(known))
    missing = [i for i in known if i not in assign]
    if unknown or missing:
        print("unknown:", unknown)
        print("missing:", missing)
        sys.exit(1)
    out = {
        "schema": "omega_codex.codex_spine/1",
        "basis": ("First sort, 2026-11-12. Each node was placed by reading its title, layer and "
                  "bucket. No theorem was re-reviewed for this sort. A node has one place."),
        "rungs": RUNGS,
        "bands": BANDS,
        "assignments": {i: assign[i] for i in known},
    }
    (ROOT / "dag/codex_spine.json").write_bytes(
        (json.dumps(out, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    print("wrote", len(known), "assignments")


if __name__ == "__main__":
    main()
