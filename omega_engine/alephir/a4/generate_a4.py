"""EPIC000 A4 — frozen candidate generation for the held-out graph.

Reads ``A4-input.json`` (byte-exact, SHA-256 pinned), builds the frozen
Horn encoding (see ``FREEZE.md``), and mechanically generates one
certificate per case:

* forward chaining over the rules in sorted order produces the least
  closure; if the goal is in it, the certificate is the proof whose
  steps are exactly that derivation;
* otherwise the certificate is the countermodel whose values are true
  exactly on the least closure.

An exhaustive enumeration of all 2^15 vertex subsets per case
cross-checks the forward-chaining outcome. That enumeration is this
implementation's own recomputation, NOT the reviewer's frozen
reference (which was never available here).

Outputs (deterministic, byte-identical on regeneration):

* ``certificates.json`` — the encoding and the supplied certificates;
* the Lean module ``AlephIR.A4Cases`` source (rendered by
  :func:`render_lean`), which carries the same theories and
  certificates in the actual ``ExecutableReasoning`` formats plus the
  compiled case-result theorems and the mutation battery.

Generation is kept separate from checking: this module never calls a
checker. AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
import time
import tracemalloc
from pathlib import Path

INPUT_SHA256 = "9de57b2dc5f5c6de17f3c0d37d59466276f90b96aa70b91f28902b0a10e8168c"
REFERENCE_SHA256 = "545f85065dc6df11fb5a2d0c77474e47af3b797514f20d13fa98b4b27557aad4"

HERE = Path(__file__).resolve().parent
DEFAULT_INPUT = HERE / "A4-input.json"


def load_input(path: Path = DEFAULT_INPUT) -> dict:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != INPUT_SHA256:
        raise ValueError(f"A4-input.json SHA-256 {digest} != frozen {INPUT_SHA256}")
    return json.loads(raw)


def build_case(data: dict, case: str) -> dict:
    """The frozen encoding for one case, with the coverage check."""
    removals = {tuple(sorted(e)) for e in data["cases"][case]}
    edges = [e for e in data["edges"] if tuple(sorted(e)) not in removals]
    n = data["vertices"]
    neighbours = {w: set() for w in range(n)}
    for u, v in edges:
        neighbours[u].add(v)
        neighbours[v].add(u)
    rules = []
    for w in range(n):
        for u, v in itertools.combinations(sorted(neighbours[w]), 2):
            rules.append([[u, v], w])
    rules.sort(key=lambda r: (r[1], r[0][0], r[0][1]))
    # Coverage: the rule set must be exactly the neighbour pairs.
    expected = {(w, u, v) for w in range(n)
                for u, v in itertools.combinations(sorted(neighbours[w]), 2)}
    actual = {(w, prem[0], prem[1]) for prem, w in rules}
    if actual != expected or len(rules) != len(expected):
        raise ValueError(f"case {case}: rule coverage mismatch")
    return {
        "edges": edges,
        "edge_count": len(edges),
        "rules": rules,
        "rule_count": len(rules),
        "theory": {
            "atoms": [f"v{i}" for i in range(n)],
            "facts": list(data["seeds"]),
            "rules": rules,
        },
        "goal": data["goal"],
    }


def forward_chain(data: dict, enc: dict) -> tuple[list, list]:
    """Least closure by repeated passes over the rules in sorted order.

    Returns (known, steps): the derivation order and the proof steps
    (conclusion, rule index or None for a seed fact, premise positions
    in the running known list)."""
    known: list[int] = []
    steps: list[dict] = []
    for seed in data["seeds"]:
        steps.append({"conclusion": seed, "rule": None, "premises": []})
        known.append(seed)
    changed = True
    while changed:
        changed = False
        for idx, (prem, w) in enumerate(enc["rules"]):
            if w not in known and all(p in known for p in prem):
                steps.append({"conclusion": w, "rule": idx,
                              "premises": [known.index(p) for p in prem]})
                known.append(w)
                changed = True
    return known, steps


def exhaustive_all_contain(data: dict, enc: dict) -> bool:
    """Own recomputation: True iff every seed-containing subset closed
    under the threshold-2 rule contains the goal. Enumerates all
    2^vertices subsets; not the reviewer's reference."""
    n = data["vertices"]
    neighbours = {w: set() for w in range(n)}
    for u, v in enc["edges"]:
        neighbours[u].add(v)
        neighbours[v].add(u)
    seeds = set(data["seeds"])
    goal = data["goal"]
    for mask in range(1 << n):
        subset = {i for i in range(n) if mask >> i & 1}
        if not seeds <= subset:
            continue
        if all(len(neighbours[w] & subset) < 2 or w in subset
               for w in range(n)):
            if goal not in subset:
                return False
    return True


def generate(data: dict) -> dict:
    cases = {}
    for case in ("A", "B"):
        enc = build_case(data, case)
        known, steps = forward_chain(data, enc)
        all_contain = exhaustive_all_contain(data, enc)
        derivable = data["goal"] in known
        if derivable != all_contain:
            raise ValueError(
                f"case {case}: forward chaining says derivable={derivable} "
                f"but exhaustive enumeration says all-contain={all_contain}")
        if derivable:
            if known[-1] != data["goal"]:
                raise ValueError(
                    f"case {case}: derivation does not end at the goal; "
                    "generation fails rather than adjusting by hand")
            cert = {"kind": "proof", "theory": enc["theory"],
                    "goal": data["goal"], "steps": steps}
        else:
            values = [v in set(known) for v in range(data["vertices"])]
            cert = {"kind": "countermodel", "theory": enc["theory"],
                    "goal": data["goal"], "values": values}
        cases[case] = {
            "edge_count": enc["edge_count"],
            "rule_count": enc["rule_count"],
            "least_closure": known,
            "answer": "yes" if derivable else "no",
            "certificate": cert,
            "cross_check": {
                "method": "own exhaustive enumeration of all 32768 subsets",
                "all_closed_seed_sets_contain_goal": all_contain,
                "agrees_with_forward_chaining": True,
            },
        }
    return {
        "schema": "aleph_ir.a4_certificates/v1",
        "authority_effect": "None",
        "input_sha256": INPUT_SHA256,
        "reference_sha256_commitment_only": REFERENCE_SHA256,
        "cases": cases,
    }


# ---------------------------------------------------------------- Lean

def _nat_list(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _rule(r) -> str:
    return f"⟨{_nat_list(r[0])}, {r[1]}⟩"


def _wrap(items: list[str], per: int = 4, indent: str = "    ") -> str:
    lines = []
    for i in range(0, len(items), per):
        lines.append(indent + ", ".join(items[i:i + per]))
    return ",\n".join(lines)


def _theory(name: str, theory: dict, facts=None) -> str:
    atoms = ", ".join(f'"{a}"' for a in theory["atoms"])
    rules = _wrap([_rule(r) for r in theory["rules"]])
    return (f"def {name} : WTheory :=\n"
            f"  ⟨[{atoms}], {_nat_list(theory['facts'] if facts is None else facts)},\n"
            f"   [\n{rules}]\n  ⟩")


def _step(s: dict) -> str:
    rule = "none" if s["rule"] is None else f"some {s['rule']}"
    return f"⟨{s['conclusion']}, {rule}, {_nat_list(s['premises'])}⟩"


def case_definitions(certs: dict) -> list[str]:
    a = certs["cases"]["A"]
    b = certs["cases"]["B"]
    th_a, th_b = a["certificate"]["theory"], b["certificate"]["theory"]
    steps_a = a["certificate"]["steps"]
    values_b = b["certificate"]["values"]
    # Mutations, computed from the generated certificates.
    corrupt = [dict(s) for s in steps_a]
    for s in corrupt:
        if s["conclusion"] == 7:
            s["premises"] = list(reversed(s["premises"]))
            break
    flip2 = list(values_b)
    flip2[2] = False
    out = []
    out.append('/-- Case A theory: 26 edges, 69 rules, facts [1, 6, 12], goal 13. -/')
    out.append(_theory("theoryA", th_a))
    out.append('')
    out.append('/-- Case B theory: 25 edges, 64 rules, facts [1, 6, 12], goal 13. -/')
    out.append(_theory("theoryB", th_b))
    out.append('')
    out.append('/-- Mutated embedded theory (both cases): seed fact 12 removed. -/')
    out.append(_theory("theoryAChanged", th_a, facts=[1, 6]))
    out.append('')
    out.append(_theory("theoryBChanged", th_b, facts=[1, 6]))
    out.append('')
    out.append('/-- Case A proof certificate: the forward-chaining derivation,')
    out.append('15 steps, ending at the goal. -/')
    out.append('def proofA : WProof :=')
    out.append(f"  ⟨theoryA, 13, [\n{_wrap([_step(s) for s in steps_a], per=3)}]\n  ⟩")
    out.append('')
    out.append('/-- Proof mutation: wrong embedded goal (12 instead of 13). -/')
    out.append('def proofAWrongGoal : WProof := ⟨theoryA, 12, proofA.steps⟩')
    out.append('')
    out.append('/-- Proof mutation: changed embedded theory. -/')
    out.append('def proofAChangedTheory : WProof := ⟨theoryAChanged, 13, proofA.steps⟩')
    out.append('')
    out.append('/-- Proof mutation: premise references of the step deriving 7 swapped. -/')
    out.append('def proofACorruptStep : WProof :=')
    out.append(f"  ⟨theoryA, 13, [\n{_wrap([_step(s) for s in corrupt], per=3)}]\n  ⟩")
    out.append('')
    vals = ", ".join("true" if v else "false" for v in values_b)
    out.append('/-- Case B countermodel: values true exactly on the least closure')
    out.append('[1, 2, 4, 6, 7, 8, 10, 11, 12, 14]. -/')
    out.append('def modelB : WModel :=')
    out.append(f"  ⟨theoryB, 13, [{vals}]⟩")
    out.append('')
    out.append('/-- Model mutation: wrong embedded goal (12 instead of 13). -/')
    out.append('def modelBWrongGoal : WModel := ⟨theoryB, 12, modelB.values⟩')
    out.append('')
    out.append('/-- Model mutation: changed embedded theory. -/')
    out.append('def modelBChangedTheory : WModel := ⟨theoryBChanged, 13, modelB.values⟩')
    out.append('')
    flip = ", ".join("true" if v else "false" for v in flip2)
    out.append('/-- Model mutation: value at closure vertex 2 flipped to false,')
    out.append('breaking the rule [1, 6] → 2 whose premises are both true. -/')
    out.append('def modelBFlip2 : WModel :=')
    out.append(f"  ⟨theoryB, 13, [{flip}]⟩")
    out.append('')
    return out


def render_lean(certs: dict) -> str:
    out = []
    out.append('import AlephIR.WdpReasoning')
    out.append('')
    out.append('/-!')
    out.append('EPIC000 A4 — compiled case results for the frozen held-out graph.')
    out.append('')
    out.append('GENERATED by `omega_engine/alephir/a4/generate_a4.py` from')
    out.append('`A4-input.json` (SHA-256 ' + INPUT_SHA256 + ').')
    out.append('Do not edit by hand; regeneration is byte-identical and the')
    out.append('Python test suite checks that it is.')
    out.append('')
    out.append('Case A (no edges removed): the goal atom 13 is derivable; the')
    out.append('certificate is the forward-chaining proof. Case B (edge [2,5]')
    out.append('removed): the goal is not derivable; the certificate is the')
    out.append('countermodel true exactly on the least closure. Both verdicts')
    out.append('are checked by both Lean checkers, transported through the A1')
    out.append('bridge (`proof_sound` / `countermodel_sound`), and the frozen')
    out.append('mutation battery is refused by both checkers.')
    out.append('')
    out.append('AuthorityEffect: None. Lean core only; no Mathlib, no `sorry`.')
    out.append('-/')
    out.append('')
    out.append('open AlephIR.WdpReasoning')
    out.append('')
    out.append('namespace AlephIR.A4Cases')
    out.append('')
    out.extend(case_definitions(certs))
    wdp = "WitnessedDifference.ExecutableReasoning"
    aleph = "WitnessedReasoning.Executable"
    deriv = "WitnessedDifference.WitnessedReasoning.Derivable"
    out.append('/-! ## Case A — proof accepted by both checkers -/')
    out.append('')
    out.append(f"theorem caseA_wdp_proof_accepted : {wdp}.checkProof theoryA 13 proofA = true := by decide")
    out.append('')
    out.append(f"theorem caseA_aleph_proof_accepted : {aleph}.checkProof (translateTheory theoryA) 13 (translateProof proofA) = true := by decide")
    out.append('')
    out.append('/-- Case A answer, transported through the A1 bridge: atom 13 is')
    out.append('derivable in the original WDP theory. -/')
    out.append(f"theorem caseA_derivable : {deriv} theoryA.abstract 13 :=")
    out.append('  proof_sound (T := theoryA) (goal := 13) (p := proofA) (by decide)')
    out.append('')
    out.append('/-! ## Case B — countermodel accepted by both checkers -/')
    out.append('')
    out.append(f"theorem caseB_wdp_countermodel_accepted : {wdp}.checkCountermodel theoryB 13 modelB = true := by decide")
    out.append('')
    out.append(f"theorem caseB_aleph_countermodel_accepted : {aleph}.checkCountermodel (translateTheory theoryB) 13 (translateModel modelB) = true := by decide")
    out.append('')
    out.append('/-- Case B answer, transported through the A1 bridge: atom 13 is')
    out.append('not derivable in the original WDP theory. -/')
    out.append(f"theorem caseB_not_derivable : ¬ {deriv} theoryB.abstract 13 :=")
    out.append('  countermodel_sound (T := theoryB) (goal := 13) (m := modelB) (by decide)')
    out.append('')
    out.append('/-! ## Mutation battery — every mutation refused by both checkers,')
    out.append('against the original requests (theory and goal fixed) -/')
    for mut, certname in (("wrong_goal", "proofAWrongGoal"),
                          ("changed_theory", "proofAChangedTheory"),
                          ("corrupt_step", "proofACorruptStep")):
        out.append('')
        out.append(f"theorem caseA_mut_{mut}_wdp : {wdp}.checkProof theoryA 13 {certname} = false := by decide")
        out.append('')
        out.append(f"theorem caseA_mut_{mut}_aleph : {aleph}.checkProof (translateTheory theoryA) 13 (translateProof {certname}) = false := by decide")
    for mut, certname in (("wrong_goal", "modelBWrongGoal"),
                          ("changed_theory", "modelBChangedTheory"),
                          ("flip_closure_vertex", "modelBFlip2")):
        out.append('')
        out.append(f"theorem caseB_mut_{mut}_wdp : {wdp}.checkCountermodel theoryB 13 {certname} = false := by decide")
        out.append('')
        out.append(f"theorem caseB_mut_{mut}_aleph : {aleph}.checkCountermodel (translateTheory theoryB) 13 (translateModel {certname}) = false := by decide")
    out.append('')
    out.append('end AlephIR.A4Cases')
    out.append('')
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    certs_path = Path(argv[0]) if len(argv) > 0 else HERE / "certificates.json"
    lean_path = Path(argv[1]) if len(argv) > 1 else None
    started = time.perf_counter()
    tracemalloc.start()
    data = load_input()
    certs = generate(data)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    certs["generation"] = {
        "procedure": "forward chaining over rules in sorted order; "
                     "countermodel = least closure characteristic values",
        "wall_seconds": round(time.perf_counter() - started, 4),
        "peak_memory_bytes_tracemalloc": peak,
        "manual_steps": [],
    }
    certs_path.write_text(json.dumps(certs, indent=1, sort_keys=True) + "\n")
    if lean_path is not None:
        lean_path.write_text(render_lean(certs))
    print(json.dumps({"ok": True,
                      "answers": {c: certs["cases"][c]["answer"] for c in ("A", "B")},
                      "generation": certs["generation"]}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
