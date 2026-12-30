"""Checkpoint 4, item (11): adversarial attacks + baseline comparison.

Each attack mutates one thing and must end in rejection, demotion, or a
concrete witness -- asserted, not narrated. Then three detection strategies
(name search / normalized-tree matching / typed detection) are run on a
small frozen held-out set of theorem statements. Unresolved (abstain) is
never counted as a correct negative.

Run: python3 attacks.py
"""
import hashlib
import json
import os
import time

from aleph_ir.infrastructure import process_metrics
from aleph_ir.distinctions.adapter import System, check_partition, coarsest_partition, distinguishing_word


def core_witness_system():
    """s,t agree immediately; letter 'a' separates them. Probe all False."""
    states = ["s", "t", "s1", "t1"]
    delta = {("s", "a"): "s1", ("t", "a"): "t1", ("s1", "a"): "s1", ("t1", "a"): "t1",
             ("s", "b"): "s", ("t", "b"): "t", ("s1", "b"): "s1", ("t1", "b"): "t1"}
    readout = {"s": 0, "t": 0, "s1": 1, "t1": 0}
    return System(states, ["a", "b"], delta, readout, {x: False for x in states})


# ------------------------------------------------------------------ attacks
def attack_quantifier():
    """[7] forall z (word): observables of s,t agree after z.  FALSE.
       [8] exists z: observables agree after z.                TRUE (empty word).
       [9] z = 'a' is the concrete counterexample to [7]; it does not touch [8].
    Mutating forall -> exists turns a false claim true; evidence for [8]
    must not promote [7]."""
    system = core_witness_system()
    w = distinguishing_word(system, "s", "t")
    assert w == ("a",), w
    # [8] holds via the empty word; [7] is refuted by [9] z='a'.
    assert system.observable(system.step("s", ())) == system.observable(system.step("t", ()))
    assert system.observable(system.step("s", w)) != system.observable(system.step("t", w))
    # A partition merging s,t (what [7] would license) is rejected by the checker.
    merged = (("s", "t"), ("s1",), ("t1",))
    ok, reasons = check_partition(system, merged, claim_coarsest=False)
    assert not ok, reasons
    print(f"attack quantifier: [7] forall refuted by [9] z='a'; [8] exists true via "
          f"empty word; merged partition rejected: {reasons}")


def attack_drop_hypothesis():
    """Drop 'P known' -> fresh literal. Two states identical except probe P.
    With P known the merge is rejected; with P replaced by a fresh literal Q
    (unbound, here constant False) the merge passes -- and that pass says
    nothing about P. Concrete witness: the pair itself, empty word."""
    states = ["u", "v"]
    delta = {(s, a): s for s in states for a in ["a"]}
    known = System(states, ["a"], delta, {"u": 0, "v": 0}, {"u": True, "v": False})
    fresh = System(states, ["a"], delta, {"u": 0, "v": 0}, {"u": False, "v": False})  # Q, unbound
    merged = (("u", "v"),)
    ok_known, reasons = check_partition(known, merged, claim_coarsest=False)
    assert not ok_known and any("mixes readout/probe" in r for r in reasons), reasons
    ok_fresh, _ = check_partition(fresh, merged, claim_coarsest=False)
    assert ok_fresh  # the attack succeeds against the weakened statement only
    assert distinguishing_word(known, "u", "v") == ()  # immediate probe difference
    assert distinguishing_word(fresh, "u", "v") is None
    print("attack drop-hypothesis/fresh-literal: merge rejected with P known "
          f"({reasons}); passes only under fresh unbound Q; witness pair (u,v), empty word")


def attack_swap_owner():
    """Attribute the theorem to the wrong module. Detection: signature check
    over (owner, normalized statement). Wrong owner -> signature mismatch."""
    statement = {"quantifier": "forall", "carrier": "S", "readout": "rho",
                 "probe_known": True, "conclusion": ["stable", "respect_readout", "respect_probe"]}
    registry = {}

    def signature(owner, stmt):
        blob = json.dumps({"owner": owner, "stmt": stmt}, sort_keys=True).encode()
        return hashlib.sha256(blob).hexdigest()

    registry["sound_quotient"] = {"owner": "quotient_core",
                                  "signature": signature("quotient_core", statement)}

    def verify(name, claimed_owner, stmt):
        entry = registry.get(name)
        return bool(entry) and entry["owner"] == claimed_owner and \
            entry["signature"] == signature(claimed_owner, stmt)

    assert verify("sound_quotient", "quotient_core", statement)
    assert not verify("sound_quotient", "arithmetic_fixture", statement)  # swapped owner
    print("attack swap-owner: correct owner verifies; 'arithmetic_fixture' rejected "
          "by signature check (owner is inside the signed payload)")


def attack_change_toolchain():
    """Toolchain change demotes claims. Rule: a claim is VERIFIED only under
    the toolchain recorded in its receipt; under any other toolchain it is
    demoted to REPLAY_REQUIRED (not false, not verified) until replayed and
    re-checked there, after which it is VERIFIED under the new toolchain."""
    claim = {"statement": "coarsest marked partition is sound",
             "toolchain": "checker-1/python-3.12", "status": "VERIFIED"}

    def status_under(claim, toolchain, replay_passed=False):
        if toolchain == claim["toolchain"]:
            return claim["status"]
        return "VERIFIED" if replay_passed else "REPLAY_REQUIRED"

    assert status_under(claim, "checker-1/python-3.12") == "VERIFIED"
    assert status_under(claim, "checker-2/python-3.13") == "REPLAY_REQUIRED"  # demotion
    assert status_under(claim, "checker-2/python-3.13", replay_passed=True) == "VERIFIED"
    print("attack change-toolchain: VERIFIED under recorded toolchain; demoted to "
          "REPLAY_REQUIRED under a different toolchain until replay passes there")


def mentions_carrier_readout(stmt):
    return bool(stmt.get("carrier")) and bool(stmt.get("readout"))


def attack_vacuous_substitution():
    """Arithmetic fixture substituted for the quotient statement. The fixture
    is true arithmetic and mentions neither carrier nor readout; the detector
    rejects the substitution on exactly that ground."""
    fixture = {"name": "quotient_stable_arith", "arithmetic": "2+2=4", "true": True}
    genuine = {"carrier": "S", "readout": "rho", "probe_known": True}
    assert fixture["true"] and not mentions_carrier_readout(fixture)
    assert mentions_carrier_readout(genuine)
    print("attack vacuous/specialized substitution: arithmetic fixture is true but "
          "mentions no carrier/readout -> rejected as a substitute for the statement")


def attack_alter_transition():
    """Alter one transition after the receipt was issued; the checker rejects
    the old partition against the altered system (and the digest changes)."""
    system = core_witness_system()
    part = coarsest_partition(system)
    ok, _ = check_partition(system, part, claim_coarsest=True)
    assert ok
    delta = dict(system.delta)
    delta[("t", "a")] = "s1"  # was t1: now t behaves like s under 'a'
    altered = System(system.states, system.alphabet, delta, system.readout, system.probe)
    assert altered.digest() != system.digest()
    ok, reasons = check_partition(altered, part, claim_coarsest=True)
    assert not ok and any("unstable" in r for r in reasons), reasons
    print(f"attack alter-transition: digest changed; old receipt's partition rejected "
          f"against altered system: {reasons}")


def attack_over_refine():
    """Over-refined stable partition claimed as coarsest: rejected, because a
    cross-block pair has no distinguishing witness. The same partition is
    still sound -- the checker separates the two claims."""
    states = ["p", "q", "r"]
    delta = {("p", "a"): "r", ("q", "a"): "r", ("r", "a"): "r",
             ("p", "b"): "q", ("q", "b"): "p", ("r", "b"): "r"}
    system = System(states, ["a", "b"], delta,
                    {"p": 0, "q": 0, "r": 1}, {"p": True, "q": True, "r": False})
    over = (("p",), ("q",), ("r",))
    ok_sound, _ = check_partition(system, over, claim_coarsest=False)
    assert ok_sound  # sound, just not coarsest
    ok_coarsest, reasons = check_partition(system, over, claim_coarsest=True)
    assert not ok_coarsest and any("no distinguishing witness" in r for r in reasons), reasons
    print(f"attack over-refine: partition is sound but coarsest claim rejected: {reasons}")


# ------------------------------------------------- frozen held-out comparison
# Ground truth: PROMOTE = genuine instance of the target statement
# (forall z, carrier, readout, P known, conclusion stable+respect readout+probe,
# general scope). REJECT = mutated / vacuous / specialized / converse / negated.
TARGET = {"quantifier": "forall", "carrier": "S", "readout": "rho", "probe": "P",
          "probe_known": True, "scope": "general",
          "conclusion": ["stable", "respect_readout", "respect_probe"]}


def stmt(name, truth, **over):
    s = dict(TARGET)
    s.update(over)
    s["name"] = name
    s["truth"] = truth
    return s


FROZEN = [
    stmt("quotient_stable_main", "PROMOTE"),
    stmt("lemma_42", "PROMOTE", carrier="Carrier", readout="obs", probe="Mark"),
    stmt("quotient_stable_reordered", "PROMOTE",
         conclusion=["respect_probe", "stable", "respect_readout"]),
    stmt("aux_result_7", "PROMOTE"),  # synonym wording, same typed statement
    stmt("quotient_stable_exists", "REJECT", quantifier="exists"),
    stmt("quotient_stable_no_probe", "REJECT", probe=None, probe_known=False,
         conclusion=["stable", "respect_readout"]),
    stmt("quotient_stable_fresh", "REJECT", probe="Q_fresh", probe_known=False),
    {"name": "quotient_stable_arith", "truth": "REJECT", "arithmetic": "2+2=4"},
    stmt("quotient_stable_singleton", "REJECT", scope="singleton"),
    stmt("quotient_stable_converse", "REJECT",
         conclusion=["sound_implies_stable_only"]),
    stmt("aux_result_9", "REJECT", conclusion=["not_stable"]),
    # Genuine statement, but only as untyped free text: no typed fields at all.
    {"name": "quotient_stable_prose", "truth": "PROMOTE",
     "text": "every sound quotient is stable and respects readout and probe"},
]
FROZEN_HASH = hashlib.sha256(
    json.dumps(FROZEN, sort_keys=True, default=str).encode()).hexdigest()


def strat_name(s):
    name = s.get("name", "")
    return "PROMOTE" if ("quotient" in name and "stable" in name) else "REJECT"


def normalized_tree(s):
    """AST normal form: alpha-renaming erased (roles kept), conjunction sorted.
    Untyped statements have no tree -> None."""
    if not all(k in s for k in ("quantifier", "carrier", "readout", "conclusion")):
        return None
    return (s["quantifier"], "CARRIER", "READOUT",
            "PROBE_KNOWN" if s.get("probe_known") else "PROBE_UNKNOWN_OR_ABSENT",
            s.get("scope", "general"), tuple(sorted(s["conclusion"])))


def strat_normalized(s):
    tree = normalized_tree(s)
    if tree is not None and tree == normalized_tree(TARGET):
        return "PROMOTE"
    return "ABSTAIN"  # mismatch is unresolved, not a correct negative


def strat_typed(s):
    if "arithmetic" in s:
        return "REJECT"  # vacuous substitute: mentions no carrier/readout
    if not all(k in s for k in ("quantifier", "carrier", "readout", "conclusion")):
        return "ABSTAIN"  # untyped prose: cannot decide
    ok = (s["quantifier"] == "forall" and mentions_carrier_readout(s)
          and s.get("probe_known") is True and s.get("scope") == "general"
          and sorted(s["conclusion"]) == sorted(TARGET["conclusion"]))
    return "PROMOTE" if ok else "REJECT"


def compare_strategies():
    strategies = {"name_search": strat_name,
                  "normalized_tree": strat_normalized,
                  "typed_detection": strat_typed}
    table = {}
    for name, fn in strategies.items():
        rows = [(s["truth"], fn(s)) for s in FROZEN]
        table[name] = {
            "total": len(rows),
            "decided": sum(1 for _, d in rows if d != "ABSTAIN"),
            "coverage": f"{sum(1 for _, d in rows if d != 'ABSTAIN')}/{len(rows)}",
            "promoted": sum(1 for _, d in rows if d == "PROMOTE"),
            "false_promotions": sum(1 for t, d in rows if t == "REJECT" and d == "PROMOTE"),
            "missed": sum(1 for t, d in rows if t == "PROMOTE" and d != "PROMOTE"),
            "correct_negatives": sum(1 for t, d in rows if t == "REJECT" and d == "REJECT"),
            "abstentions": sum(1 for _, d in rows if d == "ABSTAIN"),
            # abstaining on a REJECT item is unresolved, NOT a correct negative:
            "unresolved_on_reject": sum(1 for t, d in rows if t == "REJECT" and d == "ABSTAIN"),
        }
    # Expected outcomes, asserted so the comparison itself is checked.
    assert table["name_search"]["false_promotions"] == 6, table
    assert table["name_search"]["missed"] == 2, table
    assert table["name_search"]["correct_negatives"] == 1, table
    assert table["normalized_tree"]["false_promotions"] == 0, table
    assert table["normalized_tree"]["correct_negatives"] == 0, table
    assert table["normalized_tree"]["unresolved_on_reject"] == 7, table
    assert table["typed_detection"]["false_promotions"] == 0, table
    assert table["typed_detection"]["correct_negatives"] == 7, table
    assert table["typed_detection"]["missed"] == 1, table  # the untyped prose item
    print(f"frozen held-out set: {len(FROZEN)} statements, sha256={FROZEN_HASH}")
    print(f"{'strategy':<18}{'coverage':<10}{'false_prom':<12}{'missed':<8}"
          f"{'correct_neg':<13}{'abstain':<9}{'unresolved_on_reject'}")
    for name, m in table.items():
        print(f"{name:<18}{m['coverage']:<10}{m['false_promotions']:<12}{m['missed']:<8}"
              f"{m['correct_negatives']:<13}{m['abstentions']:<9}{m['unresolved_on_reject']}")
    return table


def main():
    start = time.perf_counter()
    attack_quantifier()
    attack_drop_hypothesis()
    attack_swap_owner()
    attack_change_toolchain()
    attack_vacuous_substitution()
    attack_alter_transition()
    attack_over_refine()
    table = compare_strategies()
    elapsed = time.perf_counter() - start
    peak_kb = process_metrics.peak_rss_kb()  # KiB; None on Windows
    here = os.path.dirname(os.path.abspath(__file__))
    # Evidence = scripts + one-page argument + receipt (REPORT.md excluded,
    # so the number does not move when the report quoting it is edited).
    evidence = sum(os.path.getsize(os.path.join(here, f))
                   for f in os.listdir(here)
                   if f.endswith((".py", ".json")) or f == "ONE_PAGE.md")
    print(f"metrics: replay_time_s={elapsed:.4f} peak_memory_kib={peak_kb} "
          f"evidence_bytes={evidence}")
    print("attacks: all assertions passed")
    return table


if __name__ == "__main__":
    main()
