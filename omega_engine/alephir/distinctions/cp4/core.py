"""CP4 fixture adapter. CP2 owns the quotient solver and independent checker.

This adapter represents tuple-valued fixture observations by exact canonical
JSON strings, and probe membership by a separate boolean readout. It models
explicit absorbing refusal states as such; CP2 partial-operation refusal is
a separate semantics and is not silently substituted.
"""
from collections import deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cp2"))
import checker
import quotient

BUDGET = 1_000_000


def encode_observation(value):
    # Tuples are the only compound fixture values. JSON is injective on
    # this restricted domain (tuple interpreted as ordered product).
    if isinstance(value, tuple):
        return [encode_observation(v) for v in value]
    if value is None or type(value) in (str, int, bool):
        return value
    raise ValueError("unsupported fixture observation")


class System:
    def __init__(self, states, alphabet, delta, readout, probe):
        self.states = tuple(states)
        self.alphabet = tuple(alphabet)
        self.delta = dict(delta)
        self.readout = dict(readout)
        self.probe = dict(probe)
        if any(type(x) is not str or not x for x in self.states + self.alphabet):
            raise ValueError("state and letter names must be nonempty strings")
        if len(set(self.alphabet)) != len(self.alphabet):
            raise ValueError("duplicate letters")
        if set(self.delta) != {(s, a) for s in self.states for a in self.alphabet}:
            raise ValueError("transition table must cover exactly states x letters")
        if any(type(v) is not bool for v in self.probe.values()):
            raise ValueError("probe must be boolean")
        checker.check_system(self.spec())

    def step(self, s, word):
        for a in word:
            s = self.delta[s, a]
        return s

    def observable(self, s):
        return (checker.canon(encode_observation(self.readout[s])), self.probe[s])

    def spec(self):
        return {
            "schema_version": 1,
            "kind": "finite_system",
            "states": sorted(self.states),
            "readouts": {
                "obs": {"equality": "exact_json_scalar",
                        "values": {s: checker.canon(encode_observation(v)).decode("utf-8")
                                   for s, v in self.readout.items()}},
                "probe": {"equality": "exact_json_scalar", "values": self.probe},
            },
            "operations": [
                {"name": a, "applicability": "total", "refusal_semantics": "none_total",
                 "transitions": {s: self.delta[s, a] for s in self.states}}
                for a in sorted(self.alphabet)
            ],
        }

    def digest(self):
        return quotient.input_digest(self.spec())


def distinguishing_word(system, s, t):
    word = checker.shortest_witness(checker.check_system(system.spec()), s, t)
    return None if word is None else tuple(word)


def reachable_pairs(system, s, t):
    # Fixture evidence: enumerate the reachable-pair closure, not a checker.
    seen = {(s, t)}
    queue = deque(seen)
    while queue:
        x, y = queue.popleft()
        for a in system.alphabet:
            pair = (system.delta[x, a], system.delta[y, a])
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    return seen


def coarsest_partition(system):
    receipt = quotient.solve(system.spec(), BUDGET)
    if receipt["status"] != "SUCCESS":
        raise RuntimeError(receipt["status"])
    checker.check_receipt(system.spec(), receipt)
    return tuple(tuple(b) for b in receipt["blocks"])


def check_partition(system, partition, claim_coarsest=True):
    """Delegate candidate checks to CP2; soundness is not coarseness."""
    sysm = checker.check_system(system.spec())
    try:
        blocks = checker.check_blocks(sysm, {"blocks": canonical_partition(partition)})
        idx = {s: i for i, b in enumerate(blocks) for s in b}
        image = {
            "block_readouts": [checker.readout_map(sysm, b[0]) for b in blocks],
            "block_transitions": [
                {a: idx[checker.successor(sysm, b[0], a)] for a in sysm["op_names"]}
                for b in blocks
            ],
        }
        checker.check_image(sysm, image, blocks)
    except checker.Reject as exc:
        reason = str(exc)
        if "readout disagreement" in reason:
            reason = "mixes readout/probe: " + reason
        if "transition incongruence" in reason:
            reason = "unstable: " + reason
        return False, [reason]
    if claim_coarsest:
        for i, b in enumerate(blocks):
            for c in blocks[i + 1:]:
                if checker.shortest_witness(sysm, b[0], c[0]) is None:
                    return False, ["over-refined: no distinguishing witness"]
    return True, []


def canonical_partition(partition):
    return checker.canon_blocks(partition)
