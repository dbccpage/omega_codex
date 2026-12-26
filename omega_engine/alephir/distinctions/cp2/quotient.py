#!/usr/bin/env python3
"""Finite quotient solver (MUSE-IR-004 CP2). Pure stdlib, exact, no floats.

Partition refinement over readout signature + transition signatures
(including an explicit refusal token), with a replayable refinement log,
shortest distinguishing witnesses for every pair of distinct blocks, and
an explicit work budget. See SPEC.md for the input/receipt contract.
AuthorityEffect: None. This tool only reads an input file and writes a
receipt file named on the command line.
"""
import hashlib
import json
import sys
from collections import deque

REFUSAL = None  # block-transition value / signature entry for refusal


class InvalidInput(Exception):
    pass


class BudgetExhausted(Exception):
    pass


def _no_float(text):
    raise InvalidInput("float literal not allowed (exact arithmetic only): " + text)


def _no_constant(text):
    raise InvalidInput("non-JSON constant not allowed: " + text)


def _no_dup_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise InvalidInput("duplicate JSON object key: " + repr(k))
        obj[k] = v
    return obj


def parse_json_text(text):
    try:
        return json.loads(text, parse_float=_no_float,
                          parse_constant=_no_constant,
                          object_pairs_hook=_no_dup_keys)
    except InvalidInput:
        raise
    except Exception as exc:
        raise InvalidInput("invalid JSON: " + str(exc))


def canonical_bytes(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def input_digest(obj):
    return "sha256:" + hashlib.sha256(canonical_bytes(obj)).hexdigest()


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _is_scalar(x):
    return x is None or isinstance(x, (str, bool)) or _is_int(x)


def _exact_keys(obj, expected, where):
    if not isinstance(obj, dict):
        raise InvalidInput(where + " must be a JSON object")
    if set(obj.keys()) != set(expected):
        raise InvalidInput(
            where + " must have exactly fields " + repr(sorted(expected)) +
            ", got " + repr(sorted(obj.keys())))


def validate_system(obj):
    """Validate a parsed input object; return a normalized system dict."""
    _exact_keys(obj, ["schema_version", "kind", "states", "readouts",
                      "operations"], "input")
    if not _is_int(obj["schema_version"]) or obj["schema_version"] != 1:
        raise InvalidInput("schema_version must be the integer 1")
    if obj["kind"] != "finite_system":
        raise InvalidInput(
            "kind must be 'finite_system'; finite samples of an infinite "
            "system are insufficient for a coarseness claim and are rejected")
    states = obj["states"]
    if not isinstance(states, list) or len(states) == 0:
        raise InvalidInput("states must be a non-empty list "
                           "(empty carrier is rejected, not vacuous)")
    for s in states:
        if not isinstance(s, str) or s == "":
            raise InvalidInput("every state must be a non-empty string")
    if len(set(states)) != len(states):
        raise InvalidInput("duplicate states are rejected")
    state_set = set(states)

    readouts = obj["readouts"]
    if not isinstance(readouts, dict) or len(readouts) == 0:
        raise InvalidInput("readouts must be a non-empty object")
    readout_values = {}
    for name in sorted(readouts.keys()):
        if not isinstance(name, str) or name == "":
            raise InvalidInput("readout names must be non-empty strings")
        spec = readouts[name]
        _exact_keys(spec, ["values", "equality"], "readout " + repr(name))
        if spec["equality"] != "exact_json_scalar":
            raise InvalidInput(
                "readout " + repr(name) + " equality must be declared as "
                "'exact_json_scalar'; other/unspecified equality is rejected")
        values = spec["values"]
        if not isinstance(values, dict):
            raise InvalidInput("readout " + repr(name) + " values must be an object")
        if set(values.keys()) != state_set:
            raise InvalidInput(
                "readout " + repr(name) + " must give a value for exactly "
                "the carrier states (missing/extra readout entry)")
        for s in states:
            if not _is_scalar(values[s]):
                raise InvalidInput(
                    "readout " + repr(name) + " value at " + repr(s) +
                    " must be a JSON scalar (string/integer/boolean/null); "
                    "floats, arrays and objects are rejected")
        readout_values[name] = dict(values)

    operations = obj["operations"]
    if not isinstance(operations, list):
        raise InvalidInput("operations must be a list (possibly empty)")
    ops = {}
    for entry in operations:
        _exact_keys(entry, ["name", "applicability", "transitions",
                            "refusal_semantics"], "operation")
        name = entry["name"]
        if not isinstance(name, str) or name == "":
            raise InvalidInput("operation names must be non-empty strings")
        if name in ops:
            raise InvalidInput("duplicate operation name: " + repr(name))
        applicability = entry["applicability"]
        transitions = entry["transitions"]
        if not isinstance(transitions, dict):
            raise InvalidInput("operation " + repr(name) +
                               " transitions must be an object")
        for src, dst in transitions.items():
            if src not in state_set:
                raise InvalidInput("operation " + repr(name) +
                                   " transition source outside carrier: " +
                                   repr(src))
            if not isinstance(dst, str) or dst not in state_set:
                raise InvalidInput("operation " + repr(name) +
                                   " transition target outside carrier: " +
                                   repr(dst))
        if applicability == "total":
            if entry["refusal_semantics"] != "none_total":
                raise InvalidInput(
                    "total operation " + repr(name) + " must declare "
                    "refusal_semantics 'none_total'")
            if set(transitions.keys()) != state_set:
                raise InvalidInput(
                    "total operation " + repr(name) +
                    " must define a transition for every state")
        elif applicability == "partial":
            if entry["refusal_semantics"] != "missing_transition_is_refusal":
                raise InvalidInput(
                    "partial operation " + repr(name) + " must declare "
                    "refusal_semantics 'missing_transition_is_refusal'; "
                    "unspecified refusal/missing meaning is rejected")
        else:
            raise InvalidInput("operation " + repr(name) +
                               " applicability must be 'total' or 'partial'")
        ops[name] = {"applicability": applicability,
                     "transitions": dict(transitions)}

    return {
        "states": list(states),
        "readout_names": sorted(readout_values.keys()),
        "readouts": readout_values,
        "op_names": sorted(ops.keys()),  # lexicographic order everywhere
        "operations": ops,
    }


def readout_vector(system, state):
    return [system["readouts"][r][state] for r in system["readout_names"]]


def readout_key(system, state):
    # canonical bytes, so integer 1 and boolean true stay distinct
    # (Python equality would conflate them)
    return canonical_bytes(readout_vector(system, state))


def readout_dict(system, state):
    return {r: system["readouts"][r][state] for r in system["readout_names"]}


def step(system, state, op):
    """Successor state, or None for an explicit refusal."""
    return system["operations"][op]["transitions"].get(state)


def canonical_blocks(blocks):
    return sorted([sorted(b) for b in blocks])


class Budget:
    def __init__(self, limit):
        if not _is_int(limit) or limit <= 0:
            raise InvalidInput("budget must be a positive integer")
        self.limit = limit
        self.used = 0

    def spend(self, units=1):
        self.used += units
        if self.used > self.limit:
            raise BudgetExhausted(
                "work budget exhausted: used " + str(self.used) +
                " > budget " + str(self.limit))


def signature(system, state, block_index_of, budget):
    budget.spend(1)
    trans = []
    for op in system["op_names"]:
        dst = step(system, state, op)
        trans.append([op, REFUSAL if dst is None else block_index_of[dst]])
    return [readout_vector(system, state), trans]


def refine(system, budget):
    """Partition refinement. Returns (blocks, refinement_log)."""
    groups = {}
    for s in system["states"]:
        budget.spend(1)
        key = canonical_bytes(readout_vector(system, s))
        groups.setdefault(key, []).append(s)
    blocks = canonical_blocks(list(groups.values()))
    log = []
    iteration = 0
    while True:
        block_index_of = {}
        for i, block in enumerate(blocks):
            for s in block:
                block_index_of[s] = i
        signatures = {}
        for s in system["states"]:
            signatures[s] = signature(system, s, block_index_of, budget)
        new_blocks = []
        for block in blocks:
            sub = {}
            for s in block:
                sub.setdefault(canonical_bytes(signatures[s]), []).append(s)
            new_blocks.extend(sub.values())
        new_blocks = canonical_blocks(new_blocks)
        log.append({
            "iteration": iteration,
            "blocks_before": blocks,
            "signatures": {s: signatures[s] for s in sorted(signatures)},
            "blocks_after": new_blocks,
        })
        iteration += 1
        if new_blocks == blocks:
            return blocks, log
        blocks = new_blocks


def simulate(system, state, sequence):
    """Endpoint of applying sequence: a state endpoint or a refusal."""
    current = state
    for i, op in enumerate(sequence):
        dst = step(system, current, op)
        if dst is None:
            return {"outcome": "refusal", "refused_op": op, "at_step": i + 1}
        current = dst
    return {"outcome": "state", "state": current,
            "readouts": readout_dict(system, current)}


def endpoints_differ(ep_a, ep_b):
    if ep_a["outcome"] != ep_b["outcome"]:
        return True
    if ep_a["outcome"] == "refusal":
        return ep_a["at_step"] != ep_b["at_step"]
    return canonical_bytes(ep_a["readouts"]) != canonical_bytes(ep_b["readouts"])


def distinguishing_sequence(system, state_a, state_b, budget):
    """BFS shortest distinguishing sequence; lexicographic op tie-break.

    Configurations are states or the refusal outcome. A sequence
    distinguishes when exactly one side refuses during it, or both sides
    reach states whose readout vectors differ (empty sequence included).
    Both sides refusing at the same step does not distinguish.
    Expanding operations in lexicographic order level by level, and
    pruning already-visited ordered state pairs, yields the
    lexicographically smallest sequence among the shortest.
    """
    if readout_key(system, state_a) != readout_key(system, state_b):
        return []
    visited = {(state_a, state_b)}
    queue = deque()
    queue.append((state_a, state_b, []))
    while queue:
        x, y, seq = queue.popleft()
        budget.spend(1)
        for op in system["op_names"]:
            dx = step(system, x, op)
            dy = step(system, y, op)
            if (dx is None) != (dy is None):
                return seq + [op]
            if dx is None and dy is None:
                continue
            if readout_key(system, dx) != readout_key(system, dy):
                return seq + [op]
            if (dx, dy) not in visited:
                visited.add((dx, dy))
                queue.append((dx, dy, seq + [op]))
    return None


def solve(obj, budget_limit):
    """Solve a parsed input object. Returns a receipt dict.

    On budget exhaustion returns a BUDGET_EXHAUSTED receipt (never a
    success claim). Raises InvalidInput for an invalid system.
    """
    system = validate_system(obj)
    budget = Budget(budget_limit)
    digest = input_digest(obj)
    try:
        blocks, log = refine(system, budget)
        block_index_of = {}
        for i, block in enumerate(blocks):
            for s in block:
                block_index_of[s] = i
        block_readouts = [readout_dict(system, block[0]) for block in blocks]
        block_transitions = []
        for block in blocks:
            row = {}
            for op in system["op_names"]:
                dst = step(system, block[0], op)
                row[op] = REFUSAL if dst is None else block_index_of[dst]
            block_transitions.append(row)
        witnesses = []
        for i in range(len(blocks)):
            for j in range(i + 1, len(blocks)):
                state_a = blocks[i][0]
                state_b = blocks[j][0]
                seq = distinguishing_sequence(system, state_a, state_b, budget)
                if seq is None:
                    raise AssertionError(
                        "distinct refined blocks without a distinguishing "
                        "sequence: " + repr((state_a, state_b)))
                witnesses.append({
                    "block_a": i,
                    "block_b": j,
                    "state_a": state_a,
                    "state_b": state_b,
                    "sequence": seq,
                    "endpoint_a": simulate(system, state_a, seq),
                    "endpoint_b": simulate(system, state_b, seq),
                })
    except BudgetExhausted:
        return {
            "schema_version": 1,
            "kind": "quotient_receipt",
            "status": "BUDGET_EXHAUSTED",
            "input_digest": digest,
            "budget": budget_limit,
            "work_used": budget.used,
        }
    return {
        "schema_version": 1,
        "kind": "quotient_receipt",
        "status": "SUCCESS",
        "input_digest": digest,
        "budget": budget_limit,
        "work_used": budget.used,
        "blocks": blocks,
        "block_readouts": block_readouts,
        "block_transitions": block_transitions,
        "distinguishing_witnesses": witnesses,
        "refinement_log": log,
    }


def main(argv):
    if len(argv) != 5 or argv[3] != "--budget":
        sys.stderr.write(
            "usage: quotient.py INPUT.json RECEIPT.json --budget N\n"
            "  --budget is required and explicit (positive integer work units)\n")
        return 1
    try:
        budget_limit = int(argv[4], 10)
    except ValueError:
        sys.stderr.write("budget must be a positive integer\n")
        return 1
    try:
        with open(argv[1], "r", encoding="utf-8") as fh:
            obj = parse_json_text(fh.read())
        receipt = solve(obj, budget_limit)
    except InvalidInput as exc:
        sys.stderr.write(json.dumps(
            {"status": "INVALID_INPUT", "reason": str(exc)},
            sort_keys=True) + "\n")
        return 2
    except OSError as exc:
        sys.stderr.write("io error: " + str(exc) + "\n")
        return 1
    with open(argv[2], "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, sort_keys=True, indent=2,
                            ensure_ascii=False) + "\n")
    sys.stdout.write(json.dumps(
        {"status": receipt["status"], "input_digest": receipt["input_digest"],
         "work_used": receipt["work_used"], "budget": receipt["budget"]},
        sort_keys=True) + "\n")
    return 0 if receipt["status"] == "SUCCESS" else 3


if __name__ == "__main__":
    sys.exit(main(sys.argv))
