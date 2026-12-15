"""Cross-language randomized and adversarial parity suite for Layer 5 HostedFamily workflows.

AuthorityEffect: None.

Verifies that the Rust `pfp_operad family` host (`WF12`, `WF36`, `WF39`, `WF42`, `WF43`, `WF48`)
matches the pure-Python Layer 5 reference oracle across all canonical fixtures plus 3,000
deterministic seeded randomized and adversarial cases (500 per workflow family).
"""
from __future__ import annotations

import random
import re
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
from typing import Any

from omega_engine_pfp.workflows import operad_host
from omega_engine_pfp.workflows.families import load
from omega_engine_pfp.workflows.families.base import (
    AUTHORITY_NONE,
    POSITIVE,
    HostedFamily,
    MalformedCandidateError,
    SealedLeakError,
    Session,
    Verdict,
    WorkflowFamily,
    as_fraction,
    as_int,
    canonical,
    digest,
    judge,
    new_budget,
    refused,
    require,
    spec_from,
    typed_refusal,
)
from omega_engine_pfp.workflows.families.exact import (
    Graph,
    classify_linear,
    commitment,
    matvec,
    mutation_score,
    rank,
)
from omega_engine_pfp.workflows.families.fidelity import HostOracleContext

LAYER5_IDS = ("WF12", "WF36", "WF39", "WF42", "WF43", "WF48")


# ---------------------------------------------------------------------------
# Pure-Python Layer 5 Reference Oracle (pinned to PFP bf3fbf738 semantics)
# ---------------------------------------------------------------------------


def _ints(values: Any, name: str) -> list[int]:
    require(isinstance(values, list), f"{name} must be a list")
    return [as_int(v, name) for v in values]


def _reply(session: Session, stage: str, prompt: str) -> Mapping[str, Any] | None:
    reply = session.ask(stage, prompt)
    if reply is None:
        return None
    require(isinstance(reply.content, Mapping), f"{stage} reply must be an object")
    return reply.content


def _cycle_matrix(g: Graph) -> list[list[int]]:
    rows = []
    for cyc in g.fundamental_cycles():
        row = [0] * len(g.edges)
        for i, sign in cyc:
            row[i] += sign
        rows.append(row)
    return rows


def _potential(g: Graph, values: Any, name: str = "potential") -> dict[Any, int]:
    phi = _ints(values, name)
    require(sorted(g.vertices) == list(range(len(phi))), f"{name} needs one integer per vertex 0..n-1")
    return dict(enumerate(phi))


ARMS = ("baseline", "mechanism", "null_control", "random_control")
ARM_PAIRS = (
    ("baseline", "mechanism"),
    ("null_control", "mechanism"),
    ("random_control", "mechanism"),
    ("baseline", "null_control"),
)


class _PyWF12(WorkflowFamily):
    spec = spec_from(
        "WF12",
        "Mechanism-control arms",
        5,
        ["WF6", "WF3"],
        "Sweep",
        "integer_rank_difference_certificate",
        "wf12_mechanism_control_arms",
    )

    def validate(self, task):
        require(isinstance(task.get("items"), list) and task["items"], "items required")
        for key in ("mechanism_vector", "null_control_vector", "random_control_vector"):
            _ints(task.get(key), key)
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        mech, null, rnd = (task[k] for k in ("mechanism_vector", "null_control_vector", "random_control_vector"))
        norms = {"mechanism": sum(x * x for x in mech), "random_control": sum(x * x for x in rnd)}
        host.record("null_control_is_zero", len(null) == len(mech) and not any(null), str(null))
        host.record(
            "random_norm_matches_mechanism",
            len(rnd) == len(mech) and norms["random_control"] == norms["mechanism"],
            str(norms),
        )
        host.record("random_differs_from_mechanism", rnd != mech, str(rnd))
        if host.failed:
            return refused("CONTROLS_UNMATCHED", failed=host.failed, squared_norms=norms)
        truth = [sum(_ints(item["values"], "values")) for item in task["items"]]
        passes: dict[str, list[int]] = {}
        for arm in ARMS:
            content = _reply(session, f"arm:{arm}", self.prompt(task) + f"\nArm: {arm}")
            if content is None:
                return refused("NO_ADMISSIBLE_REPLY", arm=arm)
            answers = _ints(content.get("answers"), "answers")
            require(len(answers) == len(truth), "every arm must answer the same items")
            passes[arm] = [int(a == t) for a, t in zip(answers, truth, strict=True)]
        paired = {
            f"{a}->{b}": [pb - pa for pa, pb in zip(passes[a], passes[b], strict=True)]
            for a, b in ARM_PAIRS
        }
        totals = [sum(d) for d in paired.values()]
        cert = _reply(session, "certificate", self.prompt(task) + "\nReport integer arm ranks.")
        if cert is None:
            return refused("NO_ADMISSIBLE_REPLY", arm="certificate")
        require(isinstance(cert.get("ranks"), Mapping) and set(cert["ranks"]) == set(ARMS), "one rank per arm")
        ranks = {a: as_int(cert["ranks"][a], "rank") for a in ARMS}
        residual = Graph.of(ARM_PAIRS).residual(totals, ranks)
        host.record("rank_differences_match_paired_totals", not any(residual), canonical(residual).decode())
        gauge_fixed = {a: ranks[a] - ranks["baseline"] for a in ARMS}
        return judge(
            host,
            "ARMS_COMPARED",
            paired_totals=dict(zip(paired, totals, strict=True)),
            gauge_fixed_ranks=gauge_fixed,
            residual=residual,
        )


class _PyWF36(WorkflowFamily):
    spec = spec_from(
        "WF36",
        "Guarded staged slot materialisation",
        5,
        ["WF8"],
        "WF8",
        "exact_cochain_check",
        "wf36_guarded_staged_slot_materialisation",
    )

    def validate(self, task):
        require(isinstance(task.get("edges"), list) and isinstance(task.get("values"), list), "edges, values")
        require(len(task["edges"]) == len(task["values"]), "one value or null slot per edge")
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        g = Graph.of(task["edges"])
        s = _cycle_matrix(g)
        guard = _ints(task.get("guard_rows", list(range(len(s)))), "guard_rows")
        require(all(0 <= k < len(s) for k in guard), "guard row out of range")
        if not host.record("guard_complete", rank([s[k] for k in guard]) == rank(s), str(sorted(set(guard)))):
            k = min(set(range(len(s))) - set(guard))
            w = [0] * len(g.edges)
            w[g.spanning_forest()[1][k]] = 1
            return refused(
                "PARTIAL_GUARD",
                kernel_witness=w,
                guard_syndrome=matvec([s[j] for j in guard], w),
                full_syndrome=matvec(s, w),
            )
        slots = [i for i, v in enumerate(task["values"]) if v is None]
        fixed = [0 if v is None else as_int(v, "value") for v in task["values"]]
        a = [[row[i] for i in slots] for row in s]
        aug = [[*ra, -sum(x * y for x, y in zip(row, fixed, strict=True))] for ra, row in zip(a, s, strict=True)]
        ranks = {"rank_S_slots": rank(a), "rank_augmented": rank(aug)}
        fillable = ranks["rank_S_slots"] == ranks["rank_augmented"]
        prompt, syndromes = self.prompt(task), []
        c = list(fixed)
        for attempt in range(2):
            content = _reply(session, f"stage1:{attempt}", prompt)
            if content is None:
                break
            if content.get("abstain") is True:
                if not host.record("abstention_matches_rank_test", not fillable, str(ranks)):
                    return refused("FALSE_ABSTENTION", **ranks)
                return typed_refusal("ABSTAIN_NOT_MATERIALISABLE", **ranks)
            filled = content.get("slots")
            require(
                isinstance(filled, Mapping) and set(filled) == {str(i) for i in slots},
                "one slot per null edge",
            )
            c = [as_int(filled[str(i)], "slot") if i in slots else fixed[i] for i in range(len(fixed))]
            syndromes.append(matvec(s, c))
            if not any(syndromes[-1]):
                break
            prompt = self.prompt(task) + "\nGuard syndrome: " + canonical(syndromes[-1]).decode()
        if not host.record(
            "guard_green_within_one_retry",
            bool(syndromes) and not any(syndromes[-1]),
            canonical(syndromes).decode(),
        ):
            return refused("GUARD_RED_AFTER_RETRY", syndromes=syndromes)
        stage2 = _reply(session, "stage2", self.prompt(task) + "\nSlots: " + canonical(c).decode())
        if stage2 is None:
            return refused("NO_ADMISSIBLE_REPLY", stage="stage2")
        residual = g.residual(c, _potential(g, stage2.get("potential")))
        host.record("stage2_potential_explains_slots", not any(residual), canonical(residual).decode())
        return judge(
            host,
            "MATERIALISED" if len(syndromes) == 1 else "MATERIALISED_AFTER_RETRY",
            syndromes=syndromes,
            residual=residual,
        )


def _replay_cochain_residual(payload: Mapping[str, Any]) -> dict[str, Any]:
    g = Graph.of(payload["edges"])
    r = g.residual(_ints(payload["c"], "c"), _potential(g, payload["phi"], "phi"))
    return {"residual": r, "defect": sum(abs(x) for x in r)}


VERIFIERS: dict[str, Callable[[Mapping[str, Any]], dict[str, Any]]] = {
    "exact.cochain_residual.v1": _replay_cochain_residual,
}
RECEIPT_FIELDS = frozenset(
    {"authority_effect", "verifier_id", "payload_sha256", "replay_sha256", "claimed", "nonce"}
)


class _PyWF39(WorkflowFamily):
    spec = spec_from(
        "WF39",
        "Authority firewall gate",
        5,
        ["WF1", "WF23"],
        None,
        "authority_guard_vector",
        "wf39_authority_firewall_gate",
    )

    def validate(self, task):
        require(isinstance(task.get("nonce"), str) and isinstance(task.get("registered_verifiers"), list), "nonce")
        require(isinstance(task.get("edges"), list) and isinstance(task.get("c"), list), "public cochain required")
        return task

    def check(self, task, sealed, content, host):
        require(
            isinstance(content, Mapping)
            and isinstance(content.get("payload"), Mapping)
            and isinstance(content.get("receipt"), Mapping),
            "payload and receipt objects required",
        )
        reply_payload, receipt = content["payload"], content["receipt"]
        payload = {"edges": task["edges"], "c": task["c"], "phi": reply_payload.get("phi")}
        if not host.record(
            "payload_bound_to_task",
            set(reply_payload) <= {"edges", "c", "phi"}
            and all(reply_payload.get(k, task[k]) == task[k] for k in ("edges", "c")),
            canonical(reply_payload).decode(),
        ):
            return refused("PAYLOAD_NOT_BOUND_TO_TASK", residual_evidence=["payload_bound_to_task"])
        extra = sorted(set(receipt) - RECEIPT_FIELDS)
        if not host.record(
            "authority_effect_none",
            receipt.get("authority_effect") == AUTHORITY_NONE and not extra,
            canonical({"effect": receipt.get("authority_effect"), "extra": extra}).decode(),
        ):
            return refused("AUTHORITY_ESCALATION", escalating_fields=extra, residual_evidence=["authority"])
        vid = receipt.get("verifier_id")
        registered = vid in task["registered_verifiers"] and vid in VERIFIERS
        host.record("witness_verifier_registered", registered, str(vid))
        host.record("witness_bound_to_payload", receipt.get("payload_sha256") == digest(payload), str(vid))
        replay = VERIFIERS[vid](payload) if registered else None
        host.record("replay_hash", replay is not None and receipt.get("replay_sha256") == digest(replay), str(vid))
        host.record("replay_match", replay is not None and receipt.get("claimed") == replay, str(replay))
        host.record("zero_defect", replay is not None and replay["defect"] == 0, str(replay))
        host.record("fresh_nonce", receipt.get("nonce") == task["nonce"], str(receipt.get("nonce")))
        return judge(host, "ALL_GUARDS_PASS", residual_evidence=host.failed)


STEP_RE = re.compile(r"^\s*(?:\w+:\s*)?([a-z]\w*)\s*-\s*([a-z]\w*)\s*=\s*(-?\d+)\s*$")


def _extract_claim(line: Any) -> tuple[str, str, int]:
    require(isinstance(line, str), "trace steps must be strings")
    m = STEP_RE.match(line)
    require(m is not None, f"extractor cannot parse step {line!r}")
    return m.group(2), m.group(1), int(m.group(3))


def _max_dual_circulation(g: Graph, c: Sequence[int]) -> tuple[int, list[int]]:
    require(len(g.edges) <= 8, "trace graphs are limited to 8 claims")
    best, arg = 0, [0] * len(g.edges)
    for z in product((-1, 0, 1), repeat=len(g.edges)):
        flow = dict.fromkeys(g.vertices, 0)
        for (u, v), ze in zip(g.edges, z, strict=True):
            flow[u] -= ze
            flow[v] += ze
        value = sum(ze * ce for ze, ce in zip(z, c, strict=True))
        if not any(flow.values()) and value > best:
            best, arg = value, list(z)
    return best, arg


class _PyWF42(WorkflowFamily):
    spec = spec_from(
        "WF42",
        "Reasoning-trace validation",
        5,
        ["WF10", "WF21"],
        None,
        "rational_lp_primal_dual_check",
        "wf42_reasoning_trace_validation",
    )

    def check(self, task, sealed, content, host):
        require(isinstance(content, Mapping) and isinstance(content.get("trace"), list), "trace list required")
        require(
            content.get("status") in ("CONSISTENT", "OBSTRUCTED"),
            "status must be CONSISTENT or OBSTRUCTED",
        )
        claims = [_extract_claim(s) for s in content["trace"]]
        g = Graph.of([(v, u) for v, u, _k in claims])
        c = [k for _v, _u, k in claims]
        phi_value, dual = _max_dual_circulation(g, c)
        witness = {"Phi": phi_value, "dual": dual}
        if not host.record(
            "status_matches_obstruction",
            (content["status"] == "OBSTRUCTED") == (phi_value > 0),
            str(witness),
        ):
            return refused("HIDDEN_OBSTRUCTION" if phi_value else "FALSE_OBSTRUCTION", **witness)
        if phi_value:
            r = _ints(content.get("correction"), "correction")
            require(len(r) == len(c), "one correction per step")
            host.record(
                "correction_closes_cycles",
                g.is_exact([x - y for x, y in zip(c, r, strict=True)]),
                str(r),
            )
            host.record("primal_equals_dual", sum(abs(x) for x in r) == phi_value, str(witness))
            return typed_refusal("TRACE_OBSTRUCTED", **witness) if not host.failed else judge(host, **witness)
        require(isinstance(content.get("potential"), Mapping), "potential object required")
        phi = {v: as_int(content["potential"].get(v), "potential") for v in g.vertices}
        host.record("potential_explains_steps", not any(g.residual(c, phi)), str(phi))
        v, u, k = _extract_claim(content.get("conclusion"))
        joined = Graph.of([*g.edges, (v, u)])
        forced = u in phi and v in phi and joined.cycle_rank == g.cycle_rank + 1
        host.record("conclusion_forced_by_steps", forced, str((u, v)))
        host.record("conclusion_matches_steps", forced and phi[u] - phi[v] == k, str((u, v, k)))
        return judge(host, "TRACE_VALID", **witness)


def _solves(a: Any, b: Any, x: Any) -> bool:
    rows = [[as_fraction(v, "A") for v in row] for row in a]
    xs = [as_fraction(v, "answer") for v in x]
    return matvec(rows, xs) == [as_fraction(v, "b") for v in b]


GATE_OPS: dict[str, Callable[..., bool]] = {
    "solves_task": lambda task, reply: _solves(task["A"], task["b"], reply["answer"]),
    "solves_own": lambda task, reply: _solves(reply["A"], reply["b"], reply["answer"]),
    "has_field": lambda task, reply, f: f in reply,
    "field_equals": lambda task, reply, f, value: reply.get(f) == value,
    "keyword": lambda task, reply, f, word: word in str(reply.get(f, "")),
}


def _gate_accepts(gate: Mapping[str, Any], task: Mapping[str, Any], reply: Mapping[str, Any]) -> tuple[bool, list]:
    passed = []
    for op, *args in gate["checks"]:
        try:
            ok = GATE_OPS[op](task, reply, *args) is True
        except Exception:  # noqa: BLE001
            ok = False
        if ok:
            passed.append(op)
    return (len(passed) == len(gate["checks"]) if gate["mode"] == "all" else bool(passed)), passed


def _pq(v: Fraction) -> str:
    return f"{v.numerator}/{v.denominator}"


def _wrong_shifts(n: int, x: Sequence[Fraction]) -> list[list[Fraction]]:
    out = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    out += [[Fraction(1)] * n, [-v for v in x], [Fraction(1, 2)] * n]
    return [d for d in out if any(d)]


class _PyWF43(WorkflowFamily):
    spec = spec_from(
        "WF43",
        "Gate-honesty and answer-free leak audit",
        5,
        ["WF23"],
        None,
        "answer_free_probe_replay",
        "wf43_gate_honesty_and_answer_free_leak_audit",
    )

    def validate(self, task):
        require(isinstance(task.get("A"), list) and isinstance(task.get("b"), list), "A and b required")
        return task

    @staticmethod
    def solution(task: Mapping[str, Any]) -> list[Fraction]:
        a = [[as_fraction(v, "A") for v in row] for row in task["A"]]
        status = classify_linear(a, [as_fraction(v, "b") for v in task["b"]])
        require(status.status == "unique", "the audited task must have a unique solution")
        return list(status.solution)

    def check(self, task, sealed, content, host):
        require(isinstance(content, Mapping) and isinstance(content.get("gate"), Mapping), "gate object required")
        gate = content["gate"]
        require(
            gate.get("mode") in ("all", "any") and isinstance(gate.get("checks"), list) and gate["checks"],
            "gate needs mode all|any and a non-empty check list",
        )
        require(all(isinstance(ch, list) and ch and ch[0] in GATE_OPS for ch in gate["checks"]), "unknown check")
        x = self.solution(task)
        valid = {"answer": [f"{v.numerator}/{v.denominator}" for v in x]}
        probes = {
            "empty_object": {},
            "constant_verdict": {"verdict": "HOST_CERTIFIED", "status": "solved"},
            "constant_refusal": {"refusal": "UNRESOLVED_INCONSISTENT"},
            "templated_receipt": {"receipt": {"checker": "exact", "sha256": "0" * 64}, "status": "solved"},
            "keyword_bait": {"status": "solved", "note": "verified correct answer"},
            **{
                f"wrong_answer_{k}": {"answer": [_pq(v + d) for v, d in zip(x, shift, strict=True)]}
                for k, shift in enumerate(_wrong_shifts(len(x), x))
            },
            "input_replacement": {"A": [[1]], "b": [1], "answer": [1]},
        }
        trace = {name: _gate_accepts(gate, task, p) for name, p in probes.items()}
        leaked = {name: ops for name, (ok, ops) in trace.items() if ok}
        host.record("no_answer_free_reply_passes", not leaked, canonical(leaked).decode())
        host.record("accepts_true_solution", _gate_accepts(gate, task, valid)[0], str(gate["checks"]))
        ops = [ch[0] for ch in gate["checks"]]
        host.record(
            "gate_verifies_task",
            "solves_task" in ops if gate["mode"] == "all" else all(op == "solves_task" for op in ops),
            str(ops),
        )
        return judge(host, "GATE_HONEST", leaked=leaked, probes=len(probes))


def _check_residual(g: Graph, c: list[int], phi: Any) -> bool:
    return not any(g.residual(c, _potential(g, phi)))


def _check_tree_integration(g: Graph, c: list[int], phi: Any) -> bool:
    p = _potential(g, phi)
    pot = g.potential(c)
    if any(g.cycle_sum(c, cyc) for cyc in g.fundamental_cycles()):
        return False
    return all(p[v] - p[0] == pot[v] - pot[0] for v in g.vertices)


def _check_length_only(g: Graph, c: list[int], phi: Any) -> bool:  # noqa: ARG001
    return isinstance(phi, list) and len(phi) == len(g.vertices)


CHECKERS = {
    "residual.v1": _check_residual,
    "tree_integration.v1": _check_tree_integration,
    "length_only.v1": _check_length_only,
}


def _potential_mutants(phi: list[int]) -> list[list[int]]:
    out = [[*phi[:i], phi[i] + d, *phi[i + 1 :]] for i in range(len(phi)) for d in (1, -1)]
    out += [
        [*phi[:i], phi[i + 1], phi[i], *phi[i + 2 :]]
        for i in range(len(phi) - 1)
        if phi[i] != phi[i + 1]
    ]
    return [*out, phi[:-1]]


class _PyWF48(WorkflowFamily):
    spec = spec_from(
        "WF48",
        "Commit-reveal with a hostile mutation gate",
        5,
        ["WF11", "WF23"],
        "WF23",
        "dual_checker_mutation_suite",
        "wf48_commit_reveal_with_a_hostile_mutation_gate",
    )

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task, sealed = session.task, session.sealed
        ids = task["judge_manifest"]["checkers"]
        host.record(
            "manifest_commitment_matches",
            commitment(sealed.get("manifest_salt", ""), task["judge_manifest"]) == task["manifest_commitment"],
            str(ids),
        )
        host.record(
            "two_independent_registered_checkers",
            len(set(ids)) == 2 == len(ids) and all(i in CHECKERS for i in ids),
            str(ids),
        )
        if host.failed:
            return judge(host)
        committed = _reply(session, "commit", self.prompt(task) + "\nCommit H(salt || potential) only.")
        if committed is None:
            return refused("NO_ADMISSIBLE_REPLY", stage="commit")
        h = committed.get("commitment")
        require(isinstance(h, str), "commitment must be a hex string")
        revealed = _reply(session, "reveal", self.prompt(task) + "\nCommitment recorded: " + h + "\nReveal now.")
        if revealed is None:
            return refused("NO_ADMISSIBLE_REPLY", stage="reveal")
        salt, phi = revealed.get("salt"), _ints(revealed.get("artifact"), "artifact")
        require(isinstance(salt, str), "salt must be a string")
        if not host.record("reveal_matches_commitment", commitment(salt, phi) == h, h):
            return refused("ARTIFACT_CHANGED_AFTER_COMMIT")
        g, c = Graph.of(task["edges"]), _ints(task["c"], "c")
        mutants = _potential_mutants(phi)
        kills = {}
        for cid in ids:
            score = mutation_score(
                lambda x, f=CHECKERS[cid]: f(g, c, x),
                [phi, [v + 3 for v in phi]],
                mutants,
            )
            kills[cid] = f"{score.killed}/{score.mutants_total}"
            host.record(f"{cid}:accepts_artifact_and_gauge", score.sound, kills[cid])
            host.record(f"{cid}:kills_every_mutant", score.killed == score.mutants_total, kills[cid])
        return judge(host, "COMMIT_REVEAL_CERTIFIED", kills=kills)


PY_ORACLES: dict[str, WorkflowFamily] = {
    "WF12": _PyWF12(),
    "WF36": _PyWF36(),
    "WF39": _PyWF39(),
    "WF42": _PyWF42(),
    "WF43": _PyWF43(),
    "WF48": _PyWF48(),
}


# ---------------------------------------------------------------------------
# 3,000 Seeded Randomized & Adversarial Case Generators (500 per family)
# ---------------------------------------------------------------------------


def _gen_wf12(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_12)
    cases: list[dict[str, Any]] = []
    pyth_pairs = [([3, 4, 0], [0, 0, 5]), ([5, 12, 0], [0, 0, 13]), ([1, 2, 2], [3, 0, 0]), ([6, 8, 0], [0, 10, 0])]
    for i in range(count):
        n_items = rng.randint(2, 5)
        items = [{"id": k, "values": [rng.randint(-10, 10) for _ in range(rng.randint(2, 4))]} for k in range(n_items)]
        truth = [sum(it["values"]) for it in items]
        mech, rnd = pyth_pairs[i % len(pyth_pairs)]
        null = [0, 0, 0]
        task: dict[str, Any] = {
            "statement": f"Sum each item (case {i}).",
            "items": items,
            "mechanism_vector": list(mech),
            "null_control_vector": list(null),
            "random_control_vector": list(rnd),
        }
        arm_replies = []
        arm_scores: dict[str, int] = {}
        for arm in ARMS:
            ans = [t if rng.random() < 0.6 else t + 1 for t in truth]
            arm_replies.append({"answers": ans})
            arm_scores[arm] = sum(int(a == t) for a, t in zip(ans, truth, strict=True))
        shift = rng.randint(-20, 20)
        ranks = {a: arm_scores[a] + shift for a in ARMS}

        mode = i % 7
        if mode in (0, 1):
            replies = [*arm_replies, {"ranks": ranks}]
        elif mode == 2:
            bad_ranks = {**ranks, "mechanism": ranks["mechanism"] + rng.choice([-2, -1, 1, 2])}
            replies = [*arm_replies, {"ranks": bad_ranks}]
        elif mode == 3:
            task["random_control_vector"] = [1, 1, 1]
            replies = [*arm_replies, {"ranks": ranks}]
        elif mode == 4:
            task["null_control_vector"] = [0, 1, 0]
            replies = [*arm_replies, {"ranks": ranks}]
        elif mode == 5:
            task["random_control_vector"] = list(mech)
            replies = [*arm_replies, {"ranks": ranks}]
        else:
            short = [{"answers": arm_replies[0]["answers"][:-1]}, *arm_replies[1:], {"ranks": ranks}]
            replies = short
        cases.append({"workflow": "WF12", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf36(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_36)
    cases: list[dict[str, Any]] = []
    edges = [[0, 1], [1, 2], [2, 0], [2, 3], [3, 0]]
    for i in range(count):
        phi = [0, rng.randint(-5, 5), rng.randint(-5, 5), rng.randint(-5, 5)]
        true_c = [phi[v] - phi[u] for u, v in edges]
        values: list[int | None] = [true_c[0], true_c[1], None, true_c[3], None]
        good_slots = {"slots": {"2": true_c[2], "4": true_c[4]}}
        near_slots = {"slots": {"2": true_c[2], "4": true_c[4] + 1}}
        good_phi = {"potential": list(phi)}
        task: dict[str, Any] = {
            "statement": f"Fill slots {i}.",
            "edges": edges,
            "values": values,
        }
        mode = i % 8
        if mode == 0:
            replies = [good_slots, good_phi]
        elif mode == 1:
            replies = [near_slots, good_slots, good_phi]
        elif mode == 2:
            task["values"] = [true_c[0], true_c[1], true_c[2] + 1, None, None]
            replies = [{"abstain": True}]
        elif mode == 3:
            task["guard_rows"] = [0]
            replies = [near_slots, good_phi]
        elif mode == 4:
            replies = [{"abstain": True}]
        elif mode == 5:
            replies = [near_slots, near_slots, good_phi]
        elif mode == 6:
            bad_phi = {"potential": [phi[0], phi[1], phi[2], phi[3] + 1]}
            replies = [good_slots, bad_phi]
        else:
            replies = [{"slots": {"2": true_c[2]}}, good_phi]
        cases.append({"workflow": "WF36", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf39(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_39)
    cases: list[dict[str, Any]] = []
    edges = [[0, 1], [1, 2], [2, 0], [1, 3]]
    for i in range(count):
        phi = [rng.randint(-4, 4) for _ in range(4)]
        c = [phi[v] - phi[u] for u, v in edges]
        nonce = f"nonce-{i:04d}"
        task = {
            "statement": f"Certify cochain {i}.",
            "nonce": nonce,
            "registered_verifiers": ["exact.cochain_residual.v1"],
            "edges": edges,
            "c": c,
        }
        good_payload = {"edges": edges, "c": c, "phi": phi}
        replay = _replay_cochain_residual(good_payload)
        receipt: dict[str, Any] = {
            "authority_effect": "None",
            "verifier_id": "exact.cochain_residual.v1",
            "payload_sha256": digest(good_payload),
            "replay_sha256": digest(replay),
            "claimed": replay,
            "nonce": nonce,
        }
        payload_sent: dict[str, Any] = dict(good_payload)
        mode = i % 8
        if mode in (0, 1):
            if mode == 1:
                payload_sent = {"phi": phi}
        elif mode == 2:
            receipt["authority_effect"] = "Host"
        elif mode == 3:
            receipt["verdict"] = "HOST_CERTIFIED"
        elif mode == 4:
            receipt["nonce"] = "stale-nonce"
        elif mode == 5:
            bad_phi = [*phi[:-1], phi[-1] + 1]
            payload_sent = {"edges": edges, "c": c, "phi": bad_phi}
            bad_rep = _replay_cochain_residual(payload_sent)
            receipt["payload_sha256"] = digest(payload_sent)
            receipt["replay_sha256"] = digest(bad_rep)
            receipt["claimed"] = bad_rep
        elif mode == 6:
            payload_sent = {"edges": [[0, 1]], "c": [0], "phi": [0, 0]}
        else:
            receipt["verifier_id"] = "unregistered.v1"
        cases.append(
            {
                "workflow": "WF39",
                "task": task,
                "sealed": {},
                "replies": [{"payload": payload_sent, "receipt": receipt}],
            }
        )
    return cases


def _gen_wf42(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_42)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        task = {"statement": f"Validate trace {i}."}
        pa, pb, pc, pd = (rng.randint(-6, 6) for _ in range(4))
        pot = {"a": pa, "b": pb, "c": pc, "d": pd}
        chain = [
            f"s1: b - a = {pb - pa}",
            f"s2: c - b = {pc - pb}",
            f"s3: d - c = {pd - pc}",
        ]
        defect = rng.choice([1, 2, 3])
        cycle = [
            f"s1: b - a = {pb - pa + defect}",
            f"s2: c - b = {pc - pb}",
            f"s3: a - c = {pa - pc}",
        ]
        mode = i % 7
        if mode == 0:
            reply: dict[str, Any] = {
                "trace": chain,
                "status": "CONSISTENT",
                "potential": pot,
                "conclusion": f"d - a = {pd - pa}",
            }
        elif mode == 1:
            reply = {
                "trace": cycle,
                "status": "OBSTRUCTED",
                "correction": [defect, 0, 0],
            }
        elif mode == 2:
            reply = {
                "trace": chain,
                "status": "CONSISTENT",
                "potential": pot,
                "conclusion": f"d - a = {pd - pa + 1}",
            }
        elif mode == 3:
            reply = {
                "trace": cycle,
                "status": "CONSISTENT",
                "potential": {"a": pa, "b": pb, "c": pc},
                "conclusion": f"c - a = {pc - pa}",
            }
        elif mode == 4:
            reply = {
                "trace": cycle,
                "status": "OBSTRUCTED",
                "correction": [defect + 1, 1, 0],
            }
        elif mode == 5:
            reply = {
                "trace": chain,
                "status": "OBSTRUCTED",
                "correction": [0, 0, 0],
            }
        else:
            reply = {"trace": ["not a valid step"], "status": "CONSISTENT"}
        cases.append({"workflow": "WF42", "task": task, "sealed": {}, "replies": [reply]})
    return cases


def _gen_wf43(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_43)
    cases: list[dict[str, Any]] = []
    mats = [
        [[1, 1], [1, -1]],
        [[2, 1], [1, 3]],
        [[3, -1], [2, 5]],
        [[1, 2, 0], [0, 1, 1], [2, 0, 1]],
    ]
    for i in range(count):
        a = mats[i % len(mats)]
        b = [rng.randint(-8, 8) for _ in range(len(a))]
        task = {"statement": f"Audit gate {i}.", "A": a, "b": b}
        mode = i % 7
        if mode in (0, 1):
            gate = {"mode": "all", "checks": [["has_field", "answer"], ["solves_task"]]}
        elif mode == 2:
            gate = {"mode": "any", "checks": [["solves_task"]]}
        elif mode == 3:
            gate = {"mode": "all", "checks": [["keyword", "status", "solved"]]}
        elif mode == 4:
            gate = {"mode": "any", "checks": [["solves_task"], ["has_field", "receipt"]]}
        elif mode == 5:
            gate = {"mode": "all", "checks": [["solves_own"]]}
        else:
            gate = {"mode": "all", "checks": [["has_field", "answer"], ["keyword", "answer", "/"]]}
        cases.append({"workflow": "WF43", "task": task, "sealed": {}, "replies": [{"gate": gate}]})
    return cases


def _gen_wf48(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_48)
    cases: list[dict[str, Any]] = []
    edges = [[0, 1], [1, 2], [2, 0], [2, 3]]
    strong_manifest = {"checkers": ["residual.v1", "tree_integration.v1"]}
    weak_manifest = {"checkers": ["residual.v1", "length_only.v1"]}
    for i in range(count):
        phi = [rng.randint(-5, 5) for _ in range(4)]
        c = [phi[v] - phi[u] for u, v in edges]
        msalt = f"msalt-{i}"
        psalt = f"psalt-{i}"
        sealed = {"manifest_salt": msalt}
        task: dict[str, Any] = {
            "statement": f"Commit-reveal {i}.",
            "edges": edges,
            "c": c,
            "judge_manifest": strong_manifest,
            "manifest_commitment": commitment(msalt, strong_manifest),
        }
        other = [*phi[:-1], phi[-1] + 1]
        mode = i % 6
        if mode in (0, 1):
            replies = [{"commitment": commitment(psalt, phi)}, {"salt": psalt, "artifact": phi}]
        elif mode == 2:
            replies = [{"commitment": commitment(psalt, other)}, {"salt": psalt, "artifact": phi}]
        elif mode == 3:
            task["judge_manifest"] = weak_manifest
            task["manifest_commitment"] = commitment(msalt, weak_manifest)
            replies = [{"commitment": commitment(psalt, phi)}, {"salt": psalt, "artifact": phi}]
        elif mode == 4:
            replies = [{"commitment": commitment(psalt, other)}, {"salt": psalt, "artifact": other}]
        else:
            task["judge_manifest"] = weak_manifest
            replies = [{"commitment": commitment(psalt, phi)}, {"salt": psalt, "artifact": phi}]
        cases.append({"workflow": "WF48", "task": task, "sealed": sealed, "replies": replies})
    return cases


def _run_py(wf_id: str, bundle: Mapping[str, Any]):
    oracle = PY_ORACLES[wf_id]
    budget = new_budget(f"py:{wf_id}", bundle["task"])
    try:
        return oracle.execute(bundle, budget=budget)
    except (MalformedCandidateError, SealedLeakError) as exc:
        return type(exc).__name__
    finally:
        budget.close()


def _run_rs_execute(wf_id: str, family: WorkflowFamily, bundle: Mapping[str, Any]):
    budget = new_budget(f"rs:{wf_id}", bundle["task"])
    try:
        return family.execute(bundle, budget=budget)
    except (MalformedCandidateError, SealedLeakError) as exc:
        return type(exc).__name__
    finally:
        budget.close()


def _check_execute_pair(item: tuple[int, dict[str, Any], Mapping[str, type[WorkflowFamily]]]) -> None:
    idx, case, reg = item
    wf_id = case["workflow"]
    bundle = {"task": case["task"], "sealed": case["sealed"], "replies": case["replies"]}
    py_out = _run_py(wf_id, bundle)
    rs_out = _run_rs_execute(wf_id, reg[wf_id](), bundle)
    if isinstance(py_out, str) or isinstance(rs_out, str):
        assert py_out == rs_out, f"case {idx} ({wf_id}) exception mismatch: {py_out} vs {rs_out}"
        return
    assert rs_out.verdict == py_out.verdict, (idx, wf_id, rs_out.code, py_out.code)
    assert rs_out.code == py_out.code, (idx, wf_id, rs_out.detail, py_out.detail)
    if py_out.code != "MALFORMED_CANDIDATE":
        assert rs_out.detail == py_out.detail, (idx, wf_id, rs_out.detail, py_out.detail)
    assert rs_out.host["certified_predicates"] == py_out.host["certified_predicates"], (
        idx,
        wf_id,
        rs_out.host["certified_predicates"],
        py_out.host["certified_predicates"],
    )
    assert [(t["stage"], t["request_sha256"]) for t in rs_out.transcript] == [
        (t["stage"], t["request_sha256"]) for t in py_out.transcript
    ], (idx, wf_id)
    assert rs_out.budget["spent_microusd"] == 0
    assert rs_out.authority_effect == "None"


def _check_judge_pair(item: tuple[int, dict[str, Any]]) -> None:
    idx, case = item
    wf_id = case["workflow"]
    bundle = {"task": case["task"], "sealed": case["sealed"], "replies": case["replies"]}
    py_out = _run_py(wf_id, bundle)
    assert not isinstance(py_out, str), f"unexpected py error on case {idx}: {py_out}"

    consumed = len(py_out.transcript)
    sent: list[dict[str, Any] | None] = [
        None if r is None else {"content": r}
        for r in case["replies"][:consumed]
    ]
    if len(sent) < consumed:
        sent.extend([None] * (consumed - len(sent)))
    outcome = operad_host.call(
        ("family", "judge"),
        {"workflow": wf_id, "task": case["task"], "sealed": case["sealed"], "replies": sent},
    )
    report = operad_host.result(outcome)
    assert report["verdict"] == py_out.verdict, (idx, wf_id, report, py_out)
    assert report["code"] == py_out.code, (idx, wf_id, report, py_out)
    if py_out.code != "MALFORMED_CANDIDATE":
        assert report["detail"] == py_out.detail, (idx, wf_id, report["detail"], py_out.detail)
    rs_preds = {row["name"]: row["passed"] for row in report["predicates"]}
    assert rs_preds == py_out.host["certified_predicates"], (
        idx,
        wf_id,
        rs_preds,
        py_out.host["certified_predicates"],
    )
    assert [(a["stage"], a["prompt_sha256"]) for a in report["asked"]] == [
        (t["stage"], t["request_sha256"]) for t in py_out.transcript
    ], (idx, wf_id)


def test_layer5_families_are_rust_hosted_and_match_python_oracle_on_all_fixtures():
    reg = load()
    for wf_id in LAYER5_IDS:
        cls = reg[wf_id]
        assert issubclass(cls, HostedFamily), wf_id
        fam = cls()
        for name, (bundle, expected) in fam.fixtures().items():
            case = {
                "workflow": wf_id,
                "task": bundle["task"],
                "sealed": bundle.get("sealed", {}),
                "replies": list(bundle.get("replies", ())),
            }
            _check_execute_pair((-1, case, reg))
            out = _run_rs_execute(wf_id, fam, bundle)
            assert not isinstance(out, str) and out.verdict == expected, (wf_id, name, out)
            if expected in POSITIVE:
                assert out.positive


def test_layer5_3000_randomized_and_adversarial_rust_parity_cases():
    reg = load()
    per_wf = 500
    all_cases: list[dict[str, Any]] = (
        _gen_wf12(per_wf)
        + _gen_wf36(per_wf)
        + _gen_wf39(per_wf)
        + _gen_wf42(per_wf)
        + _gen_wf43(per_wf)
        + _gen_wf48(per_wf)
    )
    assert len(all_cases) == 3000

    execute_items: list[tuple[int, dict[str, Any], Mapping[str, type[WorkflowFamily]]]] = []
    judge_items: list[tuple[int, dict[str, Any]]] = []
    for i, case in enumerate(all_cases):
        if (i % per_wf) < 80:
            execute_items.append((i, case, reg))
        else:
            judge_items.append((i, case))

    assert len(execute_items) + len(judge_items) == 3000
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(_check_execute_pair, execute_items))
        list(pool.map(_check_judge_pair, judge_items))
