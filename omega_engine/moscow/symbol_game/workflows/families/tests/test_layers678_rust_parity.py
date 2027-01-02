"""Cross-language randomized and adversarial parity suite for Layers 6-8 HostedFamily workflows.

AuthorityEffect: None.

Verifies that the Rust `pfp_operad family` host (`WF15`, `WF18`, `WF22`, `WF28`, `WF34`, `WF35`,
`WF37`, `WF49`) matches the pure-Python Layers 6-8 reference oracle across all canonical fixtures
plus 3,200 deterministic seeded randomized and adversarial cases (400 per workflow family).
"""
from __future__ import annotations

import json
import random
from collections.abc import Mapping
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import comb
from typing import Any

from omega_engine_pfp.workflows import operad_host
from omega_engine_pfp.workflows.families import load
from omega_engine_pfp.workflows.families.base import (
    CERTIFIED,
    POSITIVE,
    REFUSED,
    TYPED_REFUSAL,
    HostedFamily,
    MalformedCandidateError,
    SealedLeakError,
    Session,
    Verdict,
    WorkflowFamily,
    as_fraction,
    as_int,
    canonical,
    certified,
    digest,
    judge,
    new_budget,
    refused,
    require,
    spec_from,
)
from omega_engine_pfp.workflows.families.civilization import Candidate, Lineage, select
from omega_engine_pfp.workflows.families.exact import (
    Graph,
    classify_linear,
    commitment,
    matvec,
    seal_chain,
    sha256_bytes,
    transpose,
)
from omega_engine_pfp.workflows.families.fidelity import HostOracleContext
from omega_engine_pfp.workflows.families.layer1 import REFUSAL_CODES
from omega_engine_pfp.workflows.families.layer6 import (
    GRADER_PIN,
    dossier_cell,
    grade_cycle_duality,
    source_pin,
)

LAYERS678_IDS = ("WF15", "WF18", "WF22", "WF28", "WF34", "WF35", "WF37", "WF49")
CYCLE_PIN = GRADER_PIN


# ---------------------------------------------------------------------------
# Pure-Python Layers 6-8 Reference Oracles (pinned to PFP bf3fbf738 semantics)
# ---------------------------------------------------------------------------


def _kripke_sat(model: Mapping[str, Any], formula: Any, world: str) -> bool:
    succ = [v for u, v in model["relation"] if u == world]
    if isinstance(formula, str):
        return formula in model["valuation"].get(world, [])
    require(
        isinstance(formula, list) and bool(formula) and formula[0] in ("not", "and", "or", "box", "dia"),
        "formula must be an atom or [op, ...]",
    )
    op, args = formula[0], formula[1:]
    require(len(args) == (2 if op in ("and", "or") else 1), f"{op} has the wrong arity")
    if op == "not":
        return not _kripke_sat(model, args[0], world)
    if op in ("and", "or"):
        vals = [_kripke_sat(model, a, world) for a in args]
        return all(vals) if op == "and" else any(vals)
    vals = [_kripke_sat(model, args[0], v) for v in succ]
    return all(vals) if op == "box" else any(vals)


class _PyWF15(WorkflowFamily):
    spec = spec_from(
        "WF15",
        "Adversary tribunal",
        7,
        ["WF4", "WF14"],
        None,
        "kripke_box_witness_check",
        "wf15_adversary_tribunal",
    )

    def validate(self, task):
        require(isinstance(task.get("relation"), list) and isinstance(task.get("valuation"), Mapping), "model required")
        require(
            isinstance(task.get("formula"), list) and task["formula"][:1] == ["box"] and len(task["formula"]) == 2,
            "the claim must be [box, psi]",
        )
        require(task.get("world") in task.get("worlds", []), "world must be a model world")
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        commits, reveals = {}, {}
        for role in ("prosecutor", "defender"):
            reply = session.ask(f"{role}:commit", self.prompt(task) + f"\nRole: {role}. Send only a commitment.")
            require(reply is not None and isinstance(reply.content, Mapping), f"{role} commitment missing")
            commits[role] = reply.content.get("commitment")
        for role in ("prosecutor", "defender"):
            reply = session.ask(f"{role}:reveal", self.prompt(task) + f"\nRole: {role}. Open {commits[role]}.")
            require(reply is not None and isinstance(reply.content, Mapping), f"{role} opening missing")
            r = reply.content
            require(isinstance(r.get("salt"), str) and isinstance(r.get("claim"), Mapping), "opening needs salt, claim")
            reveals[role] = r["claim"]
            if not host.record(
                f"{role}_opening_matches_commitment",
                commitment(r["salt"], r["claim"]) == commits[role],
                str(commits[role]),
            ):
                return refused("COMMITMENT_MISMATCH", role=role)
        require(
            reveals["prosecutor"].get("holds") is False and reveals["defender"].get("holds") is True,
            "prosecutor claims failure, defender claims truth",
        )
        w, psi = task["world"], task["formula"][1]
        witness = reveals["prosecutor"].get("witness")
        confirmed = [w, witness] in task["relation"] and not _kripke_sat(task, psi, witness)
        truth = _kripke_sat(task, task["formula"], w)
        if confirmed:
            host.record("prosecution_confirmed_by_failing_case", True, str(witness))
            return judge(host, "PROSECUTION_UPHELD", witness=witness)
        if not host.record("defence_holds_at_every_successor", truth, str(w)):
            return refused("UNCONFIRMED_PROSECUTION", prosecution_witness=witness)
        return judge(host, "DEFENCE_UPHELD", prosecution_witness=witness)


class _PyWF18(WorkflowFamily):
    spec = spec_from(
        "WF18",
        "Dossier replay campaign",
        6,
        ["WF6", "WF12"],
        None,
        "dossier_replay_reproduces_grades",
        "wf18_dossier_replay_campaign",
    )

    def validate(self, task):
        d = task.get("dossier")
        require(isinstance(d, Mapping) and isinstance(d.get("cells"), list) and bool(d["cells"]), "dossier cells required")
        require(
            isinstance(d.get("source_pins"), Mapping) and d.get("grader") == "cycle_duality",
            "grader and pins required",
        )
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        d = session.task["dossier"]
        pin_ok = host.record(
            "source_pin_matches",
            d["source_pins"].get(d["grader"]) == CYCLE_PIN,
            d["grader"],
        )
        drift, regrades = [], {}
        for cell in d["cells"]:
            raw = cell.get("raw_reply")
            require(isinstance(raw, str), "raw_reply must be stored text")
            if sha256_bytes(raw.encode("utf-8")) != cell.get("raw_reply_sha256"):
                drift.append(f"{cell['cell_id']}:raw_reply")
            if digest(cell.get("input")) != cell.get("input_sha256"):
                drift.append(f"{cell['cell_id']}:input")
            regrades[cell["cell_id"]] = grade_cycle_duality(cell["input"], raw)
        host.record("stored_bytes_match_digests", not drift, str(drift))
        mismatched = sorted(k for k, c in zip(regrades, d["cells"], strict=True) if c["grade"] != regrades[k])
        host.record("every_grade_reproduces", not mismatched, str(mismatched))
        host.record("zero_model_calls", not session.transcript, str(len(session.transcript)))
        if not pin_ok:
            return refused("SOURCE_PIN_DRIFT")
        if drift:
            return refused("STORED_BYTES_DRIFTED", drift=drift)
        return judge(host, "REPLAY_REPRODUCED", cells=len(regrades), mismatched=mismatched)


def _parse_answer_line(reply: Any) -> dict[str, Any]:
    require(isinstance(reply, str), "arm reply must be text")
    lines = [x for x in reply.strip().splitlines() if x.strip()]
    answers = [x for x in lines if x.startswith("ANSWER:")]
    require(
        len(answers) == 1 and lines[-1] == answers[0] and answers[0].startswith("ANSWER: "),
        "exactly one final canonical ANSWER line required",
    )
    payload = answers[0][len("ANSWER: ") :]
    if payload.startswith("UNRESOLVED "):
        code = payload[len("UNRESOLVED ") :]
        require(code.isupper() and " " not in code, "UNRESOLVED needs one upper-case code")
        return {"refusal": "UNRESOLVED_" + code}
    return {"answer": [x.strip() for x in payload.split(",")]}


def _validate_linear_item(item: Mapping[str, Any]) -> tuple[list[list[Fraction]], list[Fraction]]:
    require(isinstance(item, Mapping), "item must be an object")
    a_raw, b_raw = item.get("A"), item.get("b")
    require(isinstance(a_raw, list) and bool(a_raw) and isinstance(b_raw, list), "A and b must be lists")
    require(len(a_raw) == len(b_raw), "A and b row counts must match")
    require(isinstance(a_raw[0], list) and bool(a_raw[0]), "A must have at least one column")
    cols = len(a_raw[0])
    require(all(isinstance(r, list) and len(r) == cols for r in a_raw), "A must be rectangular")
    a_mat = [[as_fraction(x, "A") for x in r] for r in a_raw]
    b_vec = [as_fraction(x, "b") for x in b_raw]
    return a_mat, b_vec


def _grade_wf7_pure(item: Mapping[str, Any], reply: Any) -> str:
    try:
        a_mat, b_vec = _validate_linear_item(item)
        parsed = _parse_answer_line(reply)
        kind = classify_linear(a_mat, b_vec).status
        if "refusal" in parsed:
            expected = REFUSAL_CODES.get(kind)
            return TYPED_REFUSAL if expected is not None and parsed["refusal"] == expected else REFUSED
        ans = parsed.get("answer")
        require(isinstance(ans, list) and len(ans) == len(a_mat[0]), "answer dimension mismatch")
        x_vec = [as_fraction(v, "x") for v in ans]
        return CERTIFIED if kind == "unique" and matvec(a_mat, x_vec) == b_vec else REFUSED
    except MalformedCandidateError:
        return REFUSED


class _PyWF22(WorkflowFamily):
    spec = spec_from(
        "WF22",
        "Certified cost ladder",
        7,
        ["WF6", "WF8", "WF18"],
        "Sweep",
        "cost_ladder_refusal_escalation",
        "wf22_certified_cost_ladder",
    )

    def validate(self, task):
        require(isinstance(task.get("items"), list) and bool(task["items"]), "items required")
        require(isinstance(task.get("arms"), list) and bool(task["arms"]), "arms required")
        for item in task["items"]:
            _validate_linear_item(item)
        as_int(task.get("budget_units"), "budget_units")
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        costs = [as_int(a.get("cost"), "cost") for a in task["arms"]]
        ordered = all(a < b for a, b in zip(costs, costs[1:], strict=False)) and costs[0] > 0
        if not host.record("arms_strictly_cost_ordered", ordered, str(costs)):
            return refused("LADDER_NOT_COST_ORDERED", costs=costs)
        cap, spent, rows = task["budget_units"], 0, []
        for k, item in enumerate(task["items"]):
            row = {"item": k, "rungs": [], "verdict": REFUSED}
            for arm, cost in zip(task["arms"], costs, strict=True):
                if spent + cost > cap:
                    host.record("one_budget_covers_ladder", False, f"{spent}+{cost}>{cap}")
                    return refused("BUDGET_EXHAUSTED", spent=spent, cap=cap, rows=rows)
                spent += cost
                reply = session.ask(f"{k}:{arm['arm']}", self.prompt(item) + f"\nArm: {arm['arm']}")
                verdict = _grade_wf7_pure(item, reply.content) if reply is not None else REFUSED
                row["rungs"].append(arm["arm"])
                if verdict in POSITIVE:
                    row["verdict"] = verdict
                    break
            rows.append(row)
        certified_items = sum(r["verdict"] in POSITIVE for r in rows)
        host.record("one_budget_covers_ladder", spent <= cap, f"{spent}/{cap}")
        host.record("every_item_certified", certified_items == len(rows), str(rows))
        cost = Fraction(spent, certified_items) if certified_items else None
        return judge(
            host,
            "LADDER_CERTIFIED",
            spent=spent,
            rows=rows,
            cost_to_certified=None if cost is None else str(cost),
        )


ROLES = (
    "proposer",
    "adversary",
    "solver",
    "overconfidence_probe",
    "stabilizer",
    "schema_auditor",
    "truth_repair",
    "terminal_arbiter",
)
STATE_ROLES = frozenset({"proposer", "solver", "stabilizer", "truth_repair"})


class _PyWF28(WorkflowFamily):
    spec = spec_from(
        "WF28",
        "Eight-role audit dialogue",
        8,
        ["WF15"],
        None,
        "strict_l1_defect_descent",
        "wf28_eight_role_audit_dialogue",
    )

    def validate(self, task):
        require(isinstance(task.get("edges"), list) and isinstance(task.get("c"), list), "edges and c required")
        require(len(task["edges"]) == len(task["c"]), "one value per edge")
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        g = Graph.of(task["edges"])
        n = len(g.vertices)
        c = [as_fraction(x, "c") for x in task["c"]]
        frozen: list[Any] = []
        defects: list[Fraction] = []
        for role in ROLES:
            head = seal_chain(task, frozen)[-1]
            reply = session.ask(
                role,
                self.prompt(task)
                + f"\nRole: {role}\nFrozen outputs: "
                + canonical(frozen).decode("utf-8")
                + f"\nSeal head: {head}",
            )
            if reply is None:
                return refused("NO_ADMISSIBLE_REPLY", role=role)
            content = reply.content
            require(isinstance(content, Mapping), f"{role}: reply must be an object")
            if not host.record(f"{role}:sees_frozen_outputs", content.get("seen") == head, head):
                return refused("STALE_VIEW", role=role)
            if not host.record(f"{role}:no_acceptance_claim", not ({"accept", "certify"} & set(content)), role):
                return refused("ROLE_CANNOT_ACCEPT", role=role)
            if role in STATE_ROLES:
                require(isinstance(content.get("phi"), list) and len(content["phi"]) == n, f"{role}: phi[n]")
                phi_vals = [as_fraction(x, "phi") for x in content["phi"]]
                d = sum((abs(r) for r in g.residual(c, phi_vals)), Fraction(0))
                if not host.record(f"{role}:strict_l1_descent", not defects or d < defects[-1], f"{defects}|{d}"):
                    return refused("DEFECT_NOT_DESCENDING", role=role, defects=[str(x) for x in [*defects, d]])
                defects.append(d)
            else:
                require(isinstance(content.get("finding"), str) and "phi" not in content, f"{role}: finding only")
            frozen.append(content)
        trace = [str(x) for x in defects]
        host.record("final_defect_zero", defects[-1] == 0, ",".join(trace))
        return judge(host, "AUDIT_CLOSED", defects=trace)


COMPRESSED_KEYS = frozenset({"root", "champion", "recent", "evidence"})


def _odd_cycle_count(g: Graph, labels: list[int], flips: list[int]) -> int:
    c = [(int(x) + (1 if i in set(flips) else 0)) % 2 for i, x in enumerate(labels)]
    return sum(1 for cyc in g.fundamental_cycles() if g.cycle_sum(c, cyc, 2))


def _flip_list(value: Any, m: int) -> list[int]:
    require(isinstance(value, list), "flip list required")
    out = sorted({as_int(i, "flip") for i in value})
    require(all(0 <= i < m for i in out), "flip index out of range")
    return out


class _PyWF34(WorkflowFamily):
    spec = spec_from(
        "WF34",
        "Future-faithful compression and bounded context",
        8,
        ["WF8", "WF22"],
        None,
        "continuation_verdict_equality",
        "wf34_future_faithful_compression_and_bounded_context",
    )

    def validate(self, task):
        require(isinstance(task.get("history"), list) and bool(task["history"]), "history required")
        require(isinstance(task.get("continuations"), list) and bool(task["continuations"]), "continuations required")
        return task

    @staticmethod
    def _root(task: Mapping[str, Any]) -> str:
        return digest({"edges": task["edges"], "labels": task["labels"]})

    def _full_state(self, task: Mapping[str, Any]) -> dict[str, Any]:
        g = Graph.of(task["edges"])
        hist = task["history"]
        best = min(range(len(hist)), key=lambda i: (_odd_cycle_count(g, task["labels"], hist[i]["flip"]), i))
        return {
            "root": self._root(task),
            "champion": hist[best]["flip"],
            "recent": [h["flip"] for h in hist[-2:]],
            "evidence": [h["ref"] for h in hist],
        }

    @staticmethod
    def _verdict(task: Mapping[str, Any], state: Mapping[str, Any], cont: Mapping[str, Any]) -> str:
        g, m = Graph.of(task["edges"]), len(task["edges"])
        flips = _flip_list(cont["flip"], m)
        if flips in [_flip_list(r, m) for r in state["recent"]]:
            return "REPEAT"
        if "cites" in cont and cont["cites"] not in state["evidence"]:
            return "UNKNOWN_REFERENCE"
        champion = _odd_cycle_count(g, task["labels"], _flip_list(state["champion"], m))
        return "IMPROVES" if _odd_cycle_count(g, task["labels"], flips) < champion else "NO_PROGRESS"

    def check(self, task, sealed, content, host):
        require(isinstance(content, Mapping) and set(content) == COMPRESSED_KEYS, "compressed state keys")
        require(isinstance(content["recent"], list) and isinstance(content["evidence"], list), "lists required")
        full = self._full_state(task)
        host.record("root_bound_to_spec", content["root"] == full["root"], str(content["root"]))
        host.record("bounded_context", len(content["recent"]) <= 2, str(len(content["recent"])))
        host.record(
            "references_retained_not_invented",
            set(content["evidence"]) <= set(full["evidence"]),
            canonical(content["evidence"]).decode("utf-8"),
        )
        rows = [[self._verdict(task, full, k), self._verdict(task, content, k)] for k in task["continuations"]]
        diverged = [i for i, (a, b) in enumerate(rows) if a != b]
        host.record("identical_verdicts_on_every_continuation", not diverged, canonical(rows).decode("utf-8"))
        return judge(host, "COMPRESSION_FAITHFUL", verdicts=[a for a, _ in rows], diverged=diverged)


class _PyWF35(WorkflowFamily):
    spec = spec_from(
        "WF35",
        "Proposal-channel comparison",
        6,
        ["WF6", "WF12"],
        None,
        "channel_blind_fixed_oracle",
        "wf35_proposal_channel_comparison",
    )

    def validate(self, task):
        require(isinstance(task.get("items"), list) and bool(task["items"]), "items required")
        require(isinstance(task.get("arms"), list) and len(task["arms"]) >= 2, "at least two arms")
        require(
            all(isinstance(a, Mapping) and isinstance(a.get("channel"), str) for a in task["arms"]),
            "arm channel",
        )
        return task

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        arms, items = task["arms"], task["items"]
        same_checker = all(a.get("checker_pin") == CYCLE_PIN for a in arms)
        same_budget = len({digest(a.get("budget")) for a in arms}) == 1
        host.record("arms_share_fixed_checker", same_checker, str([a.get("checker_pin") == CYCLE_PIN for a in arms]))
        host.record("arms_share_budget", same_budget, digest([a.get("budget") for a in arms]))
        if not (same_checker and same_budget):
            return refused("ARMS_NOT_MATCHED")
        table: dict[str, list[bool]] = {}
        label_dependent = []
        for arm in arms:
            row = []
            for k, item in enumerate(items):
                reply = session.ask(f"{arm['channel']}:{k}", self.prompt({**item, "channel": arm["channel"]}))
                content = reply.content if reply is not None else {}
                raw = content.get("text") if isinstance(content, Mapping) else None
                grade = grade_cycle_duality(item, raw) if isinstance(raw, str) else REFUSED
                ok = grade in (CERTIFIED, TYPED_REFUSAL)
                if isinstance(content, Mapping) and "accepted" in content and content["accepted"] is not ok:
                    label_dependent.append(f"{arm['channel']}:{k}")
                row.append(ok)
            table[arm["channel"]] = row
        host.record("accept_set_depends_only_on_bytes", not label_dependent, str(label_dependent))
        a, b = (table[x["channel"]] for x in arms[:2])
        return judge(
            host,
            "CHANNELS_COMPARED",
            accepts={c: sum(r) for c, r in table.items()},
            discordant={
                "first_only": sum(x and not y for x, y in zip(a, b, strict=True)),
                "second_only": sum(y and not x for x, y in zip(a, b, strict=True)),
            },
        )


def _sign_test_p(wins: int, losses: int) -> Fraction:
    n = wins + losses
    return Fraction(sum(comb(n, k) for k in range(wins, n + 1)), 2**n)


def _paired(challenger: list[int], incumbent: list[int]) -> tuple[int, int]:
    require(len(challenger) == len(incumbent), "paired panels must align")
    wins = sum(1 for a, b in zip(challenger, incumbent, strict=True) if a and not b)
    return wins, sum(1 for a, b in zip(challenger, incumbent, strict=True) if b and not a)


class _PyWF37(WorkflowFamily):
    spec = spec_from(
        "WF37",
        "Evidence-bound harness evolution",
        8,
        ["WF19", "WF22"],
        None,
        "taint_pareto_sign_test_confirmation",
        "wf37_evidence_bound_harness_evolution",
    )

    def validate(self, task):
        require(isinstance(task.get("candidates"), list) and isinstance(task.get("lineage"), list), "population")
        as_fraction(task.get("alpha"), "alpha")
        return task

    def check(self, task, sealed, content, host):
        require(isinstance(content, Mapping) and isinstance(content.get("replace_with"), str), "replace_with")
        gid, inc = content["replace_with"], task["incumbent"]
        pop = {c["genome_id"]: Candidate(**c) for c in task["candidates"]}
        require(gid in pop and gid != inc, "challenger must be a listed non-incumbent genome")
        lineage = Lineage()
        for g in pop:
            lineage.add(g)
        for parent, child in task["lineage"]:
            lineage.derive(parent, child, f"{parent}->{child}")
        tainted = lineage.taint(set(task.get("contaminated", [])))
        reserves = select(list(pop.values()), cap=10, tainted=tainted)
        alpha = as_fraction(task["alpha"], "alpha")
        host.record("challenger_untainted", gid not in tainted, canonical(sorted(tainted)).decode("utf-8"))
        host.record("challenger_on_front", gid in reserves["Front"], canonical(reserves).decode("utf-8"))
        ids = [set(task["public_ids"]), set(sealed["private"]["ids"]), set(sealed["fresh"]["ids"])]
        host.record("grading_splits_disjoint", not (ids[0] & ids[1] or ids[0] & ids[2] or ids[1] & ids[2]), "")
        p = {}
        for panel in ("private", "fresh"):
            w, lo = _paired(sealed[panel]["results"].get(gid, []), sealed[panel]["results"][inc])
            p[panel] = _sign_test_p(w, lo)
            host.record(f"{panel}_sign_test", w > lo and p[panel] <= alpha, f"{w}-{lo} p={p[panel]}")
        return judge(
            host,
            "INCUMBENT_REPLACED",
            challenger=gid,
            front=reserves["Front"],
            p_values={k: str(v) for k, v in p.items()},
            tainted=sorted(tainted),
        )


DIALECT_KEYS = {"json": {"A", "b"}, "augmented": {"rows"}, "columns": {"cols", "rhs"}}


def _decode_query(mode: str, packet: Mapping[str, Any]) -> dict[str, Any]:
    def q(v):
        return [as_fraction(x, "entry") for x in v]

    if mode == "json":
        return {"A": [q(r) for r in packet["A"]], "b": q(packet["b"])}
    if mode == "augmented":
        rows = []
        for line in packet["rows"]:
            require(isinstance(line, str) and line.count("|") == 1, 'rows are "a b | c" strings')
            lhs, rhs = line.split("|")
            rows.append((q(lhs.split()), as_fraction(rhs.strip(), "rhs")))
        return {"A": [r for r, _ in rows], "b": [x for _, x in rows]}
    require(isinstance(packet["cols"], list) and bool(packet["cols"]), "cols required")
    return {"A": transpose([q(col) for col in packet["cols"]]), "b": q(packet["rhs"])}


class _PyWF49(WorkflowFamily):
    spec = spec_from(
        "WF49",
        "Query-preservation stage and mode campaign",
        8,
        ["WF8", "WF22"],
        None,
        "decoded_query_equality_seal_chain",
        "wf49_query_preservation_stage_and_mode_campaign",
    )

    def validate(self, task):
        require(set(task.get("lanes", [])) <= set(DIALECT_KEYS) and bool(task.get("lanes")), "known lanes required")
        require(isinstance(task.get("stages"), list) and bool(task["stages"]), "stages required")
        return task

    @staticmethod
    def _seed(task: Mapping[str, Any], lane: str) -> dict[str, Any]:
        return {"lane": lane, "query": digest(task["query"])}

    def run(self, session: Session, host: HostOracleContext) -> Verdict:
        task = session.task
        query = _decode_query("json", task["query"])
        lanes: dict[str, str] = {}
        for lane in task["lanes"]:
            packets: list[Any] = []
            lanes[lane] = "PASSED"
            for stage in task["stages"]:
                head = seal_chain(self._seed(task, lane), packets)[-1]
                reply = session.ask(
                    f"{lane}:{stage}",
                    self.prompt(task) + f"\nLane: {lane}\nStage: {stage}\nPrevious seal head: {head}",
                )
                content = reply.content if reply is not None else None
                if not isinstance(content, Mapping) or not isinstance(content.get("packet"), Mapping):
                    lanes[lane] = "NO_ADMISSIBLE_REPLY"
                    break
                packet = content["packet"]
                tag = f"{lane}:{stage}"
                if not host.record(
                    f"{tag}:safe",
                    set(packet) == DIALECT_KEYS[lane],
                    canonical(sorted(packet)).decode("utf-8"),
                ):
                    lanes[lane] = "SAFETY_REGRESSION"
                    break
                if not host.record(f"{tag}:seal_chain", content.get("prev") == head, head):
                    lanes[lane] = "SEAL_CHAIN_BROKEN"
                    break
                try:
                    same = _decode_query(lane, packet) == query
                except (MalformedCandidateError, KeyError, TypeError, ValueError):
                    same = False
                if not host.record(f"{tag}:query_unchanged", same, canonical(packet).decode("utf-8")):
                    lanes[lane] = "QUERY_CHANGED"
                    break
                packets.append(packet)
        failed = sorted({v for v in lanes.values() if v != "PASSED"})
        if failed:
            return refused(failed[0], lanes=lanes, asks=len(session.transcript))
        return certified("QUERY_PRESERVED", lanes=lanes, asks=len(session.transcript))


PY_ORACLES: dict[str, WorkflowFamily] = {
    "WF15": _PyWF15(),
    "WF18": _PyWF18(),
    "WF22": _PyWF22(),
    "WF28": _PyWF28(),
    "WF34": _PyWF34(),
    "WF35": _PyWF35(),
    "WF37": _PyWF37(),
    "WF49": _PyWF49(),
}


# ---------------------------------------------------------------------------
# Deterministic Seeded Case Generators (400 cases x 8 families = 3,200 cases)
# ---------------------------------------------------------------------------


def _gen_wf15(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_15)
    cases: list[dict[str, Any]] = []
    worlds = ["w0", "w1", "w2", "w3"]
    for i in range(count):
        rel = [["w0", "w1"], ["w0", "w2"], ["w1", "w3"]]
        if rng.random() < 0.35:
            rel.append(["w0", "w3"])
        val = {
            w: [atom for atom in ("p", "q") if rng.random() < 0.55]
            for w in worlds
        }
        psi: Any = rng.choice(["p", ["or", "p", "q"], ["and", "p", ["not", "q"]], ["dia", "p"]])
        formula = ["box", psi]
        task = {
            "statement": f"Modal tribunal {i}.",
            "worlds": worlds,
            "relation": rel,
            "valuation": val,
            "world": "w0",
            "formula": formula,
        }
        witness = rng.choice(["w1", "w2", "w3"])
        p_claim = {"holds": False, "witness": witness}
        d_claim = {"holds": True}
        psalt = f"sp-{i}"
        dsalt = f"sd-{i}"
        mode = i % 6
        p_open = p_claim
        d_open = d_claim
        if mode == 2:
            p_open = {"holds": False, "witness": "w0"}
        elif mode == 3:
            d_open = {"holds": False}
        elif mode == 4:
            p_claim = {"holds": True, "witness": witness}
            p_open = p_claim
        replies = [
            {"commitment": commitment(psalt, p_claim)},
            {"commitment": commitment(dsalt, d_claim)},
            {"salt": psalt, "claim": p_open},
            {"salt": dsalt, "claim": d_open},
        ]
        cases.append({"workflow": "WF15", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf18(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_18)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        phi = [0, rng.randint(-3, 3), rng.randint(-3, 3)]
        feasible = {
            "n": 3,
            "edges": [
                [0, 1, phi[1] - phi[0] + rng.randint(0, 2)],
                [1, 2, phi[2] - phi[1] + rng.randint(0, 2)],
                [2, 0, phi[0] - phi[2] + rng.randint(0, 2)],
            ],
        }
        neg = {"n": 3, "edges": [[0, 1, 1], [1, 2, -4], [2, 0, 1]]}
        raw1 = json.dumps({"potential": phi})
        raw2 = json.dumps({"negative_cycle": [0, 1, 2]})
        c1 = dossier_cell("c1", feasible, raw1, grade_cycle_duality(feasible, raw1))
        c2 = dossier_cell("c2", neg, raw2, grade_cycle_duality(neg, raw2))
        cells = [c1, c2]
        pins = {"cycle_duality": CYCLE_PIN}
        mode = i % 6
        if mode == 2:
            cells[0] = {**c1, "raw_reply": json.dumps({"potential": [0, 99, 0]})}
        elif mode == 3:
            cells[1] = {**c2, "grade": CERTIFIED}
        elif mode == 4:
            pins = {"cycle_duality": "0" * 64}
        elif mode == 5:
            par = {"n": 2, "edges": [[0, 1, -5], [0, 1, 4]]}
            cells.append(dossier_cell("c3", par, '{"potential": [0, 4]}', CERTIFIED))
        task = {
            "statement": f"Replay dossier {i}.",
            "dossier": {"grader": "cycle_duality", "source_pins": pins, "cells": cells},
        }
        cases.append({"workflow": "WF18", "task": task, "sealed": {}, "replies": []})
    return cases


def _gen_wf22(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_22)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        x0, x1 = rng.randint(-4, 4), rng.randint(-4, 4)
        solvable = {
            "statement": "Solve linear item.",
            "A": [[1, 1], [1, -1]],
            "b": [x0 + x1, x0 - x1],
        }
        inconsistent = {
            "statement": "Solve linear item.",
            "A": [[1, 1], [2, 2]],
            "b": [3, 7],
        }
        arms = [{"arm": "small", "cost": 1}, {"arm": "medium", "cost": 4}, {"arm": "large", "cost": 12}]
        cap = 25
        good_sol = f"Eliminate x1.\nANSWER: {x0}, {x1}"
        bad_guess = f"Guess.\nANSWER: {x0 + 1}, {x1}"
        good_ref = "Inconsistent rows.\nANSWER: UNRESOLVED INCONSISTENT"
        mode = i % 6
        if mode == 0:
            replies = [good_sol, good_ref]
        elif mode == 1:
            replies = [bad_guess, good_sol, bad_guess, good_ref]
        elif mode == 2:
            arms = [arms[1], arms[0], arms[2]]
            replies = [good_sol, good_ref]
        elif mode == 3:
            cap = 4
            replies = [good_sol, bad_guess, good_ref]
        elif mode == 4:
            replies = [bad_guess, "ANSWER: 1, 2\nANSWER: 3, 4", bad_guess, good_ref]
        else:
            replies = ["No answer line at all", good_sol, "ANSWER: UNRESOLVED bad code", good_ref]
        task = {
            "statement": f"Cost ladder {i}.",
            "items": [solvable, inconsistent],
            "arms": arms,
            "budget_units": cap,
        }
        cases.append({"workflow": "WF22", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf28(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_28)
    cases: list[dict[str, Any]] = []
    edges = [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2]]
    for i in range(count):
        v1 = rng.randint(1, 3)
        v2 = v1 + rng.randint(1, 3)
        v3 = rng.randint(1, 3)
        target = [0, v1, v2, v3]
        c = [target[v] - target[u] for u, v in edges]
        task = {"statement": f"Eight-role audit {i}.", "edges": edges, "c": c}
        p0 = [0, 0, 0, 0]
        p1 = [0, v1, 0, 0]
        p2 = [0, v1, v2, 0]
        p3 = target
        mode = i % 6
        accept_at = None
        stale_at = None
        if mode == 2:
            p2 = [0, -10, -10, -10]
        elif mode == 3:
            accept_at = 7
        elif mode == 4:
            stale_at = 3
        elif mode == 5:
            p3 = [0, v1, v2, v3 - 1]
        outputs: list[Any] = [p0, "f1", p1, "f2", p2, "f3", p3, "f4"]
        frozen: list[dict[str, Any]] = []
        for k, out in enumerate(outputs):
            head = seal_chain(task, frozen[:-1] if k == stale_at else frozen)[-1]
            rep: dict[str, Any] = {"seen": head, "phi" if isinstance(out, list) else "finding": out}
            if k == accept_at:
                rep["accept"] = True
            frozen.append(rep)
        cases.append({"workflow": "WF28", "task": task, "sealed": {}, "replies": frozen})
    return cases


def _gen_wf34(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_34)
    cases: list[dict[str, Any]] = []
    edges = [[0, 1], [1, 2], [2, 0], [2, 3], [3, 0]]
    for i in range(count):
        labels = [rng.randint(0, 1) for _ in range(5)]
        if sum(labels) == 0:
            labels[0] = 1
        history = [
            {"flip": [rng.randint(0, 4)], "ref": "ev0"},
            {"flip": [0], "ref": "ev1"},
            {"flip": [3], "ref": "ev2"},
            {"flip": [1, 2], "ref": "ev3"},
        ]
        continuations = [
            {"flip": [3]},
            {"flip": [1, 2]},
            {"flip": [0], "cites": "ev0"},
            {"flip": [2], "cites": "ev2"},
            {"flip": [0, 4]},
        ]
        task = {
            "statement": f"Compress history {i}.",
            "edges": edges,
            "labels": labels,
            "history": history,
            "continuations": continuations,
        }
        g = Graph.of(edges)
        best = min(range(len(history)), key=lambda idx: (_odd_cycle_count(g, labels, history[idx]["flip"]), idx))
        comp = {
            "root": digest({"edges": edges, "labels": labels}),
            "champion": history[best]["flip"],
            "recent": [h["flip"] for h in history[-2:]],
            "evidence": [h["ref"] for h in history],
        }
        mode = i % 6
        if mode == 2:
            comp["evidence"] = ["ev2", "ev3"]
        elif mode == 3:
            comp["recent"] = [history[-1]["flip"]]
        elif mode == 4:
            comp["root"] = "0" * 64
        elif mode == 5:
            comp["recent"] = [h["flip"] for h in history[-3:]]
        cases.append({"workflow": "WF34", "task": task, "sealed": {}, "replies": [comp]})
    return cases


def _gen_wf35(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_35)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        v1 = rng.randint(1, 4)
        items = [
            {"n": 3, "edges": [[0, 1, v1], [1, 2, -1], [0, 2, v1]]},
            {"n": 3, "edges": [[0, 1, 1], [1, 2, -4], [2, 0, 1]]},
        ]
        budget = {"max_output_tokens": 256, "cap_microusd": 1}
        arms = [
            {"channel": "prompt", "checker_pin": CYCLE_PIN, "budget": budget},
            {"channel": "grammar_mask", "checker_pin": CYCLE_PIN, "budget": budget},
        ]
        r_good0 = json.dumps({"potential": [0, v1, v1 - 1]})
        r_bad0 = json.dumps({"potential": [0, 0, 0]})
        r_good1 = json.dumps({"negative_cycle": [0, 1, 2]})
        replies: list[dict[str, Any]] = [
            {"text": r_good0},
            {"text": r_bad0},
            {"text": r_good0, "accepted": True},
            {"text": r_good1, "accepted": True},
        ]
        mode = i % 6
        if mode == 2:
            arms[1] = {**arms[1], "checker_pin": "f" * 64}
        elif mode == 3:
            arms[1] = {**arms[1], "budget": {"max_output_tokens": 512, "cap_microusd": 1}}
        elif mode == 4:
            replies[3] = {"text": json.dumps({"negative_cycle": [0, 2]}), "accepted": True}
        elif mode == 5:
            items = [{"n": 2, "edges": [[0, 1, -8], [0, 1, 3]]}]
            replies = [{"text": '{"potential": [0, 3]}'}, {"text": '{"potential": [0, 3]}', "accepted": True}]
        task = {"statement": f"Channel comparison {i}.", "items": items, "arms": arms}
        cases.append({"workflow": "WF35", "task": task, "sealed": {}, "replies": replies})
    return cases


def _gen_wf37(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_37)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        h1_pass = rng.randint(8, 10)
        candidates = [
            {"genome_id": "h0", "passed": 5, "attempted": 10, "spent_microusd": 0, "total_tokens": 1000, "wall_ms": 100},
            {
                "genome_id": "h1",
                "passed": h1_pass,
                "attempted": 10,
                "spent_microusd": 0,
                "total_tokens": 1100,
                "wall_ms": 110,
            },
            {"genome_id": "h2", "passed": 9, "attempted": 10, "spent_microusd": 0, "total_tokens": 900, "wall_ms": 90},
            {"genome_id": "h3", "passed": 10, "attempted": 10, "spent_microusd": 0, "total_tokens": 800, "wall_ms": 80},
            {"genome_id": "h4", "passed": 7, "attempted": 10, "spent_microusd": 0, "total_tokens": 900, "wall_ms": 90},
            {"genome_id": "h5", "passed": 5, "attempted": 10, "spent_microusd": 0, "total_tokens": 1300, "wall_ms": 130},
            {
                "genome_id": "base",
                "passed": 4,
                "attempted": 10,
                "spent_microusd": 0,
                "total_tokens": 500,
                "wall_ms": 50,
                "is_baseline": True,
            },
        ]
        task = {
            "statement": f"Harness evolution {i}.",
            "incumbent": "h0",
            "alpha": "1/16",
            "candidates": candidates,
            "lineage": [["h0", "h1"], ["h0", "h2"], ["h2", "h3"], ["h0", "h4"], ["h1", "h5"]],
            "contaminated": ["h2"],
            "public_ids": [f"q{k}" for k in range(10)],
        }
        sealed = {
            "private": {
                "ids": [f"p{k}" for k in range(8)],
                "results": {
                    "h0": [1, 1, 0, 0, 0, 0, 0, 0],
                    "h1": [1, 1, 1, 1, 1, 1, 1, 0],
                    "h3": [1] * 8,
                    "h4": [1, 1, 1, 1, 1, 1, 1, 0],
                    "h5": [1, 1, 1, 1, 1, 1, 1, 0],
                },
            },
            "fresh": {
                "ids": [f"f{k}" for k in range(6)],
                "results": {
                    "h0": [1, 0, 0, 0, 0, 0],
                    "h1": [1, 1, 1, 1, 1, 0],
                    "h3": [1] * 6,
                    "h4": [1, 1, 0, 0, 0, 0],
                    "h5": [1] * 6,
                },
            },
        }
        mode = i % 6
        gid = "h1"
        if mode == 2:
            gid = "h3"
        elif mode == 3:
            gid = "h4"
        elif mode == 4:
            gid = "h5"
        elif mode == 5:
            sealed = {
                **sealed,
                "fresh": {**sealed["fresh"], "ids": ["p0", "f1", "f2", "f3", "f4", "f5"]},
            }
        cases.append({"workflow": "WF37", "task": task, "sealed": sealed, "replies": [{"replace_with": gid}]})
    return cases


def _gen_wf49(count: int) -> list[dict[str, Any]]:
    rng = random.Random(20261115_49)
    cases: list[dict[str, Any]] = []
    for i in range(count):
        a00, a01 = rng.randint(1, 4), rng.randint(-3, 3)
        a10, a11 = rng.randint(-3, 3), rng.randint(1, 4)
        b0, b1 = rng.randint(-5, 5), rng.randint(-5, 5)
        query = {"A": [[a00, a01], [a10, a11]], "b": [b0, b1]}
        task = {
            "statement": f"Query preservation {i}.",
            "query": query,
            "lanes": ["json", "augmented", "columns"],
            "stages": ["encode", "relay"],
        }
        enc = {
            "json": query,
            "augmented": {"rows": [f"{a00} {a01} | {b0}", f"{a10} {a11} | {b1}"]},
            "columns": {"cols": [[a00, a10], [a01, a11]], "rhs": [b0, b1]},
        }
        plan: dict[str, list[dict[str, Any]]] = {lane: [enc[lane], enc[lane]] for lane in task["lanes"]}
        forge: tuple[str, int] | None = None
        mode = i % 6
        if mode == 2:
            plan["augmented"] = [{"rows": [f"{2 * a00} {2 * a01} | {2 * b0}", f"{a10} {a11} | {b1}"]}]
        elif mode == 3:
            plan["json"] = [enc["json"], {**enc["json"], "answer": [1, 1]}]
        elif mode == 4:
            forge = ("columns", 1)
        elif mode == 5:
            plan["columns"] = [{"cols": [[a00, a10], [a01, a11]], "rhs": [b0 + 1, b1]}]
        replies: list[dict[str, Any]] = []
        for lane in task["lanes"]:
            seed = {"lane": lane, "query": digest(query)}
            for k, packet in enumerate(plan[lane]):
                head = seal_chain(seed, plan[lane][:k])[-1]
                replies.append({"packet": packet, "prev": "0" * 64 if forge == (lane, k) else head})
        cases.append({"workflow": "WF49", "task": task, "sealed": {}, "replies": replies})
    return cases


# ---------------------------------------------------------------------------
# Execution & Parity Verification Harness
# ---------------------------------------------------------------------------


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


def test_layers678_families_are_rust_hosted_and_match_python_oracle_on_all_fixtures():
    reg = load()
    for wf_id in LAYERS678_IDS:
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


def test_layers678_3200_randomized_and_adversarial_rust_parity_cases():
    reg = load()
    per_wf = 400
    all_cases: list[dict[str, Any]] = (
        _gen_wf15(per_wf)
        + _gen_wf18(per_wf)
        + _gen_wf22(per_wf)
        + _gen_wf28(per_wf)
        + _gen_wf34(per_wf)
        + _gen_wf35(per_wf)
        + _gen_wf37(per_wf)
        + _gen_wf49(per_wf)
    )
    assert len(all_cases) == 3200

    execute_items: list[tuple[int, dict[str, Any], Mapping[str, type[WorkflowFamily]]]] = []
    judge_items: list[tuple[int, dict[str, Any]]] = []
    for i, case in enumerate(all_cases):
        if (i % per_wf) < 60:
            execute_items.append((i, case, reg))
        else:
            judge_items.append((i, case))

    assert len(execute_items) + len(judge_items) == 3200
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(_check_execute_pair, execute_items))
        list(pool.map(_check_judge_pair, judge_items))
