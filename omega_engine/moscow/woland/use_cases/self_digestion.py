"""Self-digestion: mine finished runs for reusable operads, admitted only by host replay.

A pass is one model call over a compact view of one run (EPIC-OE-WOLAND-005 S2). Its reply is
a proposal. The host admits a candidate only when, over the whole retained corpus, its detector
matches every cited observation, the predicted outcome follows wherever the detector fires, the
detector does not fire in every run, and at least two distinct runs support it (S3). A candidate
seen in one run stays a candidate. Detectors and outcomes range only over facts the host wrote,
plus regular expressions over finding text, so admission replays the record; it does not rerun
old checks and does not show that the attached guidance helps.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

OUTCOMES = ("SEAT_BLOCKED", "FAILURE_CODE", "HOST_CHECK_FAILED", "REPLY_REPAIRED", "NATIVE_GATES_NOT_ALL_PASS")
KINDS = ("rule", "anti_pattern", "helpful_pattern")
MAX_PASSES = 5
MIN_SUPPORT_RUNS = 2
_ID = re.compile(r"^[a-z][a-z0-9-]{2,55}$")
_TEXT = {"description": 110, "summary": 600, "failed_claim": 1200, "cause": 1200, "correction": 1200,
         "applicability": 800, "exceptions": 800, "guidance": 900}


@dataclass(frozen=True)
class ObservationFact:
    index: int
    role: str
    blocked: bool
    failure_code: str | None
    check_exit: int | None
    reply_repaired: bool
    native_all_pass: bool | None
    findings: tuple[str, ...]
    summary: str


@dataclass(frozen=True)
class RunFacts:
    run_id: str
    bundle: str
    objective: str
    executor: str | None
    observations: tuple[ObservationFact, ...]

    def ref(self, index: int) -> str:
        return f"{self.run_id}#{index}"

    @property
    def has_signal(self) -> bool:
        """Worth a pass: something failed, blocked or was found."""
        return any(o.blocked or o.failure_code or o.findings or o.reply_repaired
                   or (o.check_exit not in (None, 0)) or o.native_all_pass is False
                   for o in self.observations)


def _observation(index: int, raw: dict) -> ObservationFact:
    meta = raw.get("metadata") or {}
    check = raw.get("check") if isinstance(raw.get("check"), dict) else None
    native = meta.get("native_gate_summary") if isinstance(meta.get("native_gate_summary"), dict) else {}
    exit_status = check.get("exit_status") if check else None
    repairs = meta.get("reply_repairs_used")
    return ObservationFact(index=index, role=str(meta.get("role_id") or ""), blocked=raw.get("blocked") is True,
        failure_code=meta.get("failure_code") if type(meta.get("failure_code")) is str else None,
        check_exit=exit_status if type(exit_status) is int else None,
        reply_repaired=type(repairs) is int and repairs > 0,
        native_all_pass=native.get("all_pass") if type(native.get("all_pass")) is bool else None,
        findings=tuple(str(item) for item in raw.get("findings") or ()),
        summary=str(raw.get("summary") or ""))


def load_bundle(path: Path) -> RunFacts | None:
    """Teamwork bundles keep observations in retained_context; report bundles in source_history."""
    summary = json.loads((path / "summary.json").read_text(encoding="utf-8"))
    context = summary.get("retained_context") or summary.get("source_history") or {}
    observations = context.get("observations") or []
    if not observations:
        return None
    run_id = context.get("run_id") or path.name.split("-")[0]
    return RunFacts(run_id=str(run_id), bundle=path.name, objective=str(context.get("objective") or ""),
        executor=context.get("executor"),
        observations=tuple(_observation(i, raw) for i, raw in enumerate(observations)))


def load_corpus(runs_root: Path) -> tuple[RunFacts, ...]:
    """One record per run id: the bundle with the most observations (ddc_complete over ddc_store).

    Report bundles that reuse a short id ("ide-pfp", "original") are distinct runs; their folder
    name keeps them apart.
    """
    chosen: dict[str, RunFacts] = {}
    for path in sorted(p for p in runs_root.iterdir() if (p / "summary.json").is_file()):
        facts = load_bundle(path)
        if facts is None:
            continue
        key = facts.run_id if len(facts.run_id) == 32 else path.name
        facts = RunFacts(key, facts.bundle, facts.objective, facts.executor, facts.observations)
        if key not in chosen or len(facts.observations) > len(chosen[key].observations):
            chosen[key] = facts
    return tuple(chosen[key] for key in sorted(chosen))


def corpus_sha256(corpus: tuple[RunFacts, ...]) -> str:
    return hashlib.sha256(json.dumps([(r.run_id, r.bundle, len(r.observations)) for r in corpus],
        separators=(",", ":")).encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class Detector:
    role: str | None = None
    failure_code: str | None = None
    blocked: bool | None = None
    check_failed: bool | None = None
    reply_repaired: bool | None = None
    native_all_pass: bool | None = None
    finding_regex: str | None = None

    def matches(self, o: ObservationFact) -> bool:
        if self.role is not None and o.role != self.role:
            return False
        if self.failure_code is not None and o.failure_code != self.failure_code:
            return False
        if self.blocked is not None and o.blocked != self.blocked:
            return False
        if self.check_failed is not None and (o.check_exit not in (None, 0)) != self.check_failed:
            return False
        if self.reply_repaired is not None and o.reply_repaired != self.reply_repaired:
            return False
        if self.native_all_pass is not None and o.native_all_pass is not self.native_all_pass:
            return False
        if self.finding_regex is not None:
            pattern = re.compile(self.finding_regex, re.IGNORECASE)
            return any(pattern.search(text[:2000]) for text in o.findings)
        return True

    def to_dict(self) -> dict:
        return {key: value for key, value in self.__dict__.items() if value is not None}


@dataclass(frozen=True)
class Outcome:
    kind: str
    failure_code: str | None = None

    def holds_after(self, run: RunFacts, index: int) -> bool:
        """The consequence must follow the trigger, so a detector cannot predict itself."""
        later = run.observations[index + 1:]
        if self.kind == "SEAT_BLOCKED":
            return any(o.blocked for o in later)
        if self.kind == "FAILURE_CODE":
            return any(o.failure_code and self.failure_code in (None, o.failure_code) for o in later)
        if self.kind == "HOST_CHECK_FAILED":
            return any(o.check_exit not in (None, 0) for o in later)
        if self.kind == "REPLY_REPAIRED":
            return any(o.reply_repaired for o in later)
        return any(o.native_all_pass is False for o in later)

    def to_dict(self) -> dict:
        return {"kind": self.kind, **({"failure_code": self.failure_code} if self.failure_code else {})}


@dataclass(frozen=True)
class Candidate:
    operad_id: str
    kind: str
    seats: tuple[str, ...]
    detector: Detector
    outcome: Outcome
    evidence: tuple[str, ...]
    text: dict[str, str]


def _string(value: Any, name: str, limit: int) -> str:
    if type(value) is not str or not value.strip() or len(value) > limit:
        raise ValueError(f"CANDIDATE_FIELD_REFUSED: {name}")
    return value.strip()


def _optional(raw: dict, key: str, kind: type) -> Any:
    value = raw.get(key)
    if value is None:
        return None
    if type(value) is not kind:
        raise ValueError(f"DETECTOR_FIELD_REFUSED: {key}")
    return value


def parse_detector(raw: Any) -> Detector:
    if type(raw) is not dict or set(raw) - set(Detector.__dataclass_fields__):
        raise ValueError("DETECTOR_REFUSED")
    detector = Detector(**{key: _optional(raw, key, bool if key in ("blocked", "check_failed",
        "reply_repaired", "native_all_pass") else str) for key in Detector.__dataclass_fields__})
    if detector.finding_regex is not None:
        if len(detector.finding_regex) > 200:
            raise ValueError("REGEX_REFUSED: too long")
        try:
            re.compile(detector.finding_regex)
        except re.error as error:
            raise ValueError("REGEX_REFUSED: " + str(error)) from error
    if not any(value is not None for key, value in detector.__dict__.items() if key != "role"):
        raise ValueError("DETECTOR_REFUSED: a role alone is not a detector")
    return detector


def parse_candidate(raw: Any, roles: frozenset[str]) -> Candidate:
    if type(raw) is not dict:
        raise ValueError("CANDIDATE_REFUSED")
    operad_id = raw.get("operad_id")
    if type(operad_id) is not str or not _ID.match(operad_id):
        raise ValueError("CANDIDATE_FIELD_REFUSED: operad_id")
    if raw.get("kind") not in KINDS:
        raise ValueError("CANDIDATE_FIELD_REFUSED: kind")
    seats = raw.get("seats")
    if type(seats) is not list or not seats or any(type(s) is not str or s not in roles for s in seats):
        raise ValueError("CANDIDATE_FIELD_REFUSED: seats")
    outcome = raw.get("outcome")
    if type(outcome) is not dict or outcome.get("kind") not in OUTCOMES:
        raise ValueError("CANDIDATE_FIELD_REFUSED: outcome")
    code = outcome.get("failure_code")
    if code is not None and (type(code) is not str or outcome["kind"] != "FAILURE_CODE"):
        raise ValueError("CANDIDATE_FIELD_REFUSED: outcome.failure_code")
    evidence = raw.get("evidence")
    if type(evidence) is not list or not 1 <= len(evidence) <= 8 or any(type(e) is not str for e in evidence):
        raise ValueError("CANDIDATE_FIELD_REFUSED: evidence")
    text = {name: _string(raw.get(name), name, limit) for name, limit in _TEXT.items()}
    return Candidate(operad_id, raw["kind"], tuple(dict.fromkeys(seats)), parse_detector(raw.get("detector")),
        Outcome(outcome["kind"], code), tuple(dict.fromkeys(evidence)), text)


@dataclass(frozen=True)
class Verdict:
    status: str  # ADMITTED | CANDIDATE | REJECTED
    reason: str
    support_runs: tuple[str, ...] = ()
    counterexamples: tuple[str, ...] = ()
    fires_in: int = 0


def first_match(detector: Detector, run: RunFacts) -> int | None:
    return next((o.index for o in run.observations if detector.matches(o)), None)


def validate(candidate: Candidate, corpus: tuple[RunFacts, ...], known: tuple[tuple[str, dict, dict], ...]) -> Verdict:
    """Host replay over the whole corpus; ``known`` holds (id, detector, outcome) already recorded."""
    by_id = {run.run_id: run for run in corpus}
    for ref in candidate.evidence:
        run_id, _, index = ref.partition("#")
        run = by_id.get(run_id)
        if run is None or not index.isdigit() or int(index) >= len(run.observations):
            return Verdict("REJECTED", "EVIDENCE_REF_UNKNOWN: " + ref)
        if not candidate.detector.matches(run.observations[int(index)]):
            return Verdict("REJECTED", "DETECTOR_MISSES_EVIDENCE: " + ref)
        if not candidate.outcome.holds_after(run, int(index)):
            return Verdict("REJECTED", "OUTCOME_ABSENT_AT_EVIDENCE: " + ref)
    fired = [(run, first_match(candidate.detector, run)) for run in corpus]
    fired = [(run, index) for run, index in fired if index is not None]
    if len(fired) == len(corpus):
        return Verdict("REJECTED", "VACUOUS: the detector fires in every run", fires_in=len(fired))
    counter = tuple(run.run_id for run, index in fired if not candidate.outcome.holds_after(run, index))
    support = tuple(run.run_id for run, index in fired if run.run_id not in counter)
    if counter:
        return Verdict("REJECTED", "COUNTEREXAMPLE: fires without the outcome", support, counter, len(fired))
    signature = (candidate.detector.to_dict(), candidate.outcome.to_dict())
    for operad_id, detector, outcome in known:
        if operad_id == candidate.operad_id or (detector, outcome) == signature:
            return Verdict("REJECTED", "DUPLICATE: " + operad_id, support, fires_in=len(fired))
    if len(support) < MIN_SUPPORT_RUNS:
        return Verdict("CANDIDATE", "SINGLE_RUN_SUPPORT", support, fires_in=len(fired))
    return Verdict("ADMITTED", "HOST_REPLAY_CONSISTENT", support, fires_in=len(fired))


def should_stop(pass_index: int, admitted_this_pass: int) -> bool:
    """S4: five passes at most, or a fixed point once a pass admits nothing new."""
    return pass_index + 1 >= MAX_PASSES or admitted_this_pass == 0


def outcome_base_rates(corpus: tuple[RunFacts, ...]) -> dict[str, int]:
    """Runs in which each outcome occurs at all, so a pass can see which outcomes are rare."""
    return {kind: sum(Outcome(kind).holds_after(run, -1) for run in corpus) for kind in OUTCOMES}


def pass_view(run: RunFacts, *, max_findings: int = 8, finding_chars: int = 300) -> dict:
    """The compact record a pass reads; every fact keeps its exact ``ref`` for citation."""
    rows = []
    for o in run.observations:
        row = {"ref": run.ref(o.index), "role": o.role}
        for key in ("blocked", "reply_repaired"):
            if getattr(o, key):
                row[key] = True
        for key in ("failure_code", "check_exit", "native_all_pass"):
            if getattr(o, key) is not None:
                row[key] = getattr(o, key)
        if o.findings:
            row["findings"] = [text[:finding_chars] for text in o.findings[:max_findings]]
        if o.summary and len(row) > 2:
            row["summary"] = o.summary[:200]
        rows.append(row)
    return {"run_id": run.run_id, "objective": run.objective[:400], "executor": run.executor, "observations": rows}


def families(corpus: tuple[RunFacts, ...], *, max_bytes: int = 40_000) -> tuple[tuple[RunFacts, ...], ...]:
    """Prompt families: eligible runs grouped by executor and packed into bounded multi-run views.

    A pass that sees several related runs can propose a pattern that recurs, which is what the
    two-run admission rule asks for; a single run view cannot show recurrence.
    """
    groups: list[tuple[RunFacts, ...]] = []
    eligible = sorted((run for run in corpus if run.has_signal), key=lambda r: (str(r.executor), r.objective, r.run_id))
    current: list[RunFacts] = []
    size = 0
    for run in eligible:
        cost = len(json.dumps(pass_view(run, max_findings=4, finding_chars=160), ensure_ascii=False))
        if current and (size + cost > max_bytes or current[0].executor != run.executor):
            groups.append(tuple(current))
            current, size = [], 0
        current.append(run)
        size += cost
    if current:
        groups.append(tuple(current))
    return tuple(groups)


def witness_record(candidate: Candidate, verdict: Verdict, corpus: tuple[RunFacts, ...], *, model: str,
                   pass_index: int) -> dict:
    """The small retained failure witness that the catalogue lesson pins (S5)."""
    by_id = {run.run_id: run for run in corpus}
    witnesses = []
    for run_id in verdict.support_runs:
        run = by_id[run_id]
        index = first_match(candidate.detector, run)
        trigger = run.observations[index]
        witnesses.append({"ref": run.ref(index), "bundle": run.bundle, "role": trigger.role,
            "objective": run.objective[:200], "trigger": pass_view(RunFacts(run.run_id, run.bundle,
                run.objective, run.executor, (trigger,)))["observations"][0]})
    return {"schema_version": "omega.woland.self-digestion-witness.v1", "operad_id": candidate.operad_id,
        "detector": candidate.detector.to_dict(), "outcome": candidate.outcome.to_dict(),
        "seats": list(candidate.seats), "excerpt": excerpt(candidate, verdict),
        "corpus_sha256": corpus_sha256(corpus), "corpus_runs": len(corpus), "fires_in": verdict.fires_in,
        "support_runs": list(verdict.support_runs), "witnesses": witnesses, "proposed_by": model,
        "pass_index": pass_index, "authority_effect": "None"}


def excerpt(candidate: Candidate, verdict: Verdict) -> str:
    """One line with no characters JSON escapes, so it appears verbatim in the witness file."""
    text = (f"detector {json.dumps(candidate.detector.to_dict(), sort_keys=True)} then "
            f"{json.dumps(candidate.outcome.to_dict(), sort_keys=True)} in {len(verdict.support_runs)} runs")
    return re.sub(r'["\\]', "'", text)


def catalogue_entry(candidate: Candidate, verdict: Verdict, *, skill_id: str, witness: tuple[str, bytes],
                    instruction: tuple[str, bytes], corpus_runs: int, corpus_digest: str, model: str) -> dict:
    """An ``oewas.typed-capability.v1`` digested-guidance wire pinned to the retained witness."""
    def resource(path_and_bytes: tuple[str, bytes]) -> dict:
        path, raw = path_and_bytes
        return {"path": path, "sha256": hashlib.sha256(raw).hexdigest(), "byte_length": len(raw)}

    text, line = candidate.text, excerpt(candidate, verdict)
    lesson = {"source": resource(witness), "source_revision": "corpus-sha256:" + corpus_digest,
        "evidence_excerpt": line, "failed_claim": text["failed_claim"],
        "counterexample": "Witness runs: " + ", ".join(verdict.support_runs) + ".",
        "cause": text["cause"], "correction": text["correction"],
        "verification": (f"Host replay of recorded host facts over {corpus_runs} runs: the detector fired in "
            f"{verdict.fires_in} and the outcome followed every time. Proposed by {model}. This does not rerun "
            "the old checks or show that the guidance helps later runs."),
        "applicability": text["applicability"], "exceptions": text["exceptions"]}
    wire = {"schema_version": "oewas.typed-capability.v1", "skill_id": skill_id, "description": text["description"],
        "inputs": [{"colour": "Code", "name": "candidate", "wire_type": "code_text"}],
        "instruction": resource(instruction), "dependencies": [], "effects": ["read_subject", "emit_finding"],
        "authority_effect": "None", "admission": "Unadmitted", "binding": "woland.digested_guidance.v1",
        "lesson": lesson, "kind": candidate.kind}
    if candidate.kind == "rule":
        wire.update(output={"colour": "Audit", "name": "result", "wire_type": "anti_skill_hits"},
            trigger="A Woland seat observation matching " + json.dumps(candidate.detector.to_dict(), sort_keys=True),
            predicate="The recorded outcome " + json.dumps(candidate.outcome.to_dict(), sort_keys=True)
                + " is anticipated and handled before it occurs.",
            response=text["correction"])
    elif candidate.kind == "anti_pattern":
        wire.update(output={"colour": "Audit", "name": "result", "wire_type": "anti_skill_hits"},
            failure=text["cause"], witness=line, repair=text["correction"])
    else:
        wire.update(output={"colour": "Code", "name": "result", "wire_type": "code_text"},
            conditions=text["applicability"], construction=text["correction"], example=line)
    return wire


def instruction_markdown(candidate: Candidate) -> str:
    seats = ", ".join(candidate.seats)
    return (f"# {candidate.text['description']}\n\n{candidate.text['guidance']}\n\n"
            f"Seats: {seats}. Admitted by host replay of recorded runs; guidance only, not a gate.\n")
