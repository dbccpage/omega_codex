"""Self-digestion of finished Woland runs (EPIC-OE-WOLAND-005 workstream S).

``init`` pins the run corpus, the price snapshot and the dollar and token caps.
``digest`` runs up to five accounted passes per run that has something to learn from;
every reply is kept and every candidate is recorded with its host verdict.
``report`` totals spend and verdicts. ``compile`` writes each admitted operad as a pinned
witness, an instruction and a typed catalogue lesson, plus the prompt-family attachment
registry that a run uses only when it passes ``--operads``. ``manifest`` records the SHA-256
of every file in a runs folder before that folder is deleted.
Rated cost is a host estimate from the pinned snapshot, not a vendor bill.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from collections.abc import Sequence
from decimal import Decimal
from pathlib import Path

from ..use_cases import self_digestion as sd
from ..use_cases.calibration_campaign import ArmRecord, CampaignCaps, admit_arm, totals

FAMILY = "woland-teamwork-v4"
REGISTRY = "omega_engine_operads/skill_operad/json/prompt_family_operads.json"
CATALOGUE = "omega_engine_operads/catalog/contracts/v1"
WITNESSES = "_ic/darpa/woland/self_digestion/witnesses"
_DETECTOR = {"type": "object", "additionalProperties": False, "properties": {
    "role": {"type": "string"}, "failure_code": {"type": "string"}, "blocked": {"type": "boolean"},
    "check_failed": {"type": "boolean"}, "reply_repaired": {"type": "boolean"},
    "native_all_pass": {"type": "boolean"}, "finding_regex": {"type": "string"}}}
_CANDIDATE = {"type": "object", "additionalProperties": False,
    "required": ["operad_id", "kind", "seats", "detector", "outcome", "evidence", *sd._TEXT],
    "properties": {"operad_id": {"type": "string"}, "kind": {"type": "string", "enum": list(sd.KINDS)},
        "seats": {"type": "array", "items": {"type": "string"}}, "detector": _DETECTOR,
        "outcome": {"type": "object", "additionalProperties": False, "required": ["kind"], "properties": {
            "kind": {"type": "string", "enum": list(sd.OUTCOMES)}, "failure_code": {"type": "string"}}},
        "evidence": {"type": "array", "items": {"type": "string"}},
        **{name: {"type": "string"} for name in sd._TEXT}}}
ANSWER_SCHEMA = {"type": "object", "additionalProperties": False, "required": ["candidates"],
    "properties": {"candidates": {"type": "array", "items": _CANDIDATE}}}
SYSTEM = ("You are Woland's self-digestion pass. You read the recorded output of one finished Woland "
    "run and propose reusable operads: a detector over recorded observation facts, the host-recorded "
    "outcome it predicts later in the same run, and guidance for the seats that should see it. "
    "Put the JSON proposal in answer. An empty candidates list is a valid answer.")
RULES = [
    "A detector is a conjunction over ONE observation: role, failure_code, blocked, check_failed, "
    "reply_repaired, native_all_pass and finding_regex (a case-insensitive Python regex over that "
    "observation's findings). A role alone is not a detector.",
    "The outcome must occur in a LATER observation of the same run: SEAT_BLOCKED, FAILURE_CODE "
    "(optionally one exact failure_code), HOST_CHECK_FAILED (non-zero host check), REPLY_REPAIRED, "
    "NATIVE_GATES_NOT_ALL_PASS.",
    "evidence lists refs (run_id#index) of observations the detector matches, taken from this run.",
    "Do not predict a fact from the same fact (for example native_all_pass false predicting "
    "NATIVE_GATES_NOT_ALL_PASS): it holds only when that fact recurs later in every run where the "
    "detector fires. A useful detector is usually a finding pattern or failure code that precedes a "
    "different host fact.",
    "The host replays every candidate over all recorded runs. It is rejected if the detector fires in "
    "any run without the outcome following, fires in every run, misses its evidence, or repeats a "
    "known operad. It is admitted only when it fires in at least two runs. Prefer few precise "
    "candidates; findings are model text, while outcomes are host facts.",
    "seats are Retinue role ids that should read the guidance. Hard limits, refused when exceeded: "
    "operad_id lowercase kebab-case, at most 56 characters; description one line, at most 110 "
    "characters; guidance at most 900; summary 600; failed_claim, cause and correction 1200 each; "
    "applicability and exceptions 800 each. guidance is the instruction those seats read.",
    "kind is rule (trigger then required response), anti_pattern (a failure to avoid) or "
    "helpful_pattern (a construction that worked).",
    "You see several related runs. Look for what recurs across them; a pattern seen once is "
    "recorded as a candidate and not attached to prompts.",
]


def _ledger(path: Path, name: str) -> list[dict]:
    file = path / name
    if not file.exists():
        return []
    return [json.loads(line) for line in file.read_text(encoding="utf-8").splitlines() if line.strip()]


def _append(path: Path, name: str, row: dict) -> None:
    with (path / name).open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(json.dumps(row, sort_keys=True, ensure_ascii=False) + "\n")


def _caps(ledger: Path) -> CampaignCaps:
    data = json.loads((ledger / "caps.json").read_text(encoding="utf-8"))
    return CampaignCaps(Decimal(data["max_cost_usd"]), data["max_tokens"])


def _records(ledger: Path) -> tuple[ArmRecord, ...]:
    return tuple(ArmRecord.from_dict(row) for row in _ledger(ledger, "arms.jsonl"))


def _corpus(ledger: Path) -> tuple[sd.RunFacts, ...]:
    pinned = json.loads((ledger / "corpus.json").read_text(encoding="utf-8"))
    corpus = sd.load_corpus(Path(pinned["runs_root"]))
    if sd.corpus_sha256(corpus) != pinned["corpus_sha256"]:
        raise ValueError("CORPUS_DRIFT: the runs folder changed since init")
    return corpus


def _roles(corpus: tuple[sd.RunFacts, ...]) -> frozenset[str]:
    return frozenset(o.role for run in corpus for o in run.observations if o.role and not o.role.startswith("host_"))


def command_init(parsed) -> dict:
    ledger = parsed.ledger
    ledger.mkdir(parents=True, exist_ok=False)
    snapshot = parsed.pricing_snapshot.read_bytes()
    (ledger / "pricing.json").write_bytes(snapshot)
    caps = {"max_cost_usd": parsed.max_cost_usd, "max_tokens": parsed.max_tokens,
        "pricing_sha256": hashlib.sha256(snapshot).hexdigest(), "authority_effect": "None"}
    CampaignCaps(Decimal(caps["max_cost_usd"]), caps["max_tokens"])
    (ledger / "caps.json").write_text(json.dumps(caps, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    corpus = sd.load_corpus(parsed.runs_root)
    pinned = {"runs_root": str(parsed.runs_root.resolve()), "corpus_sha256": sd.corpus_sha256(corpus),
        "runs": [{"run_id": r.run_id, "bundle": r.bundle, "observations": len(r.observations),
                  "eligible": r.has_signal, "objective": r.objective[:120]} for r in corpus],
        "base_rates": sd.outcome_base_rates(corpus), "authority_effect": "None"}
    (ledger / "corpus.json").write_text(json.dumps(pinned, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return {"runs": len(corpus), "eligible": sum(r.has_signal for r in corpus), **caps,
            "base_rates": pinned["base_rates"]}


def _known(ledger: Path) -> tuple[tuple[str, dict, dict], ...]:
    return tuple((row["operad_id"], row["detector"], row["outcome"]) for row in _ledger(ledger, "candidates.jsonl")
                 if row["status"] in ("ADMITTED", "CANDIDATE"))


def _prompt(family: str, runs: tuple[sd.RunFacts, ...], corpus, ledger: Path, pass_index: int) -> str:
    earlier = [{"operad_id": row["operad_id"], "status": row["status"], "reason": row["reason"]}
               for row in _ledger(ledger, "candidates.jsonl") if row["family"] == family]
    known = [{"operad_id": i, "detector": d, "outcome": o} for i, d, o in _known(ledger)]
    return json.dumps({"rules": RULES, "pass_index": pass_index, "max_passes": sd.MAX_PASSES,
        "corpus_runs": len(corpus), "runs_with_outcome": sd.outcome_base_rates(corpus),
        "seats": sorted(_roles(corpus)), "known_operads": known, "your_earlier_candidates_for_these_runs": earlier,
        "runs": [sd.pass_view(run, max_findings=4, finding_chars=160) for run in runs]},
        ensure_ascii=False, sort_keys=True)


def _rates(ledger: Path, model: str) -> tuple[Decimal, Decimal]:
    rows = json.loads((ledger / "pricing.json").read_text(encoding="utf-8"))["rows"]
    row = next((row for row in rows if row["id"] == model), None)
    if row is None:
        raise ValueError("MODEL_NOT_PRICED: " + model)
    return Decimal(row["pricing"]["prompt"]), Decimal(row["pricing"]["completion"])


def _call(ledger: Path, label: str, prompt: str, parsed) -> tuple[dict, float]:
    from omega_engine_pfp.infrastructure.pilot_matrix import (
        complete_pilot_turn,
        make_pilot_gateways,
    )
    from omega_engine_woland.domain.providers.types import (
        CandidateRequest,
        DecodingParamsV1,
        Provider,
    )

    folder = ledger / "passes" / label.replace(":", "_")
    folder.mkdir(parents=True, exist_ok=False)
    gateways = make_pilot_gateways([parsed.model], max_output_tokens=parsed.max_output_tokens,
        max_estimated_cost_microusd=parsed.ceiling_microusd, max_calls=1,
        accounting_path=folder / "provider.sqlite3", run_id="self-digestion-" + label.replace(":", "-"),
        objective_sha256=hashlib.sha256(prompt.encode("utf-8")).hexdigest(), provider=Provider.ANTHROPIC,
        pricing_snapshot=json.loads((ledger / "pricing.json").read_text(encoding="utf-8")))
    started = time.monotonic()
    # Structured output carries the whole PFP envelope, so the binding fields cannot be dropped.
    decoding = DecodingParamsV1(allow_fallbacks=False, response_format={"type": "json_schema",
        "json_schema": {"name": "woland_self_digestion", "strict": True, "schema": ANSWER_SCHEMA}})
    record = complete_pilot_turn(gateways[parsed.model], CandidateRequest(SYSTEM, prompt, decoding=decoding),
        model=parsed.model, task_id=label, attempt_id=label + ":0", max_tokens=parsed.max_output_tokens,
        provider=Provider.ANTHROPIC)
    wall = time.monotonic() - started
    (folder / "pilot_record.json").write_text(json.dumps(record, indent=1, sort_keys=True, default=str) + "\n",
        encoding="utf-8")
    return record, wall


def _digest_pass(ledger: Path, family: str, runs, corpus, pass_index: int, parsed) -> int | None:
    """One pass over a prompt family; returns newly admitted operads, or None when the call failed."""
    label = f"{family}:p{pass_index}"
    prompt = _prompt(family, runs, corpus, ledger, pass_index)
    rate_in, rate_out = _rates(ledger, parsed.model)
    worst_tokens = len(prompt.encode("utf-8")) + 4096 + parsed.max_output_tokens
    refusal = admit_arm(_caps(ledger), _records(ledger), worst_case_cost_usd=rate_in * worst_tokens
        + rate_out * parsed.max_output_tokens, worst_case_tokens=worst_tokens)
    if refusal is not None:
        raise ValueError(refusal + ": spent " + format(totals(_records(ledger)).cost_usd, "f"))
    record, wall = _call(ledger, label, prompt, parsed)
    usage = record.get("usage") or {}
    rated = record.get("rated_cost_usd")
    _append(ledger, "arms.jsonl", ArmRecord(label=label, kind="digestion", model=parsed.model,
        input_tokens=usage.get("prompt_tokens") or 0, output_tokens=usage.get("completion_tokens") or 0,
        rated_cost_usd=Decimal(rated) if rated is not None else Decimal(0),
        unknown_cost_attempts=0 if rated is not None or not usage else 1, wall_seconds=round(wall, 3),
        provider_calls=1, checker_exit=None, notes={"error": record.get("error"), "family": family,
            "run_ids": [run.run_id for run in runs], "pass_index": pass_index}).to_dict())
    if not record.get("ok"):
        return None
    answer = (record.get("pfp") or {}).get("answer")
    raws = answer.get("candidates") if isinstance(answer, dict) else None
    admitted = 0
    for raw in raws if isinstance(raws, list) else []:
        row = {"family": family, "pass_index": pass_index, "label": label, "model": parsed.model,
               "raw": raw, "operad_id": raw.get("operad_id") if isinstance(raw, dict) else None,
               "detector": None, "outcome": None}
        try:
            candidate = sd.parse_candidate(raw, _roles(corpus))
        except ValueError as error:
            _append(ledger, "candidates.jsonl", {**row, "status": "REJECTED", "reason": str(error)})
            continue
        verdict = sd.validate(candidate, corpus, _known(ledger))
        admitted += verdict.status == "ADMITTED"
        _append(ledger, "candidates.jsonl", {**row, "detector": candidate.detector.to_dict(),
            "outcome": candidate.outcome.to_dict(), "status": verdict.status, "reason": verdict.reason,
            "support_runs": list(verdict.support_runs), "counterexamples": list(verdict.counterexamples),
            "fires_in": verdict.fires_in})
    return admitted


def command_digest(parsed) -> dict:
    ledger = parsed.ledger
    corpus = _corpus(ledger)
    done = {row["notes"]["family"] for row in _ledger(ledger, "arms.jsonl")}
    pending = [(f"f{index:02d}", runs) for index, runs in enumerate(sd.families(corpus))]
    pending = [(name, runs) for name, runs in pending if name not in done
               and (not parsed.only or any(run.run_id in parsed.only for run in runs))]
    summary = {"families": 0, "passes": 0, "failed_calls": 0}
    for family, runs in pending[: parsed.max_families]:
        summary["families"] += 1
        for pass_index in range(parsed.max_passes):
            admitted = _digest_pass(ledger, family, runs, corpus, pass_index, parsed)
            summary["passes"] += 1
            if admitted is None:
                summary["failed_calls"] += 1
                break
            if sd.should_stop(pass_index, admitted) or pass_index + 1 >= parsed.max_passes:
                break
    return {**summary, **command_report(parsed)}


def command_report(parsed) -> dict:
    ledger = parsed.ledger
    spent = totals(_records(ledger))
    rows = _ledger(ledger, "candidates.jsonl")
    statuses: dict[str, int] = {}
    reasons: dict[str, int] = {}
    for row in rows:
        statuses[row["status"]] = statuses.get(row["status"], 0) + 1
        reason = row["reason"].split(":")[0]
        reasons[reason] = reasons.get(reason, 0) + 1
    return {"spent_usd": format(spent.cost_usd, "f"), "tokens": spent.tokens,
        "unknown_cost_attempts": spent.unknown_cost_attempts, "calls": len(_records(ledger)),
        "candidates": len(rows), "statuses": statuses, "reasons": reasons,
        "admitted": [row["operad_id"] for row in rows if row["status"] == "ADMITTED"]}


def _write(path: Path, raw: bytes) -> None:
    if path.exists() and path.read_bytes() != raw:
        raise ValueError("COMPILE_TARGET_DIFFERS: " + path.as_posix())
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def command_compile(parsed) -> dict:
    """Re-validate every admitted candidate in ledger order, then write its catalogue entry."""
    from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import (
        canonical_bytes,
        parse_typed_capability,
    )

    ledger, root = parsed.ledger, parsed.repo_root.resolve()
    corpus = _corpus(ledger)
    roles = _roles(corpus)
    written, known = [], []
    for row in _ledger(ledger, "candidates.jsonl"):
        if row["status"] != "ADMITTED":
            continue
        candidate = sd.parse_candidate(row["raw"], roles)
        verdict = sd.validate(candidate, corpus, tuple(known))
        if verdict.status != "ADMITTED":
            continue
        known.append((candidate.operad_id, candidate.detector.to_dict(), candidate.outcome.to_dict()))
        skill_id = "woland-" + candidate.operad_id
        witness_path = f"{WITNESSES}/{skill_id}.json"
        witness = (json.dumps(sd.witness_record(candidate, verdict, corpus, model=row["model"],
            pass_index=row["pass_index"]), indent=1, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")
        instruction_path = f"{CATALOGUE}/instructions/{skill_id}.md"
        instruction = sd.instruction_markdown(candidate).encode("utf-8")
        entry = canonical_bytes(sd.catalogue_entry(candidate, verdict, skill_id=skill_id,
            witness=(witness_path, witness), instruction=(instruction_path, instruction),
            corpus_runs=len(corpus), corpus_digest=sd.corpus_sha256(corpus), model=row["model"]))
        parse_typed_capability(entry)
        for relative, raw in ((witness_path, witness), (instruction_path, instruction),
                              (f"{CATALOGUE}/lessons/{skill_id}.json", entry)):
            _write(root / relative, raw)
        written.append({"skill_id": skill_id, "seats": list(candidate.seats), "instruction_path": instruction_path,
            "instruction_sha256": hashlib.sha256(instruction).hexdigest(), "witness_path": witness_path})
    registry = {"schema_version": "omega.woland.prompt-family-operads.v1", "authority_effect": "None",
        "note": ("Admitted by host replay of recorded runs. A teamwork run attaches these only when it "
                 "passes --operads; the registry is reviewed in the pull request that changes it."),
        "families": {FAMILY: sorted(written, key=lambda item: item["skill_id"])}}
    _write(root / REGISTRY, (json.dumps(registry, indent=1, sort_keys=True) + "\n").encode("utf-8"))
    return {"written": [item["skill_id"] for item in written], "registry": REGISTRY}


def command_manifest(parsed) -> dict:
    rows = []
    for path in sorted(p for p in parsed.runs_root.rglob("*") if p.is_file()):
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(parsed.runs_root).as_posix(), "bytes": len(raw),
                     "sha256": hashlib.sha256(raw).hexdigest()})
    manifest = {"schema_version": "omega.woland.deletion-custody.v1", "runs_root": str(parsed.runs_root),
        "files": rows, "total_bytes": sum(row["bytes"] for row in rows), "authority_effect": "None"}
    parsed.out.parent.mkdir(parents=True, exist_ok=True)
    parsed.out.write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")
    return {"files": len(rows), "total_bytes": manifest["total_bytes"], "out": str(parsed.out)}


def main(args: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="woland-self-digest", description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    init = commands.add_parser("init")
    init.add_argument("--ledger", type=Path, required=True)
    init.add_argument("--runs-root", type=Path, required=True)
    init.add_argument("--pricing-snapshot", type=Path, required=True)
    init.add_argument("--max-cost-usd", required=True)
    init.add_argument("--max-tokens", type=int, required=True)
    digest = commands.add_parser("digest")
    digest.add_argument("--ledger", type=Path, required=True)
    digest.add_argument("--model", default="claude-haiku-5-5")
    digest.add_argument("--max-passes", type=int, choices=range(1, sd.MAX_PASSES + 1), default=sd.MAX_PASSES)
    digest.add_argument("--max-families", type=int, default=1000)
    digest.add_argument("--max-output-tokens", type=int, default=6000)
    digest.add_argument("--ceiling-microusd", type=int, default=50_000,
                        help="Per-call gateway ceiling; the gateway reserves twice its estimate")
    digest.add_argument("--only", action="append", default=[])
    for name in ("report",):
        commands.add_parser(name).add_argument("--ledger", type=Path, required=True)
    compile_ = commands.add_parser("compile")
    compile_.add_argument("--ledger", type=Path, required=True)
    compile_.add_argument("--repo-root", type=Path, required=True)
    manifest = commands.add_parser("manifest")
    manifest.add_argument("--runs-root", type=Path, required=True)
    manifest.add_argument("--out", type=Path, required=True)
    parsed = parser.parse_args(args)
    handlers = {"init": command_init, "digest": command_digest, "report": command_report,
                "compile": command_compile, "manifest": command_manifest}
    try:
        result = handlers[parsed.command](parsed)
    except (ValueError, OSError, KeyError) as error:
        print(json.dumps({"status": "REFUSED", "error": str(error), "authority_effect": "None"}))
        return 2
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main())
