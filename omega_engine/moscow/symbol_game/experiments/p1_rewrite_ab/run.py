"""P1 offline runner: exercise fixture replies and ledger accounting. AuthorityEffect: None.

Run with --dry-run to use each task's expected answer as a synthetic reply.
The ledger preserves the original request hashes and resume rules.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Callable

HERE = Path(__file__).resolve().parent
MODEL = "gpt-5-mini-2025-08-07"
MAX_REPLY_BYTES = 1_000_000

Sender = Callable[[dict, str], tuple[int, bytes]]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def price(text: str) -> Fraction:
    if "." in text:
        raise SystemExit(f"PRICE_NOT_FRACTION: {text!r}; write an integer or p/q")
    value = Fraction(text)
    if value < 0:
        raise SystemExit(f"PRICE_NEGATIVE: {text!r}")
    return value


def nano(micro_per_token: Fraction, tokens: int) -> int:
    return math.ceil(micro_per_token * tokens * 1000)


def request_body(task: dict, arm: str, model: str, effort: str | None) -> dict:
    body = {
        "model": model,
        "messages": [
            {"role": "system", "content": task.get("arm_system", {}).get(arm, task["system"])},
            {"role": "user", "content": task["arms"][arm]},
        ],
        "max_completion_tokens": task["max_completion_tokens"],
    }
    if effort:
        body["reasoning_effort"] = effort
    return body


def dry_sender(tasks: dict[str, dict]) -> Sender:
    def send(body: dict, task_id: str) -> tuple[int, bytes]:
        task = tasks[task_id]
        answer = task["expected"]
        user = body["messages"][1]["content"]
        for arm in task.get("wrapper", {}):
            if task["arms"][arm] == user:  # a typed arm: reply in the typed wrapper
                answer = {"task_id": task_id, "CANDIDATE": answer, "AUTHORITY_EFFECT": "None"}
        content = json.dumps(answer, sort_keys=True)
        reply = {"choices": [{"message": {"content": content}, "finish_reason": "stop"}],
                 "model": body["model"], "usage": {"prompt_tokens": 0, "completion_tokens": 0}}
        return 200, json.dumps(reply).encode("utf-8")

    return send


def load_tasks(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]


def load_ledger(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]


class LedgerMismatch(SystemExit):
    """A ledger record that is not bound to the request the current task file would send."""


def ledger_index(records: list[dict]) -> tuple[dict[tuple[str, str], set[str]], set[tuple[str, str, str]],
                                               dict[tuple[str, str, str], dict]]:
    """Bind each result to the latest intent before it with the same (task_id, arm).

    Returns the request hashes seen per (task_id, arm), the intents and the results, both keyed by
    (task_id, arm, request_sha256). A result with no intent before it, or one whose own
    request_sha256 disagrees with that intent, is refused.
    """
    last: dict[tuple[str, str], str] = {}
    seen: dict[tuple[str, str], set[str]] = {}
    intents: set[tuple[str, str, str]] = set()
    results: dict[tuple[str, str, str], dict] = {}
    for r in records:
        key = (r["task_id"], r["arm"])
        if r["kind"] == "intent":
            last[key] = r["request_sha256"]
            seen.setdefault(key, set()).add(r["request_sha256"])
            intents.add((*key, r["request_sha256"]))
        elif r["kind"] == "result":
            if key not in last:
                raise LedgerMismatch(f"LEDGER_ORPHAN_RESULT: {key[0]}|{key[1]} has no intent before it")
            bound = last[key]
            if r.get("request_sha256", bound) != bound:
                raise LedgerMismatch(f"LEDGER_RESULT_UNBOUND: {key[0]}|{key[1]} result names another request")
            results[(*key, bound)] = r
    return seen, intents, results


def request_sha(task: dict, arm: str, model: str, effort: str | None) -> str:
    return sha(json.dumps(request_body(task, arm, model, effort)).encode("utf-8"))


def mismatches(seen: dict[tuple[str, str], set[str]], wanted: dict[tuple[str, str], str]) -> list[str]:
    """(task, arm) pairs the ledger holds under a request other than the one wanted."""
    return sorted(f"{k[0]}|{k[1]}" for k, want in wanted.items() if seen.get(k, {want}) != {want})


def append(path: Path, record: dict) -> None:
    with path.open("ab") as fh:
        fh.write((json.dumps(record, sort_keys=True) + "\n").encode("utf-8"))
        fh.flush()


def run(tasks: list[dict], ledger: Path, send: Sender, *, model: str, effort: str | None,
        p_in: Fraction, p_out: Fraction, cap_micro: int, limit: int | None = None,
        tasks_sha256: str = "") -> dict:
    records = load_ledger(ledger)
    seen, intents, results = ledger_index(records)
    wanted = {(t["task_id"], arm): request_sha(t, arm, model, effort) for t in tasks for arm in t["arms"]}
    bad = mismatches(seen, wanted)
    if bad:
        raise LedgerMismatch(f"LEDGER_REQUEST_MISMATCH: {len(bad)} (task, arm) pairs in {ledger} were "
                             f"sent as another request, first {bad[0]}; use a new ledger")
    done = {k for k, want in wanted.items() if (*k, want) in results}
    held = {k for k, want in wanted.items() if (*k, want) in intents} - done
    spent = sum(r.get("cost_nano_usd", 0) for r in records if r["kind"] == "result")
    sent = 0
    stop = None
    for task in tasks:
        for arm in sorted(task["arms"]):
            key = (task["task_id"], arm)
            if key in done or key in held:
                continue
            if limit is not None and sent >= limit:
                stop = "LIMIT"
                break
            body = request_body(task, arm, model, effort)
            data = json.dumps(body).encode("utf-8")
            bound = nano(p_in, len(data) + 64) + nano(p_out, task["max_completion_tokens"])
            if spent + bound > cap_micro * 1000:
                stop = "OVER_CAP"
                break
            append(ledger, {"kind": "intent", "task_id": task["task_id"], "arm": arm,
                            "request_sha256": sha(data), "model": model, "effort": effort,
                            "tasks_sha256": tasks_sha256})
            started = time.monotonic()
            try:
                status, raw = send(body, task["task_id"])
                error = None
            except Exception as err:  # transport failure: recorded, never retried
                status, raw, error = 0, b"", type(err).__name__
            wall_ms = int((time.monotonic() - started) * 1000)
            truncated = len(raw) > MAX_REPLY_BYTES
            raw = raw[:MAX_REPLY_BYTES]
            usage = {}
            if status == 200:
                try:
                    usage = json.loads(raw).get("usage") or {}
                except ValueError:
                    usage = {}
            t_in = int(usage.get("prompt_tokens", 0))
            t_out = int(usage.get("completion_tokens", 0))
            # No usage on a failed or unreadable reply: keep the bound as its cost.
            cost = nano(p_in, t_in) + nano(p_out, t_out) if usage else bound
            spent += cost
            append(ledger, {"kind": "result", "task_id": task["task_id"], "arm": arm,
                            "request_sha256": sha(data), "status": status, "error": error, "truncated": truncated,
                            "reply": raw.decode("utf-8", errors="replace"),
                            "reply_sha256": sha(raw), "prompt_tokens": t_in,
                            "completion_tokens": t_out, "cost_nano_usd": cost,
                            "cost_source": "usage" if usage else "bound", "wall_ms": wall_ms})
            done.add(key)
            sent += 1
        if stop:
            break
    return {"sent": sent, "held": sorted("|".join(k) for k in held), "stop": stop,
            "spent_micro_usd": math.ceil(Fraction(spent, 1000))}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--tasks", type=Path, default=HERE / "tasks.jsonl")
    ap.add_argument("--ledger", type=Path, default=None)
    ap.add_argument("--model", default=MODEL)
    ap.add_argument("--effort", default="low")
    ap.add_argument("--price-in", default="1/4", help="micro-USD per input token")
    ap.add_argument("--price-out", default="2", help="micro-USD per output token")
    ap.add_argument("--cap-micro-usd", type=int, default=750_000)
    ap.add_argument("--limit", type=int)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args(argv)

    if not args.dry_run:
        ap.error("this port requires --dry-run")

    tasks = load_tasks(args.tasks)
    tasks_sha = sha(args.tasks.read_bytes())
    ledger = args.ledger or HERE / "ledger_dry.jsonl"
    send = dry_sender({t["task_id"]: t for t in tasks})
    summary = run(tasks, ledger, send, model=args.model, effort=args.effort or None,
                  p_in=price(args.price_in), p_out=price(args.price_out),
                  cap_micro=args.cap_micro_usd, limit=args.limit, tasks_sha256=tasks_sha)
    summary["ledger"] = str(ledger)
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
