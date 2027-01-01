"""Lean replay verification (infrastructure). Layer: infrastructure. Owns verify_pairs: trial compile, clean recompile, axiom audit. A pair is proved only after all three pass on the exact payload; every other outcome is a labelled non-promotion.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from ..domain import schemas as _schemas


from .verify_common import REPLAY_LEAN_OPTIONS, STANDARD_AXIOM_POLICY, STANDARD_AXIOM_POLICY_NAME, CHECK_KINDS, CandidatePair, CleanRecompileFailure, ENV_FINGERPRINT_KIND, ENV_PROVENANCE_BINDING_USE, LeanEnv, NAMESPACE, VerifyResult, _BUDGET_NOTE, _FORBIDDEN_TOKENS, _ISOLATED_NOTE, _NAME_RE, _NEVER_REPLAYED_NOTE, _SCOPE_RANK, _TIMEOUT_NOTE
from ..domain.export_ir_v2 import UnsupportedRecordAuthority, check_record_schema, record_version, transitive_axioms
from ..domain.export_receipt import parse_export_receipts
from .export_provenance import validate_receipt
from .export_ir_exe import EXPORT_IR_LEAN, ExporterUnavailable, exporter_command, native_toolchain
from .verify_elaborated import classify_elaborated_contract
from .verify_env import _run_lean, compute_env_digest, toolchain_string
from .verify_names import _validate_code_fragment, explicit_ref, universe_names, validate_name
from .verify_statement_shape import classify_statement_contract


def _validate_pair(pair):
    validate_name(pair.left, "left name")
    validate_name(pair.right, "right name")
    left_u, right_u = pair.universe_counts()
    universe_names(left_u)
    universe_names(right_u)
    for spec in pair.check_specs():
        if spec.kind not in CHECK_KINDS:
            raise ValueError(f"unknown check kind: {spec.kind!r}")
        if spec.owner is not None:
            validate_name(spec.owner, "owner name")
        if spec.kind == "rfl":
            continue
        if spec.statement is None or spec.proof_term is None:
            raise ValueError(
                f"{spec.kind} check for {pair.left} / {pair.right} needs "
                "an explicit statement and proof_term")
        _validate_code_fragment(spec.statement, "statement")
        _validate_code_fragment(spec.proof_term, "proof_term")
        # No name-mention validation: whether the statement is about this
        # pair in the claimed relation is decided on its elaborated type
        # by classify_elaborated_contract at classification time.  A proved
        # statement that does not validate is specialized/vacuous/
        # kernel-checked-statement evidence, never a promoted edge --
        # it is data, not a malformed candidate.
        if spec.kind == "conditional":
            if not spec.hypotheses:
                raise ValueError("conditional check needs recorded hypotheses")
            for hyp in spec.hypotheses:
                _validate_code_fragment(hyp, "hypothesis")


def _attempt_line(pair, spec, theorem_name):
    """The single-line generated theorem, or (None, reason) if not generable."""
    if spec.kind == "rfl":
        left_u, right_u = pair.universe_counts()
        if left_u != right_u:
            return None, (f"universe-count mismatch ({left_u} vs {right_u}); "
                          "no rfl check generated")
        return (f"theorem {theorem_name} : {explicit_ref(pair.left, left_u)}"
                f" = {explicit_ref(pair.right, right_u)} := rfl"), None
    return (f"theorem {theorem_name} : {spec.statement.strip()}"
            f" := {spec.proof_term.strip()}"), None


def _header(env):
    lines = [f"import {validate_name(m, 'import module')}" for m in env.imports]
    if env.preamble:
        if _FORBIDDEN_TOKENS.search(env.preamble):
            raise ValueError("preamble contains a forbidden token "
                             "(sorry/admit/native_decide/axiom)")
        lines.append(env.preamble.rstrip("\n"))
    max_u = 3  # pilot header declares u v w; extend only if a pair needs more
    lines.append(f"namespace {NAMESPACE}")
    lines.append("universe " + " ".join(universe_names(max_u)))
    return "\n".join(lines) + "\n", max_u


_CENSUS_RE = re.compile(
    r"'(?P<name>[^']+)' (?:does not depend on any axioms|"
    r"depends on axioms: \[(?P<list>[^\]]*)\])", re.DOTALL)


def _parse_census_text(data):
    """``(name, axioms)`` if ``data`` is exactly one census message, else None."""
    match = _CENSUS_RE.fullmatch(data.strip())
    if match is None:
        return None
    raw = match.group("list")
    found = [] if raw is None else [
        a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]
    return match.group("name"), found


def _parse_axioms(log, print_lines):
    """Bind each ``#print axioms`` line of Checked.lean to its own message.

    ``log`` is ``lean --json`` output (one message object per line);
    ``print_lines`` maps the 1-based line of each generated
    ``#print axioms checkN`` command to ``checkN``.  The census of ``checkN``
    is the single information message positioned on that line whose text
    names ``NAMESPACE.checkN``.  Refused (``RuntimeError``), so nothing is
    recorded: an unparseable line, a census-shaped message anywhere else
    (candidate output imitating the census), no census or more than one
    message on a print line, or a census naming another declaration.
    """
    by_line = {}
    for raw in log.splitlines():
        if not raw.strip():
            continue
        try:
            msg = json.loads(raw)
            line = int(msg["pos"]["line"])
            severity, data = msg["severity"], msg["data"]
        except (ValueError, KeyError, TypeError) as exc:
            raise RuntimeError(
                f"unparseable Lean message in census log ({exc}): "
                f"{raw[:300]}") from exc
        if line not in print_lines:
            if isinstance(data, str) and _CENSUS_RE.search(data):
                raise RuntimeError(
                    f"census-shaped message outside the #print axioms lines "
                    f"(line {line}); candidate output is not a census: "
                    f"{data[:300]}")
            continue
        by_line.setdefault(line, []).append((severity, data))
    axioms = {}
    for line, theorem in print_lines.items():
        msgs = by_line.get(line, [])
        if len(msgs) != 1:
            raise RuntimeError(
                f"axiom audit for {theorem} expects exactly one message on "
                f"line {line}, got {len(msgs)}: {msgs!r:.300}")
        severity, data = msgs[0]
        parsed = _parse_census_text(data) if isinstance(data, str) else None
        if severity != "information" or parsed is None:
            raise RuntimeError(
                f"axiom audit for {theorem} is malformed: {data!r:.300}")
        name, found = parsed
        if name != f"{NAMESPACE}.{theorem}":
            raise RuntimeError(
                f"axiom audit on line {line} names {name}, expected "
                f"{NAMESPACE}.{theorem}")
        axioms[theorem] = found
    return axioms


def _axiom_census_path():
    return Path(__file__).resolve().parents[4] / "fm" / "lean" / "AlephIR" \
        / "AxiomCensus.lean"


def _structured_census(env, workdir, theorems):
    """``collectAxioms`` over ``Checked.olean`` for ``NAMESPACE.checkN``.

    Runs ``AxiomCensus.lean`` with ``lean --run`` (``importModules``: no
    command elaborator, macro or initializer of Checked runs).  Any failure
    raises ``RuntimeError``: there is no fallback to the textual census.
    """
    script = _axiom_census_path()
    if not script.is_file():
        raise RuntimeError(f"structured axiom census not found at {script}")
    lean_bin = env.resolved_lean()
    sub_env = env.subprocess_env()
    sub_env["LEAN_PATH"] = os.pathsep.join(
        [str(Path(workdir).resolve())] + env.effective_lean_path())
    lean_dir = Path(lean_bin).resolve().parent
    if (lean_dir.parent / "lib" / "lean").is_dir():
        sub_env["LEAN_SYSROOT"] = str(lean_dir.parent)
    sub_env["PATH"] = str(lean_dir) + os.pathsep + sub_env.get("PATH", "")
    names = [f"{NAMESPACE}.{t}" for t in theorems]
    cmd = [lean_bin, "--run", str(script), "--module", "Checked"]
    for name in names:
        cmd += ["--decl", name]
    try:
        proc = subprocess.run(cmd, cwd=workdir, env=sub_env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, timeout=env.timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise RuntimeError(f"structured axiom census did not run: {exc}") \
            from exc
    (Path(workdir) / "axiom_census.jsonl").write_text(proc.stdout)
    if proc.returncode != 0:
        raise RuntimeError(f"structured axiom census exited "
                           f"{proc.returncode}: {proc.stderr[:500]}")
    rows = {}
    try:
        for line in proc.stdout.splitlines():
            if line.strip():
                row = json.loads(line)
                if row["requested_name"] in rows:
                    raise RuntimeError(
                        f"duplicate census row for {row['requested_name']}")
                rows[row["requested_name"]] = row
    except (ValueError, KeyError, TypeError) as exc:
        raise RuntimeError(f"structured axiom census unparseable: {exc}") \
            from exc
    out = {}
    for theorem, name in zip(theorems, names):
        row = rows.get(name)
        if row is None or row.get("found") is not True \
                or not isinstance(row.get("axioms"), list):
            raise RuntimeError(f"structured axiom census has no record for "
                               f"{name}: {row!r}")
        out[theorem] = row["axioms"]
    return out


AXIOM_CENSUS_METHOD = {
    "textual": "#print axioms, bound to its own command line (lean --json)",
    "structured": "collectAxioms over Checked.olean (AxiomCensus.lean)",
    "export": "axiom_census.transitive_axioms of the elaborated export-ir-v2 "
              "record (aleph-export-ir --env-query, collectAxioms)",
    "rule": "all present censuses must agree as sets, else nothing is recorded",
    "trusted": ["pinned Lean toolchain (kernel, elaborator, collectAxioms)",
                "configured imports and preamble, and their .olean axiom "
                "summaries"],
}


def unauthorized_axioms(axioms, policy=STANDARD_AXIOM_POLICY):
    """Axioms outside ``policy``, in census order."""
    return [a for a in axioms if a not in policy]


THREE_CENSUS = "three-census"          # textual + structured + export-ir-v2
TWO_CENSUS = "two-census"              # textual + structured only
LEGACY_TWO_CENSUS = "two-census-phase01-legacy"  # v1 exporter override


def _corroborate_export_census(attempt, record, evidence=None):
    """Third census (ALEPHIR_REFACTOR_002 F04).

    Sets ``attempt["census_level"]`` and ``attempt["census_detail"]``.  The
    three-census level needs all of: a validated export receipt
    (``evidence["receipt_ok"]``), a record that passes the export-ir-v2
    schema check, the requested declaration's name, and a collected
    transitive census equal to the replay census.  A disagreement raises
    (nothing is recorded).  Anything missing or malformed leaves the attempt
    at two censuses, said so; a v1 record from the explicit legacy override
    is labelled Phase 01 legacy, never upgraded.
    """
    evidence = evidence or {}
    name = f"{NAMESPACE}.{attempt['theorem']}"
    def two(reason, level=TWO_CENSUS):
        attempt["census_level"] = level
        attempt["census_detail"] = reason
    if record is None:
        return two("no export record for the theorem")
    try:
        version = record_version(record)
        check_record_schema(record)
    except UnsupportedRecordAuthority as exc:
        return two(f"export record malformed: {exc}")
    if version < 2:
        return two("export record is v1 (no census)",
                   LEGACY_TWO_CENSUS if evidence.get("legacy") else TWO_CENSUS)
    if record.get("name") != name:
        return two(f"export record names {record.get('name')!r}, not {name!r}")
    if evidence.get("receipt_ok") is not True:
        return two("export receipt not validated: "
                   + "; ".join(evidence.get("problems") or ["missing"])[:300])
    try:
        exported = transitive_axioms(record)
    except UnsupportedRecordAuthority as exc:
        raise RuntimeError(f"export axiom census unusable for "
                           f"{attempt['theorem']}: {exc}; nothing recorded") from exc
    if sorted(exported) != sorted(attempt["axioms"]):
        raise RuntimeError(
            f"axiom census disagreement for {attempt['theorem']}: replay "
            f"{sorted(attempt['axioms'])} vs export {sorted(exported)}; "
            "nothing recorded")
    attempt["census_level"] = THREE_CENSUS
    attempt["census_detail"] = ""


def _exporter_for(env):
    """Command prefix for the env-query exporter, or (None, reason).

    `env.export_ir_path` (an override, as before) runs interpreted under the
    configured `lean`.  Otherwise the native `aleph-export-ir`, but only when
    the configured `lean` is the toolchain it was built with (an `.olean` is
    readable only by its own toolchain); a different toolchain runs the
    interpreted source of the same exporter.
    """
    lean_bin = env.resolved_lean()
    if env.export_ir_path is not None:
        path = Path(env.export_ir_path)
        if not path.is_file():
            return None, f"ExportIR exporter not found at {path}"
        return [lean_bin, "--run", str(path)], ""
    if _toolchain_tag(toolchain_string(env)) == _toolchain_tag(native_toolchain()):
        try:
            return exporter_command(), ""
        except ExporterUnavailable as exc:
            return None, str(exc)
    if not EXPORT_IR_LEAN.is_file():
        return None, f"ExportIR exporter not found at {EXPORT_IR_LEAN}"
    return exporter_command(interpreted=True, lean_bin=lean_bin), ""


def _toolchain_tag(text):
    m = re.search(r"(\d+\.\d+\.\d+(?:-rc\d+)?)", str(text))
    return m.group(1) if m else str(text)


def _export_elaborated(env, workdir, names):
    """Export elaborated records for ``names`` from ``Checked.olean``.

    Returns ``(records, status, detail)``: ``records`` maps each requested
    name to its ExportIR record or ``None`` (not found); ``status`` is
    ``"ok"``, ``"unavailable"`` (exporter file missing), or ``"failed"``
    (nonzero exit/timeout/unparseable output).  Any non-ok status demotes
    promotion to kernel-checked-statement in the caller -- elaborated
    validation is mandatory, the surface prefilter never substitutes.
    Artifacts: ``elaborated_export.jsonl`` / ``elaborated_export.log`` in
    the workdir.
    """
    exporter, why = _exporter_for(env)
    if exporter is None:
        return {}, "unavailable", why, {}
    lean_bin = env.resolved_lean()
    sub_env = env.subprocess_env()
    lean_path = [str(Path(workdir).resolve())] \
        + env.effective_lean_path()
    sub_env["LEAN_PATH"] = os.pathsep.join(lean_path)
    lean_dir = Path(lean_bin).resolve().parent
    sysroot = lean_dir.parent
    if (sysroot / "lib" / "lean").is_dir():
        sub_env["LEAN_SYSROOT"] = str(sysroot)
    sub_env["PATH"] = str(lean_dir) + os.pathsep + sub_env.get("PATH", "")
    cmd = [*exporter, "--env-query", "--module", "Checked"]
    for name in names:
        cmd += ["--decl", name]
    try:
        proc = subprocess.run(cmd, cwd=workdir, env=sub_env,
                              stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True,
                              timeout=env.timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {}, "failed", f"elaborated export did not run: {exc}", {}
    (Path(workdir) / "elaborated_export.jsonl").write_text(proc.stdout)
    (Path(workdir) / "elaborated_export.log").write_text(proc.stderr)
    if proc.returncode != 0:
        return {}, "failed", ("elaborated export exited "
                              f"{proc.returncode}: "
                              f"{(proc.stderr or proc.stdout)[:500]}"), {}
    records = {}
    try:
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            records[row["requested_name"]] = \
                row["record"] if row.get("found") else None
    except (ValueError, KeyError, TypeError) as exc:
        return {}, "failed", f"elaborated export output unparseable: {exc}", {}
    for name in names:
        records.setdefault(name, None)
    # F04: the receipt on stderr is validated (artifact digest of the
    # Checked.olean actually loaded, shards hashed) before any third census.
    evidence = {"legacy": env.export_ir_path is not None}
    receipts = parse_export_receipts(proc.stderr)
    if len(receipts) != 1:
        evidence.update(receipt_ok=False,
                        problems=[f"expected one export receipt, got {len(receipts)}"])
    else:
        check = validate_receipt(receipts[0], module="Checked",
                                 artifact=Path(workdir).resolve() / "Checked.olean")
        evidence.update(receipt_ok=check.ok, problems=check.problems)
    if evidence["legacy"]:
        # explicit Phase 01 override (`export_ir_path`): v1 behaviour, labelled
        return records, "ok", "", evidence
    # Current exporter (F04 closure): unvalidated evidence never supports
    # elaborated-contract promotion; the caller demotes on a non-ok status.
    if not evidence["receipt_ok"]:
        return {}, "failed", ("export receipt not validated: "
                              + "; ".join(evidence["problems"])[:500]), evidence
    for name, record in records.items():
        if record is None:
            continue
        try:
            if check_record_schema(record) != 2:
                raise UnsupportedRecordAuthority("current exporter emitted a non-v2 record")
        except UnsupportedRecordAuthority as exc:
            return {}, "failed", f"export record for {name} malformed: {exc}", evidence
        if record.get("name") != name:
            return {}, "failed", (f"export record names {record.get('name')!r}, "
                                  f"not {name!r}"), evidence
    return records, "ok", "", evidence


def _verify_pairs_once(pairs, env=None, out_path=None):
    """Generate, batch-compile, clean-recompile, and classify candidate pairs.

    ``pairs``: iterable of ``CandidatePair`` or dicts.  Returns a
    ``VerifyResult`` whose rows match the ``checked_edge`` schema fields.
    Malformed candidates (unsafe names, missing statements) raise
    ``ValueError``.  A broken header or an error outside the generated
    lines raises ``RuntimeError``.  A clean-recompile failure raises
    ``CleanRecompileFailure`` and records no positive evidence.  A failed proof
    attempt is data, not an exception: the pair is ``unresolved``.  A
    proved statement whose elaborated type does not validate its claimed
    edge contract (``classify_elaborated_contract``) is likewise data:
    ``specialized-agreement`` / ``vacuous-no-promotion`` /
    ``kernel-checked-statement`` with ``edge_promoted=False`` (conditional
    scope promotes only as the conditional relation).  If elaborated
    export is unavailable or fails, nothing promotes.
    """
    env = env or LeanEnv()
    pairs = [p if isinstance(p, CandidatePair) else CandidatePair.from_dict(p)
             for p in pairs]
    for pair in pairs:
        _validate_pair(pair)
    toolchain = toolchain_string(env)
    env_digest, env_payload = compute_env_digest(env, toolchain)
    workdir = Path(env.workdir)
    workdir.mkdir(parents=True, exist_ok=True)

    # Header universe declaration must cover every pair's explicit params.
    header, _ = _header(env)
    needed_u = max([3] + [max(p.universe_counts()) for p in pairs])
    if needed_u > 3:
        header = header.replace(
            "universe " + " ".join(universe_names(3)),
            "universe " + " ".join(universe_names(needed_u)))

    attempts = []  # dicts: pair_idx, spec, theorem, line_text, status, detail
    for pair_idx, pair in enumerate(pairs):
        for spec in pair.check_specs():
            theorem = f"check{len(attempts)}"
            line_text, reason = _attempt_line(pair, spec, theorem)
            attempts.append({
                "pair_idx": pair_idx, "spec": spec, "theorem": theorem,
                "line_text": line_text,
                "status": "not-generated" if line_text is None else "pending",
                "detail": reason or "",
                # Surface parser: prefilter only, never promotion authority.
                "surface": classify_statement_contract(
                    spec.kind, spec.statement, pair.left, pair.right,
                    spec.hypotheses),
                "verdict": None,
            })

    generated = [a for a in attempts if a["line_text"] is not None]
    trial_log = ""
    if generated:
        trial_text = header + "".join(a["line_text"] + "\n" for a in generated) \
            + f"end {NAMESPACE}\n"
        (workdir / "Trial.lean").write_text(trial_text)
        proc = _run_lean(env, [*REPLAY_LEAN_OPTIONS, "Trial.lean"],
                         cwd=workdir)
        trial_log = proc.stdout
        (workdir / "trial.log").write_text(trial_log)
        header_lines = header.count("\n")
        failed = set()
        for match in re.finditer(r"Trial\.lean:(\d+):\d+: error", trial_log):
            idx = int(match.group(1)) - header_lines - 1
            if not 0 <= idx < len(generated):
                raise RuntimeError(
                    "Lean error outside generated check lines (broken "
                    f"imports/preamble?): {trial_log[:1000]}")
            failed.add(idx)
        if proc.returncode != 0 and not failed:
            raise RuntimeError(f"Trial.lean failed without attributable "
                               f"errors: {trial_log[:1000]}")
        for idx, attempt in enumerate(generated):
            attempt["status"] = "failed" if idx in failed else "survived-trial"

    survivors = [a for a in generated if a["status"] == "survived-trial"]
    checked_log = ""
    axiom_map = {}
    if survivors:
        # The census commands sit outside the namespace, name each theorem
        # in full and print full names: inside ``namespace`` (or under an
        # ``open``) #print axioms shortens names, so ``check6._native…`` or
        # ``propext`` could stand for ``AlephIRCheck.propext``.
        checked_text = header + "".join(a["line_text"] + "\n" for a in survivors) \
            + f"end {NAMESPACE}\n" \
            + "".join(f"set_option pp.fullNames true in "
                      f"#print axioms {NAMESPACE}.{a['theorem']}\n"
                      for a in survivors)
        first_print = header.count("\n") + len(survivors) + 2
        print_lines = {first_print + k: a["theorem"]
                       for k, a in enumerate(survivors)}
        (workdir / "Checked.lean").write_text(checked_text)
        proc = _run_lean(env, [*REPLAY_LEAN_OPTIONS, "--json", "-o",
                               "Checked.olean", "Checked.lean"], cwd=workdir)
        checked_log = proc.stdout
        (workdir / "checked.log").write_text(checked_log)
        if proc.returncode != 0:
            raise CleanRecompileFailure(
                "clean recompile of survivors failed; no "
                f"positive evidence recorded: {checked_log[:1000]}",
                checked_log=checked_log, toolchain=toolchain,
                env_digest=env_digest, env_manifest=env_payload)
        axiom_map = _parse_axioms(checked_log, print_lines)
        structured = _structured_census(
            env, workdir, [a["theorem"] for a in survivors])
        for theorem, found in axiom_map.items():
            if sorted(found) != sorted(structured[theorem]):
                raise RuntimeError(
                    f"axiom census disagreement for {theorem}: #print axioms "
                    f"{sorted(found)} vs collectAxioms "
                    f"{sorted(structured[theorem])}; nothing recorded")
        for attempt in survivors:
            # Full names from the environment; the text only corroborates.
            attempt["axioms"] = sorted(structured[attempt["theorem"]])
            attempt["kernel_checked"] = True
            outside = unauthorized_axioms(attempt["axioms"])
            attempt["policy_checked"] = not outside
            if "sorryAx" in attempt["axioms"]:
                attempt["status"] = "rejected-sorryAx"
                attempt["detail"] = ("axiom audit contains sorryAx; admitted "
                                     "proof is not evidence")
            elif outside:
                attempt["status"] = "rejected-unauthorized-axiom"
                attempt["detail"] = (
                    f"kernel-checked, but depends on {outside} outside the "
                    f"{STANDARD_AXIOM_POLICY_NAME} policy "
                    f"{sorted(STANDARD_AXIOM_POLICY)}; not evidence")
            else:
                attempt["status"] = "proved"

    # Elaborated contract validation: export survivors' elaborated types
    # plus candidate declaration telescopes from Checked.olean.  Export
    # failure demotes every proved attempt to kernel-checked-statement.
    proved = [a for a in attempts if a["status"] == "proved"]
    export_status, export_detail = "not-run", ""
    if proved:
        names = []
        for attempt in proved:
            pair = pairs[attempt["pair_idx"]]
            for name in (f"{NAMESPACE}.{attempt['theorem']}",
                         pair.left, pair.right):
                if name not in names:
                    names.append(name)
        records, export_status, export_detail, export_evidence = \
            _export_elaborated(env, workdir, names)
        for attempt in proved:
            pair = pairs[attempt["pair_idx"]]
            attempt["verdict"] = classify_elaborated_contract(
                attempt["spec"].kind, pair.left, pair.right,
                pair.same_body,
                records.get(f"{NAMESPACE}.{attempt['theorem']}"),
                records.get(pair.left), records.get(pair.right),
                export_detail=export_detail
                if export_status != "ok" else "")
            check_record = records.get(f"{NAMESPACE}.{attempt['theorem']}")
            _corroborate_export_census(attempt, check_record, export_evidence)
            if check_record is not None:
                attempt["verdict"].proposition_tree = \
                    check_record.get("type_tree")

    rows = []
    for pair_idx, pair in enumerate(pairs):
        pair_attempts = [a for a in attempts if a["pair_idx"] == pair_idx]
        # Strongest proved attempt wins (elaborated scope rank, then
        # supplied order); demoted attempts are retained as evidence and
        # never block a later validated one.
        proved_attempts = [a for a in pair_attempts
                           if a["status"] == "proved"]
        shown = max(proved_attempts,
                    key=lambda a: _SCOPE_RANK[a["verdict"].scope],
                    default=None)
        # max() keeps the first maximal element: supplied order breaks ties.
        verdict = shown["verdict"] if shown is not None else None
        attempt_rows = [{
            "kind": a["spec"].kind,
            "theorem": f"{NAMESPACE}.{a['theorem']}",
            "status": a["status"],
            "detail": a["detail"],
            "statement": a["spec"].statement,
            "proof_term": a["spec"].proof_term,
            "hypotheses": list(a["spec"].hypotheses),
            "axioms": a.get("axioms"),
            # Kernel acceptance and policy acceptance are separate facts.
            "kernel_checked": a.get("kernel_checked", False),
            "policy_checked": a.get("policy_checked", False),
            "statement_evidence": ("kernel-checked-statement"
                                   if a["status"] == "proved" else None),
            # Elaborated contract (promotion authority).
            "contract_validated": bool(a["verdict"]
                                       and a["verdict"].edge_promoted),
            "contract_shape": a["verdict"].shape if a["verdict"] else None,
            "contract_detail": a["verdict"].detail if a["verdict"] else None,
            "scope": a["verdict"].scope if a["verdict"] else None,
            "class": a["verdict"].cls if a["verdict"] else None,
            "relation": a["verdict"].cls if a["verdict"] else None,
            "edge_promoted": bool(a["verdict"]
                                  and a["verdict"].edge_promoted),
            "unconditional_edge_promoted": bool(
                a["verdict"] and a["verdict"].unconditional_edge_promoted),
            "elaborated_contract": (a["verdict"].to_dict()
                                    if a["verdict"] else None),
            "elaborated_export_status": export_status
                if a["status"] == "proved" else None,
            # Surface parser prefilter (recorded, not gating).
            "surface_prefilter": {
                "validated": a["surface"].validated,
                "shape": a["surface"].shape,
                "detail": a["surface"].detail,
            },
        } for a in pair_attempts]
        if shown is None:
            cls, proof, owner, axioms, hypotheses = \
                "unresolved", None, None, [], []
            note = ("no check replayed successfully; unresolved is not "
                    "inequivalence -- only a verified separating instance "
                    "licenses a negative edge")
        else:
            spec = shown["spec"]
            cls = verdict.cls
            proof = shown["line_text"]
            if spec.owner:
                owner = spec.owner
            elif spec.proof_term and _NAME_RE.fullmatch(spec.proof_term.strip()):
                owner = spec.proof_term.strip()
            else:
                owner = f"{NAMESPACE}.{shown['theorem']}"
            axioms = shown["axioms"]
            hypotheses = list(spec.hypotheses)
            note = {
                "exact-structural": "same body tree and rfl replayed; "
                                    "elaborated type is declaration-wide",
                "kernel-definitional": "rfl replayed despite "
                                       "different/unknown body trees; "
                                       "elaborated type is declaration-wide",
                "proved-logical-iff": "iff proof replayed and elaborated "
                                      "type validates full-domain logical "
                                      "equivalence",
                "proved-propositional": "Eq proof replayed and elaborated "
                                        "type validates full-domain "
                                        "equivalence",
                "conditional": "proved only under the recorded elaborated "
                               "hypotheses; promoted as a conditional "
                               "relation only, not discharged",
                "verified-separating-counterexample":
                    "separating witness replayed and elaborated type "
                    "validates the separating contract; negative edge "
                    "licensed at the recorded instance",
                "specialized-agreement":
                    "statement kernel-checked, but agreement is only at "
                    "the recorded specialization; edge not promoted as a "
                    "declaration equivalence",
                "vacuous-no-promotion":
                    "statement kernel-checked but vacuous under a "
                    "False/Empty hypothesis; edge not promoted",
                "kernel-checked-statement":
                    "statement kernel-checked as stated, but "
                    + verdict.detail + "; edge unresolved, not promoted",
            }[cls]
        rows.append({
            # shared evidence schema (aleph_ir.schemas); class/toolchain
            # below remain the verbatim fine-grained record
            "schema_version": (_schemas.EVIDENCE_SCHEMA_VERSION
                               if _schemas else 1),
            "evidence": (_schemas.CLASS_TO_EVIDENCE.get(cls, "UNRESOLVED")
                         if _schemas else "UNRESOLVED"),
            "toolchain_version": (_schemas.normalize_toolchain(toolchain)
                                  if _schemas else None),
            "request_id": pair.request_id,
            "left": pair.left,
            "right": pair.right,
            "class": cls,
            "proof": proof,
            "owner": owner,
            "axioms": axioms,
            "axiom_policy": STANDARD_AXIOM_POLICY_NAME,
            "axiom_census_method": AXIOM_CENSUS_METHOD if shown else None,
            # which censuses actually ran for the shown attempt (F04)
            "axiom_census_level": (shown.get("census_level", TWO_CENSUS)
                                   if shown else None),
            "axiom_census_level_detail": (shown.get("census_detail", "")
                                          if shown else None),
            "toolchain": toolchain,
            "env_digest": env_digest,
            # partial fingerprint labelling: env_digest must not be used
            # as a provenance binding (see compute_env_digest)
            "env_partial_fingerprint": env_digest,
            "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
            "env_provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
            "env_unresolved_modules": env_payload["unresolved_modules"],
            # kernel-checked statement vs validated elaborated contract
            "statement_evidence": ("kernel-checked-statement"
                                   if shown is not None else None),
            "validated_edge_contract": (verdict.shape
                                        if verdict and verdict.edge_promoted
                                        else None),
            "edge_promoted": bool(verdict and verdict.edge_promoted),
            "unconditional_edge_promoted": bool(
                verdict and verdict.unconditional_edge_promoted),
            "scope": verdict.scope if verdict else None,
            "elaborated_contract": verdict.to_dict() if verdict else None,
            "elaborated_hypotheses": verdict.hypotheses if verdict else [],
            "elaborated_arguments": verdict.arguments if verdict else [],
            "elaborated_right_arguments": (verdict.right_arguments
                                           if verdict else []),
            "specialized_arguments": (verdict.arguments
                                      if verdict and verdict.scope
                                      == "specialized-agreement" else None),
            "separating_witness": verdict.witness if verdict else None,
            "vacuous_hypothesis": bool(verdict
                                       and verdict.vacuous_hypothesis),
            # Absence of detected vacuity is not established nonvacuity.
            "nonvacuity": verdict.nonvacuity if verdict else None,
            "left_universes": verdict.left_universes if verdict else [],
            "right_universes": verdict.right_universes if verdict else [],
            "differing_implicit_positions": (
                verdict.differing_implicit_positions if verdict else []),
            "elaborated_export_status": export_status if shown else None,
            "elaborated_export_detail": export_detail if shown else "",
            "surface_prefilter": ({
                "validated": shown["surface"].validated,
                "shape": shown["surface"].shape,
                "detail": shown["surface"].detail,
            } if shown else None),
            # Shared evidence-schema v2 aliases (aleph_ir.schemas):
            # proposition as written/generated, contract = elaborated
            # scope, substitution = recorded specialization.
            "proposition": (shown["spec"].statement if shown
                            and shown["spec"].statement else
                            (f"{explicit_ref(pair.left, pair.universe_counts()[0])}"
                             f" = {explicit_ref(pair.right, pair.universe_counts()[1])}"
                             if shown else None)),
            "elaborated_proposition_tree": (verdict.proposition_tree
                                            if verdict else None),
            "contract": verdict.scope if verdict else None,
            "substitution": ({
                "arguments": verdict.arguments,
                "right_arguments": verdict.right_arguments,
                "left_universes": verdict.left_universes,
                "right_universes": verdict.right_universes,
                "differing_implicit_positions":
                    verdict.differing_implicit_positions,
                # Persisted with the edge and part of its evidence key: a
                # permutation edge is never a positional one (review F02).
                "universe_correspondence": verdict.universe_correspondence,
            } if verdict else None),
            "universe_correspondence": (verdict.universe_correspondence
                                        if verdict else None),
            # checked_edge index aliases + attempt-level detail
            "relation": cls,
            "theorem_name": (f"{NAMESPACE}.{shown['theorem']}"
                             if shown else ""),
            "environment": env_digest,
            "hypotheses": hypotheses,
            "same_body": cls == "exact-structural",
            "claimed_same_body": pair.same_body,
            "universe_count": pair.universe_counts()[0]
                if pair.universe_counts()[0] == pair.universe_counts()[1]
                else list(pair.universe_counts()),
            "imports": list(env.imports),
            "lean_path": env.effective_lean_path(),
            "attempts": attempt_rows,
            "note": note,
        })

    result = VerifyResult(rows=rows, toolchain=toolchain,
                          env_digest=env_digest, trial_log=trial_log,
                          checked_log=checked_log, workdir=str(workdir),
                          env_manifest=env_payload)
    if out_path is not None:
        Path(out_path).write_text(result.to_json())
    return result


def _class_counts(rows):
    counts = {}
    for row in rows:
        key = row["class"]
        counts[key] = counts.get(key, 0) + 1
    return counts


def _persist_batch_receipt(workdir, rows):
    """Write the batch receipt before another replay starts.

    ``row_count`` stays. ``rows`` keeps each pair outcome after the
    temporary workdir is left behind.
    """
    payload = {"row_count": len(rows), "classes": _class_counts(rows),
               "rows": rows}
    path = Path(workdir) / "batch_receipt.json"
    path.write_text(json.dumps(payload, sort_keys=True, default=str) + "\n",
                    encoding="utf-8", newline="\n")
    return path


def _unresolved_failure_rows(pairs, *, note, toolchain, env_digest):
    schema_version = _schemas.EVIDENCE_SCHEMA_VERSION if _schemas else 2
    toolchain_version = (_schemas.normalize_toolchain(toolchain)
                         if _schemas else None)
    rows = []
    for pair in pairs:
        rows.append({
            "schema_version": schema_version,
            "evidence": "UNRESOLVED",
            "toolchain_version": toolchain_version,
            "request_id": pair.request_id,
            "left": pair.left,
            "right": pair.right,
            "class": "unresolved",
            "relation": "unresolved",
            "edge_promoted": False,
            "unconditional_edge_promoted": False,
            "inequivalence": False,
            "proof": None,
            "owner": None,
            "axioms": [],
            "hypotheses": [],
            "attempts": [],
            "statement_evidence": None,
            "note": note,
            "toolchain": toolchain,
            "env_digest": env_digest,
            "env_partial_fingerprint": env_digest,
            "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
            "env_provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
            "same_body": False,
            "claimed_same_body": pair.same_body,
        })
    return rows


def _failure_result(pairs, *, note, outcome, workdir, toolchain="",
                    env_digest="", env_manifest=None, checked_log=""):
    rows = _unresolved_failure_rows(
        pairs, note=note, toolchain=toolchain, env_digest=env_digest)
    report = {
        "workdir": str(workdir),
        "pair_count": len(rows),
        "classes": _class_counts(rows) if rows else {},
        "outcome": outcome,
        "inequivalence": False,
        "persisted": False,
    }
    path = Path(workdir)
    if path.is_dir():
        (path / "failure_receipt.json").write_text(
            json.dumps({"row_count": len(rows), "rows": rows,
                        "checked_log": checked_log, "outcome": outcome},
                       sort_keys=True, default=str) + "\n",
            encoding="utf-8", newline="\n")
    return VerifyResult(rows=rows, toolchain=toolchain, env_digest=env_digest,
                        checked_log=checked_log, workdir=str(workdir),
                        env_manifest=env_manifest or {},
                        batch_reports=[report])


def _merge_verify(parts, out_path):
    rows = []
    reports = []
    toolchain = ""
    env_digest = ""
    manifest = {}
    trial = []
    checked = []
    workdir = ""
    for part in parts:
        rows.extend(part.rows)
        reports.extend(part.batch_reports)
        if not toolchain and part.toolchain:
            toolchain = part.toolchain
        if not env_digest and part.env_digest:
            env_digest = part.env_digest
        if not manifest and part.env_manifest:
            manifest = part.env_manifest
        if not workdir and part.workdir:
            workdir = part.workdir
        if part.trial_log:
            trial.append(part.trial_log)
        if part.checked_log:
            checked.append(part.checked_log)
    result = VerifyResult(
        rows=rows, toolchain=toolchain, env_digest=env_digest,
        trial_log="\n".join(trial), checked_log="\n".join(checked),
        workdir=workdir, env_manifest=manifest, batch_reports=reports)
    if out_path is not None:
        Path(out_path).write_text(result.to_json())
    return result


def _recover_chunk(pairs, env, workdir, state):
    """Replay one chunk. On clean-recompile failure, split.

    ``state['used']`` counts replay calls. A chunk that is never replayed
    stays unresolved and is not promoted.
    """
    workdir = Path(workdir)
    if state["used"] >= state["budget"]:
        return _failure_result(
            pairs, note=_NEVER_REPLAYED_NOTE, outcome="budget-exhausted",
            workdir=workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    replay_env = replace(env, workdir=workdir)
    state["used"] += 1
    try:
        result = _verify_pairs_once(pairs, env=replay_env, out_path=None)
    except subprocess.TimeoutExpired:
        return _failure_result(
            pairs, note=_TIMEOUT_NOTE, outcome="timeout", workdir=workdir)
    except CleanRecompileFailure as exc:
        if len(pairs) <= 1 or state["used"] >= state["budget"]:
            outcome = ("clean-recompile-isolated" if len(pairs) <= 1
                       else "budget-exhausted")
            note = _ISOLATED_NOTE if len(pairs) <= 1 else _BUDGET_NOTE
            detail = str(exc).strip()
            if detail:
                note = f"{note} {detail}"
            return _failure_result(
                pairs, note=note, outcome=outcome, workdir=workdir,
                toolchain=exc.toolchain, env_digest=exc.env_digest,
                env_manifest=exc.env_manifest, checked_log=exc.checked_log)
        mid = len(pairs) // 2
        left_dir = workdir / f"split-{state['split']}"
        state["split"] += 1
        right_dir = workdir / f"split-{state['split']}"
        state["split"] += 1
        left = _recover_chunk(pairs[:mid], env, left_dir, state)
        right = _recover_chunk(pairs[mid:], env, right_dir, state)
        return _merge_verify([left, right], out_path=None)
    _persist_batch_receipt(workdir, result.rows)
    result.batch_reports = list(result.batch_reports) + [{
        "workdir": str(workdir),
        "pair_count": len(result.rows),
        "classes": _class_counts(result.rows),
        "outcome": "persisted",
        "inequivalence": False,
        "persisted": True,
    }]
    return result


def _split_invalid(pairs):
    """(valid pairs, their positions, {position: unresolved row})."""
    valid, positions, refused = [], [], {}
    for index, raw in enumerate(pairs):
        try:
            pair = raw if isinstance(raw, CandidatePair) \
                else CandidatePair.from_dict(raw)
            _validate_pair(pair)
        except (ValueError, KeyError, TypeError, AttributeError) as exc:
            get = raw.get if isinstance(raw, dict) \
                else lambda key: getattr(raw, key, None)
            shown = CandidatePair(left=str(get("left")), right=str(get("right")),
                                  request_id=get("request_id"))
            row = _unresolved_failure_rows(
                [shown], note=f"invalid candidate: {exc}",
                toolchain="", env_digest="")[0]
            row["invalid_candidate"] = True
            refused[index] = row
        else:
            valid.append(pair)
            positions.append(index)
    return valid, positions, refused


def verify_pairs(pairs, env=None, out_path=None, *, batch_size=None,
                 recovery_budget=8, isolate_invalid=False):
    """Replay pairs in bounded batches and keep successful siblings.

    One successful chunk still writes ``Trial.lean`` and ``Checked.lean``
    in ``env.workdir``. Splits and extra batches use their own directories.
    ``recovery_budget`` is the number of replay calls. Budget exhaustion
    leaves the remaining pairs unresolved.

    With ``isolate_invalid`` a malformed candidate becomes its own unresolved
    row, in place, and the rest are still checked; without it, it raises.
    """
    env = env or LeanEnv()
    if isolate_invalid:
        pairs = list(pairs)
        valid, positions, refused = _split_invalid(pairs)
        if refused:
            result = verify_pairs(valid, env=env, batch_size=batch_size,
                                  recovery_budget=recovery_budget)
            checked = dict(zip(positions, result.rows))
            result.rows = [refused.get(i) or checked[i]
                           for i in range(len(pairs))]
            if out_path is not None:
                Path(out_path).write_text(result.to_json())
            return result
    pairs = [p if isinstance(p, CandidatePair) else CandidatePair.from_dict(p)
             for p in pairs]
    for pair in pairs:
        _validate_pair(pair)
    if isinstance(recovery_budget, bool) or not isinstance(recovery_budget, int) \
            or recovery_budget < 0:
        raise ValueError(
            f"recovery_budget must be an int >= 0, got {recovery_budget!r}")
    if batch_size is not None and (
            isinstance(batch_size, bool) or not isinstance(batch_size, int)
            or batch_size < 1):
        raise ValueError(f"batch_size must be an int >= 1 or None, got {batch_size!r}")
    if not pairs:
        return _verify_pairs_once(pairs, env=env, out_path=out_path)
    if batch_size is None:
        chunks = [pairs]
    else:
        chunks = [pairs[i:i + batch_size]
                  for i in range(0, len(pairs), batch_size)]
    state = {"used": 0, "budget": recovery_budget, "split": 0}
    root = Path(env.workdir)
    multi = len(chunks) > 1
    parts = []
    for index, chunk in enumerate(chunks):
        dest = root / f"batch-{index}" if multi else root
        parts.append(_recover_chunk(chunk, env, dest, state))
    return _merge_verify(parts, out_path)


def historical_315_replay(search_root=None):
    """Look for the historical 315-pair input. Do not invent it."""
    package_root = Path(__file__).resolve().parents[2]
    root = Path(search_root) if search_root is not None else package_root
    relative = (
        Path("receipts") / "candidates-315.json",
        Path("pilot") / "evidence" / "candidates-315.json",
        Path("receipts") / "cross_corpus_structural_compression.md",
    )
    searched = [str(root / name) for name in relative]
    candidate_files = [root / relative[0], root / relative[1]]
    available = any(path.is_file() for path in candidate_files)
    return {
        "available": available,
        "replay": "not-run" if available else "unavailable",
        "searched": searched,
        "pairs": None,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Replay Lean checks for candidate pairs; emit "
                    "checked_edge JSON rows. AuthorityEffect: None.")
    parser.add_argument("candidates", help="JSON list of candidate pair dicts")
    parser.add_argument("--lean", default=None, help="path to lean binary")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        help="module to import (repeatable)")
    parser.add_argument("--lean-path", action="append", default=[],
                        help="extra LEAN_PATH entry (repeatable)")
    parser.add_argument("--workdir", default=".",
                        help="scratch dir for Trial.lean/Checked.lean/logs")
    parser.add_argument("--out", default=None, help="write JSON rows here")
    parser.add_argument("--batch-size", type=int, default=None,
                        help="pairs per replay directory")
    parser.add_argument("--recovery-budget", type=int, default=8,
                        help="maximum replay calls before the remainder stays unresolved")
    parser.add_argument("--env-manifest-out", default=None,
                        help="write the partial environment fingerprint "
                             "manifest JSON here")
    args = parser.parse_args(argv)
    pairs = json.loads(Path(args.candidates).read_text())
    env = LeanEnv(lean_bin=args.lean, imports=tuple(args.imports),
                  lean_path=tuple(args.lean_path), workdir=args.workdir)
    result = verify_pairs(pairs, env=env, out_path=args.out,
                          batch_size=args.batch_size,
                          recovery_budget=args.recovery_budget,
                          isolate_invalid=True)
    if args.env_manifest_out:
        Path(args.env_manifest_out).write_text(
            json.dumps(result.env_manifest, indent=2, ensure_ascii=False)
            + "\n")
    print(json.dumps({"counts": result.counts, "toolchain": result.toolchain,
                      "env_digest": result.env_digest,
                      "env_partial_fingerprint": result.env_digest,
                      "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
                      "env_provenance_binding_use":
                          ENV_PROVENANCE_BINDING_USE,
                      "env_unresolved_modules":
                          (result.env_manifest or {}).get(
                              "unresolved_modules"),
                      "unresolved": result.counts["unresolved"]}, indent=2))
    return 0
