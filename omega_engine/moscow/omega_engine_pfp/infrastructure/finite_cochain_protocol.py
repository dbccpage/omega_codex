"""Exact, candidate-bound G1–G5 predicates for finite cochain value queries.

G4 checks constructive ambiguity or an explicit coboundary for every missing
coordinate. G5 admits only the supplied finite carrier's Phi1/Gamma2 claim.
Native primal/dual checking remains owned by NativeCochainJudge. No solver or
stored answer is consulted here. AuthorityEffect: None.
"""

from copy import deepcopy
from fractions import Fraction
import json
import re

from omega_engine_pfp.infrastructure.finite_qm_cochain_judge import NativeCochainJudge
from omega_engine_pfp.use_cases.pfp_proposal import task_turn_validator

CHECKER_ID = "finite-cochain-values-g1-g5-v1"
SCOPE = "FINITE_COCHAIN_VALUES"
TASK_SCHEMA = "omega.finite-cochain.study-task.v1"
Q_PATTERN = r"^(?:0|-?[1-9][0-9]*)(?:/[1-9][0-9]*)?$"


def qtext(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def exact(value):
    if type(value) is not str or len(value) > 40 or re.fullmatch(Q_PATTERN, value) is None:
        raise ValueError("EXACT_RATIONAL_REQUIRED")
    result = Fraction(value)
    if qtext(result) != value or max(abs(result.numerator), result.denominator) > 10**12:
        raise ValueError("CANONICAL_BOUNDED_RATIONAL_REQUIRED")
    return result


def validate_task(task):
    if (type(task) is not dict or set(task) != {"schema_id", "task_id", "complex", "cochain"}
            or task["schema_id"] != TASK_SCHEMA or type(task["task_id"]) is not str):
        raise ValueError("TASK_SCHEMA")
    cell = task["complex"]
    if type(cell) is not dict or set(cell) != {"c0_dim", "c1_dim", "c2_dim", "d0", "d1"}:
        raise ValueError("CARRIER_SCHEMA")
    n, m, f = (cell[k] for k in ("c0_dim", "c1_dim", "c2_dim"))
    if any(type(v) is not int for v in (n, m, f)) or not (2 <= n <= 18 and 1 <= m <= 22 and 0 <= f <= 5):
        raise ValueError("CARRIER_BOUND")
    d0, d1 = cell["d0"], cell["d1"]
    for matrix, rows, columns in ((d0, m, n), (d1, f, m)):
        if type(matrix) is not list or len(matrix) != rows:
            raise ValueError("CARRIER_DIMENSION")
        if any(type(row) is not list or len(row) != columns for row in matrix):
            raise ValueError("CARRIER_DIMENSION")
        for row in matrix:
            for value in row:
                exact(value)
    if any(sum(exact(d1[i][e]) * exact(d0[e][j]) for e in range(m)) != 0
           for i in range(f) for j in range(n)):
        raise ValueError("CHAIN_EQUATION")
    if type(task["cochain"]) is not list or len(task["cochain"]) != m:
        raise ValueError("COCHAIN_DIMENSION")
    for value in task["cochain"]:
        if value is not None:
            exact(value)


def answer_schema(task):
    n, m = task["complex"]["c0_dim"], task["complex"]["c1_dim"]
    q = dict(type="string", pattern=Q_PATTERN, maxLength=40)
    vector = lambda size: dict(type="array", items=q, minItems=size, maxItems=size)
    cert = dict(type="object", additionalProperties=False,
        properties=dict(cochain=vector(m), potential=vector(n), dual_witness=vector(m), phi1=q, gamma2=q),
        required=["cochain", "potential", "dual_witness", "phi1", "gamma2"])
    gauge = dict(type="object", additionalProperties=False,
        properties=dict(edge=dict(type="integer", minimum=0, maximum=m-1), potential=vector(n)),
        required=["edge", "potential"])
    return dict(type="object", additionalProperties=False,
        properties=dict(action=dict(type="string", enum=["CHECK", "FINAL"]),
            status=dict(type="string", enum=["SOLVED", "UNKNOWN"]),
            scope=dict(type="string", maxLength=80),
            certificates=dict(type="array", items=cert, minItems=1, maxItems=2),
            gauges=dict(type="array", items=gauge, maxItems=m)),
        required=["action", "status", "scope", "certificates", "gauges"])


DEFINITION = """Compute the ordered pair (Phi1,Gamma2) determined by the observations.
All quantities are exact rationals. A null cochain coordinate is an unconstrained
rational, not zero. On this supplied finite complex, Phi1(c)=min_a ||c-d0*a||1
and Gamma2(c)=||d1*c||1. A certificate consists of a complete cochain c, a
potential a, and a dual w satisfying d0^T*w=0, max(abs(w))<=1, and
Phi1=||c-d0*a||1=<w,c>; Gamma2 is the oriented face norm. Every non-null
observation must be preserved. Use canonical reduced rational strings, e.g.
the encoding numerator/positive-denominator with no /1 or leading zeros.
If the pair is uniquely determined, return SOLVED with one certificate. For
every missing coordinate j, also supply a gauge potential b_j with d0*b_j=e_j.
This proves all completions differ by admitted coboundaries and hence leave
both values unchanged. No gauges are needed when no coordinates are missing.
If it is not determined, return UNKNOWN with two admissible completions and
their independently checkable certificates whose ordered pairs differ; gauges
must be empty. Scope must be FINITE_COCHAIN_VALUES. This finite result makes
no Hilbert-space, Born-rule, continuum, or general prompt-quality claim.
The check_certificate tool is a HOST APPLICATION TOOL, not a native API tool.
Invoke it by returning the required JSON envelope with answer.action=CHECK and
your proposed certificate. The host executes the real checker AFTER receiving
that JSON and returns its result on the next turn. Do not wait for another API
tool or report that a native tool is missing. An unverified proposal is allowed;
the host, not your confidence or assertion, decides whether it passes.
The tool accepts this answer object and returns only G1–G5
failure codes or ACCEPT/REFUSAL_ACCEPT. CHECK requests that tool; FINAL ends
your search with a proposal, which is checked by the same tool before scoring.
An accepted CHECK supplies a completed checked candidate, so an extra FINAL
echo is unnecessary. Invalid JSON is not repaired by the host."""


class FiniteCochainProtocolJudge:
    def __init__(self, host, native_call_cap=None):
        self.native = NativeCochainJudge(host)
        self.native_call_cap = native_call_cap
        self.last_report = None

    def check(self, task, answer):
        validate_task(task)
        gates = {f"G{i}_{name}": "NOT_RUN" for i, name in enumerate(
            ("SCHEMA", "COCHAIN", "WITNESS", "COUNTERMODEL", "SCOPE"), 1)}
        receipts = []
        report = dict(accepted=False, gates=gates, native_receipts=receipts, gate_failures=[])
        self.last_report = report
        if not task_turn_validator(answer_schema(task)).is_valid(answer):
            gates["G1_SCHEMA"] = "FAIL"
            report["gate_failures"] = ["G1_SCHEMA"]
            return report
        gates["G1_SCHEMA"], gates["G2_COCHAIN"] = "PASS", "PASS"
        gates["G5_SCOPE"] = "PASS" if answer["scope"] == SCOPE else "FAIL"
        certificates = answer["certificates"]
        expected_count = 1 if answer["status"] == "SOLVED" else 2
        valid_witnesses = True
        pairs = []
        try:
            for index, cert in enumerate(certificates):
                values = [exact(value) for value in cert["cochain"]]
                if any(known is not None and exact(known) != value
                       for known, value in zip(task["cochain"], values)):
                    valid_witnesses = False
                    continue
                def encoded(value):
                    value = exact(value)
                    return dict(num=value.numerator, den=value.denominator)
                native_answer = {name: [encoded(v) for v in cert[name]]
                    for name in ("potential", "dual_witness")}
                native_answer.update(phi1=encoded(cert["phi1"]), gamma2=encoded(cert["gamma2"]))
                case = dict(prompt=json.dumps(dict(operad_slots={"slot_m1_layer0_ambient_carrier":
                    dict(coefficient_ring="Q", public_input=dict(complex=task["complex"], cochain=cert["cochain"]))})))
                before = len(self.native.receipts)
                if self.native_call_cap is not None and before >= self.native_call_cap:
                    raise RuntimeError("NATIVE_CHECK_QUERY_BOUND")
                passed, reason = self.native(case, native_answer)
                receipts.extend(dict(certificate=index, receipt=deepcopy(r))
                                for r in self.native.receipts[before:])
                valid_witnesses &= passed
                pairs.append((exact(cert["phi1"]), exact(cert["gamma2"])))
            gates["G3_WITNESS"] = "PASS" if valid_witnesses and len(pairs) == len(certificates) else "FAIL"
            missing = {i for i, value in enumerate(task["cochain"]) if value is None}
            if answer["status"] == "UNKNOWN":
                countermodel = (len(certificates) == 2 and len(pairs) == 2 and pairs[0] != pairs[1]
                                and answer["gauges"] == [])
            else:
                gauges = answer["gauges"]
                countermodel = len(gauges) == len(missing) and {g["edge"] for g in gauges} == missing
                for gauge in gauges:
                    potential = [exact(v) for v in gauge["potential"]]
                    differences = [sum(exact(a) * b for a, b in zip(row, potential))
                                   for row in task["complex"]["d0"]]
                    countermodel &= differences == [Fraction(1 if i == gauge["edge"] else 0) for i in range(len(differences))]
                countermodel &= len(certificates) == 1
            gates["G4_COUNTERMODEL"] = "PASS" if countermodel else "FAIL"
        except (ValueError, ZeroDivisionError):
            gates["G3_WITNESS"], gates["G4_COUNTERMODEL"] = "FAIL", "FAIL"
        if len(certificates) != expected_count:
            gates["G4_COUNTERMODEL"] = "FAIL"
        report["gate_failures"] = [gate for gate, verdict in gates.items() if verdict == "FAIL"]
        report["accepted"] = all(verdict == "PASS" for verdict in gates.values())
        return report

    def as_judge(self, task):
        def judge(_case, answer):
            report = self.check(task, answer)
            return report["accepted"], "CHECKED_FINITE_COCHAIN_PREDICATES"
        return judge


# Candidate-specific residuals (v9 feedback). Each token names a gate, a
# location, a field and a failed predicate, plus at most one integer position
# on the supplied carrier. Tokens are computed from the candidate and the PUBLIC
# task only, never from a private oracle or a solver, and the grammar cannot
# carry a rational value. They advise repair; acceptance stays with check().
RESIDUAL_PATTERN = r"^G[1-5]_[A-Z]+:(?:envelope|answer|cert[01]|gauge[0-9]{1,2}):[a-z0-9_]+:[A-Z0-9_]+(?::[0-9]{1,2})?$"
RESIDUAL_LIMIT = 24
_FIELDS = ("cochain", "potential", "dual_witness", "phi1", "gamma2")


def _rational_or_none(value):
    try:
        return exact(value)
    except (ValueError, TypeError, ZeroDivisionError):
        return None


def residuals(task, answer, *, envelope_binding_ok=True):
    """Enumerated, value-free predicate failures for one candidate answer."""
    validate_task(task)
    cell = task["complex"]
    n, m = cell["c0_dim"], cell["c1_dim"]
    out = []
    if not envelope_binding_ok:
        out.append("G1_SCHEMA:envelope:binding:MISMATCH")
    if type(answer) is not dict:
        out.append("G1_SCHEMA:answer:object:NOT_AN_OBJECT")
        return tuple(out)
    keys = ("action", "status", "scope", "certificates", "gauges")
    for key in keys:
        if key not in answer:
            out.append(f"G1_SCHEMA:answer:{key}:MISSING")
    if set(answer) - set(keys):
        out.append("G1_SCHEMA:answer:extra_field:PRESENT")
    if answer.get("action") not in ("CHECK", "FINAL"):
        out.append("G1_SCHEMA:answer:action:NOT_ENUMERATED")
    status = answer.get("status")
    if status not in ("SOLVED", "UNKNOWN"):
        out.append("G1_SCHEMA:answer:status:NOT_ENUMERATED")
    if answer.get("scope") != SCOPE:
        out.append("G5_SCOPE:answer:scope:MISMATCH")
    certificates = answer.get("certificates")
    if type(certificates) is not list or not 1 <= len(certificates) <= 2:
        out.append("G1_SCHEMA:answer:certificates:COUNT_NOT_1_OR_2")
        certificates = certificates[:2] if type(certificates) is list else []
    gauges = answer.get("gauges")
    if type(gauges) is not list or len(gauges) > m:
        out.append("G1_SCHEMA:answer:gauges:NOT_A_BOUNDED_LIST")
        gauges = []
    d0 = [[exact(v) for v in row] for row in cell["d0"]]
    d1 = [[exact(v) for v in row] for row in cell["d1"]]
    pairs = []
    for i, cert in enumerate(certificates):
        where = f"cert{i}"
        if type(cert) is not dict:
            out.append(f"G1_SCHEMA:{where}:object:NOT_AN_OBJECT")
            continue
        for key in _FIELDS:
            if key not in cert:
                out.append(f"G1_SCHEMA:{where}:{key}:MISSING")
        if set(cert) - set(_FIELDS):
            out.append(f"G1_SCHEMA:{where}:extra_field:PRESENT")
        vectors, ok = {}, True
        for key, size in (("cochain", m), ("potential", n), ("dual_witness", m)):
            value = cert.get(key)
            if type(value) is not list:
                ok = False
                continue
            if len(value) != size:
                out.append(f"G1_SCHEMA:{where}:{key}:LENGTH_EXPECTED:{size}" if size < 100 else f"G1_SCHEMA:{where}:{key}:LENGTH")
                ok = False
                continue
            parsed = [_rational_or_none(v) for v in value]
            bad = [j for j, v in enumerate(parsed) if v is None]
            if bad:
                out.append(f"G1_SCHEMA:{where}:{key}:NONCANONICAL_RATIONAL:{bad[0]}")
                ok = False
                continue
            vectors[key] = parsed
        scalars = {}
        for key in ("phi1", "gamma2"):
            value = _rational_or_none(cert.get(key))
            if value is None:
                if key in cert:
                    out.append(f"G1_SCHEMA:{where}:{key}:NONCANONICAL_RATIONAL")
                ok = False
            scalars[key] = value
        if not ok:
            continue
        c, a, w = vectors["cochain"], vectors["potential"], vectors["dual_witness"]
        changed = [e for e, known in enumerate(task["cochain"]) if known is not None and exact(known) != c[e]]
        if changed:
            out.append(f"G3_WITNESS:{where}:cochain:OBSERVATION_CHANGED:{changed[0]}")
        over = [e for e, value in enumerate(w) if abs(value) > 1]
        if over:
            out.append(f"G3_WITNESS:{where}:dual_witness:ABS_GREATER_THAN_ONE:{over[0]}")
        unclosed = [v for v in range(n) if sum(d0[e][v] * w[e] for e in range(m)) != 0]
        if unclosed:
            out.append(f"G3_WITNESS:{where}:dual_witness:D0_TRANSPOSE_W_NONZERO:{unclosed[0]}")
        primal = sum(abs(c[e] - sum(d0[e][v] * a[v] for v in range(n))) for e in range(m))
        dual = sum(w[e] * c[e] for e in range(m))
        if not over and not unclosed and primal != dual:
            out.append(f"G3_WITNESS:{where}:certificate:DUALITY_GAP")
        if scalars["phi1"] != primal:
            out.append(f"G3_WITNESS:{where}:phi1:NOT_EQUAL_PRIMAL_NORM")
        gamma = sum(abs(sum(row[e] * c[e] for e in range(m))) for row in d1)
        if scalars["gamma2"] != gamma:
            out.append(f"G3_WITNESS:{where}:gamma2:NOT_EQUAL_FACE_NORM")
        pairs.append((scalars["phi1"], scalars["gamma2"]))
    missing = [e for e, value in enumerate(task["cochain"]) if value is None]
    if status == "UNKNOWN":
        if len(certificates) != 2:
            out.append("G4_COUNTERMODEL:answer:certificates:UNKNOWN_NEEDS_TWO")
        elif len(pairs) == 2 and pairs[0] == pairs[1]:
            out.append("G4_COUNTERMODEL:answer:certificates:UNKNOWN_PAIRS_EQUAL")
        if gauges:
            out.append("G4_COUNTERMODEL:answer:gauges:UNKNOWN_NEEDS_EMPTY")
    elif status == "SOLVED":
        if len(certificates) != 1:
            out.append("G4_COUNTERMODEL:answer:certificates:SOLVED_NEEDS_ONE")
        seen = set()
        for k, gauge in enumerate(gauges[:100]):
            where = f"gauge{k}"
            if type(gauge) is not dict or set(gauge) != {"edge", "potential"}:
                out.append(f"G1_SCHEMA:{where}:object:FIELDS")
                continue
            edge, potential = gauge["edge"], gauge["potential"]
            if type(edge) is not int or not 0 <= edge < m:
                out.append(f"G1_SCHEMA:{where}:edge:OUT_OF_RANGE")
                continue
            seen.add(edge)
            if edge not in missing:
                out.append(f"G4_COUNTERMODEL:{where}:edge:NOT_A_MISSING_COORDINATE:{edge}")
            if type(potential) is not list or len(potential) != n:
                out.append(f"G1_SCHEMA:{where}:potential:LENGTH_EXPECTED:{n}")
                continue
            b = [_rational_or_none(v) for v in potential]
            if any(v is None for v in b):
                out.append(f"G1_SCHEMA:{where}:potential:NONCANONICAL_RATIONAL")
                continue
            wrong = [e for e in range(m) if sum(d0[e][v] * b[v] for v in range(n)) != (1 if e == edge else 0)]
            if wrong:
                out.append(f"G4_COUNTERMODEL:{where}:potential:D0_B_NOT_UNIT_AT:{wrong[0]}")
        for edge in missing:
            if edge not in seen:
                out.append(f"G4_COUNTERMODEL:answer:gauges:MISSING_FOR_EDGE:{edge}")
    out = list(dict.fromkeys(out))
    if len(out) > RESIDUAL_LIMIT:
        out = out[:RESIDUAL_LIMIT - 1] + ["G1_SCHEMA:answer:residuals:TRUNCATED"]
    if any(re.fullmatch(RESIDUAL_PATTERN, token) is None for token in out):
        raise ValueError("RESIDUAL_GRAMMAR")
    return tuple(out)


def valid_residuals(tokens):
    return (type(tokens) in (tuple, list) and len(tokens) <= RESIDUAL_LIMIT
            and all(type(t) is str and re.fullmatch(RESIDUAL_PATTERN, t) for t in tokens))
