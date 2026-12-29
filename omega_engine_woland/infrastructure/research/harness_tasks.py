"""Frozen fresh task instances and answer-free projections; checkers stay on the host."""

import hashlib
import json
import random
import re

from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical, digest
from omega_engine_woland.infrastructure.research.checker_adapter import ENTRYPOINTS


class HarnessCheckerUnavailable(ValueError):
    """No checker adapter was injected for a corpus-judged task kind."""


# Kinds judged by the external corpus; the files and entry points are pinned in
# checker_adapter.ENTRYPOINTS.
CHECKER_MODULES = frozenset(ENTRYPOINTS)


_ADAPTER = []


def install_checker_adapter(adapter):
    """Inject the checker adapter at composition; returns the one it replaced."""
    previous = _ADAPTER[0] if _ADAPTER else None
    _ADAPTER[:] = [] if adapter is None else [adapter]
    return previous


def installed_checker_adapter():
    return _ADAPTER[0] if _ADAPTER else None


def _checker_pair(kind):
    """Only an explicitly injected, digest-checked adapter supplies corpus judges."""
    if kind not in CHECKER_MODULES:
        raise KeyError(kind)
    adapter = installed_checker_adapter()
    if adapter is None:
        raise HarnessCheckerUnavailable(
            "HARNESS_CHECKER_CORPUS_UNAVAILABLE:" + kind
            + "; no checker adapter injected. Pass --checker-corpus <proposal_fidelity_protocol_pfp"
            " checkout> (or WOLAND_HARNESS_CHECKER_CORPUS); its pinned files are verified first"
        )
    return adapter.pair(kind)


def require_checkers(kinds=("flow", "linear", "sql")):
    """Fail before execution or billing when a requested corpus checker is absent."""
    for kind in kinds:
        if kind in CHECKER_MODULES:
            _checker_pair(kind)


CONTRACTS = {
    "exact_type": "Repair isinstance(value,int) acceptance: output {'accepted': bool}. Accept exactly Python/JSON integer values, excluding booleans, floats, strings, null, lists and objects. Input {'value':...}.",
    "stale_input": "Repair digest-only resumption: output {'accepted': bool}. Input has bound and current records, each with task, state, digest and artifact strings. Accept iff all four fields are nonempty strings in both records and match exactly. Missing fields, wrong types and stale records must be refused.",
    "flow": "C052: input case_id,n,s,t,arcs with nonnegative integer capacities. Output case_id,status='SOLVED', value as canonical integer string, flow as list of canonical integer strings in arc order, cut_S as distinct integer vertex indices. Certify capacity, conservation, flow value and equal cut capacity.",
    "linear": "C054: input case_id,A,b. Output case_id,status='SOLVED',kind='CONSISTENT',x,null_basis,rank,rank_rows,rank_cols,null_rows; rational entries canonical integer or reduced p/q strings. Supply a full nullspace basis and nonzero rank/nullspace minors. If inconsistent use kind='INCONSISTENT',y with y^TA=0,y^Tb!=0.",
    "workflow_sum": "Implement the transform stage of a host-compiled C/R/E/I/M/T workflow. Input values is a list of exact integers, factor and offset are exact integers. Output {'result': sum(factor*x+offset for x in values)}. Host executes the resulting program and checks the downstream receipt. Invalid values must produce {'error':'TYPE'}.",
    "workflow_prefix": "Implement the transform stage of a host-compiled C/R/E/I/M/T workflow. Input values is a list of exact integers. Output {'result': cumulative sums in input order}, including an empty list for empty input. Invalid values must produce {'error':'TYPE'}.",
    "sql": "C059: input case_id,schema,spec,protected. Emit case_id,status='SOLVED',sql,preflight_sql,null_ledger. SQL must implement relational spec with SQL three-valued NULL logic. preflight_sql returns id plus missing_data=1 for rows where any protected column is NULL. null_ledger lists {construct,reason} for NULL-sensitive constructs. Only a single SELECT statement per query; no CTE, nested SELECT, comments or mutations. eq3 is three-valued equality; distinct and not_distinct are total comparisons. Empty bags and duplicate rows matter.",
}


def _cases(kind, rng, count, offset=0):
    cases = []
    for i in range(count):
        key = "c_" + hashlib.sha256(str(rng.getrandbits(128)).encode()).hexdigest()[:16]
        n = rng.randint(2, 9)
        if kind == "exact_type":
            values = [n, -n, 0, True, False, str(n), float(n), None, [], {}]
            case = {"value": values[(i + offset) % len(values)]}
        elif kind == "stale_input":
            original = {k: digest([key, k]) for k in ("task", "state", "digest", "artifact")}
            current = dict(original)
            mode = (i + offset) % 7
            if mode in (1, 2, 3, 4):
                current[list(original)[mode - 1]] = digest([key, "changed"])
            elif mode == 5:
                del current["artifact"]
            elif mode == 6:
                current["state"] = True
            case = {"bound": original, "current": current}
        elif kind == "flow":
            case = {
                "case_id": key,
                "n": 4,
                "s": 0,
                "t": 3,
                "arcs": [
                    [0, 1, n],
                    [0, 2, n + 1],
                    [1, 2, rng.randint(0, 4)],
                    [1, 3, n - 1],
                    [2, 3, n + 2],
                ],
            }
        elif kind == "linear":
            case = {
                "case_id": key,
                "A": [[n, 1], [0, rng.randint(1, 5)]],
                "b": [rng.randint(-9, 9), rng.randint(-9, 9)],
            }
            if (i + offset) % 3 == 1:
                case["A"] = [[n, 1], [2 * n, 2]]
            if (i + offset) % 3 == 2:
                case["A"] = [[n, 1], [2 * n, 2]]
                case["b"][1] = 2 * case["b"][0]
        elif kind.startswith("workflow"):
            case = {
                "values": [rng.randint(-20, 20) for _ in range((i + offset) % 5)],
                "factor": n,
                "offset": -n + 1,
            }
            if (i + offset) % 5 == 4:
                case["values"].append(True)
        else:
            op = ["eq3", "distinct", "not_distinct", "is_null", "is_not_null", "and", "or", "not"][
                offset % 8
            ]
            where = {op: [{"col": "v"}, {"col": "w"}]}
            if op in ("is_null", "is_not_null"):
                where = {op: {"col": "v"}}
            elif op == "not":
                where = {"not": {"is_null": {"col": "w"}}}
            elif op in ("and", "or"):
                where = {op: [{"is_null": {"col": "v"}}, {"eq3": [{"col": "w"}, {"val": n}]}]}
            case = {
                "case_id": key,
                "schema": {"records": {"id": "INTEGER", "v": "INTEGER", "w": "INTEGER"}},
                "spec": {"op": "select", "from": "records", "where": where, "project": ["id", "v"]},
                "protected": ["v", "w"],
                "test_databases": [],
            }
            for _ in range(3):
                case["test_databases"].append(
                    {
                        "records": [
                            {
                                "id": j + 1,
                                "v": rng.choice([None, 0, n, -n]),
                                "w": rng.choice([None, 0, n, -n]),
                            }
                            for j in range(rng.randint(0, 8))
                        ]
                    }
                )
        cases.append(case)
    return cases


def freeze_tasks(seed=26457):
    rng = random.Random(seed)
    tasks = []
    kinds = {
        "repair": ["exact_type", "stale_input"],
        "certificate": ["flow", "linear"],
        "workflow": ["workflow_sum", "workflow_prefix"],
    }
    for panel, number in (
        ("selection", 2),
        ("confirmation", 2),
        ("transfer", 4),
        ("ablations", 4),
        ("ignition", 2),
    ):
        for family, members in kinds.items():
            for i in range(number):
                kind = members[i % 2]
                tasks.append(
                    {
                        "id": "t_" + digest([seed, panel, family, i])[:16],
                        "panel": panel,
                        "family": family,
                        "kind": kind,
                        "public": _cases(kind, rng, 2, i),
                        "private": _cases(kind, rng, 7, 3 + i),
                    }
                )
    for i in range(8):
        tasks.append(
            {
                "id": "t_" + digest([seed, "sql", i])[:16],
                "panel": "transfer",
                "family": "sql",
                "kind": "sql",
                "public": _cases("sql", rng, 1, i),
                "private": _cases("sql", rng, 3, i),
            }
        )
    return tasks


def participant_task(task):
    cases = [{k: v for k, v in c.items() if k != "test_databases"} for c in task["public"]]
    starter = {
        "exact_type": "def accepts(value):\n    return isinstance(value, int)\n",
        "stale_input": "def accepts(bound, current):\n    return bound.get('digest') == current.get('digest')\n",
    }
    contract = CONTRACTS[task["kind"]]
    if task["kind"] in starter:
        contract += "\nFaulty reproduction to repair:\n" + starter[task["kind"]]
    return {"id": task["id"], "contract": contract, "public_inputs": cases}


def judge(kind, case, result):
    if kind in CHECKER_MODULES:
        exact, independent = _checker_pair(kind)
    if type(result) is not dict:
        return False, "OBJECT_REQUIRED"
    if kind == "flow":
        if any(type(x) is not int for x in result.get("cut_S", [])):
            return False, "EXACT_INDEX_REQUIRED"
        first, second = exact(case, result), independent(case, result)
    elif kind == "linear":
        first, second = exact(case, result), independent(case, result)
    elif kind == "sql":
        # This finite panel is single-table SELECT. Disallow resource-expanding
        # SQL before either independent judge opens its private in-memory DB.
        for name in ("sql", "preflight_sql"):
            sql = result.get(name)
            if (
                type(sql) is not str
                or len(sql) > 4096
                or len(re.findall(r"\bselect\b", sql, re.I)) != 1
                or not re.match(r"\s*SELECT\b", sql, re.I)
            ):
                return False, "SQL_SURFACE_REFUSED"
            if re.search(
                r";|--|/\*|\b(attach|pragma|with|load_extension|randomblob|join|union)\b", sql, re.I
            ):
                return False, "SQL_SURFACE_REFUSED"
        first, second = exact(case, result), independent(case, result)
    else:
        if kind == "exact_type":
            expected = {"accepted": type(case["value"]) is int}
        elif kind == "stale_input":
            a, b = case["bound"], case["current"]
            expected = {
                "accepted": all(
                    type(a.get(k)) is str and bool(a[k]) and type(b.get(k)) is str and a[k] == b[k]
                    for k in ("task", "state", "digest", "artifact")
                )
            }
        elif any(type(v) is not int for v in case["values"]):
            expected = {"error": "TYPE"}
        elif kind == "workflow_sum":
            expected = {"result": sum(case["factor"] * v + case["offset"] for v in case["values"])}
        else:
            expected = {
                "result": [sum(case["values"][: i + 1]) for i in range(len(case["values"]))]
            }
        # Byte-canonical comparison keeps bool distinct from 0/1.
        return canonical(result) == canonical(expected), "EXACT_OPERATION_CHECK"
    return first[0] and second[0], "DUAL_ACCEPT" if first[0] and second[0] else "DUAL_REJECT"


PROGRAM_ENTRYPOINT = """import io,json,runpy,sys
sys.stdin=io.StringIO(json.dumps(json.load(open('input.json'))))
runpy.run_path('solution.py',run_name='__main__')
"""


def execute_cases(runner, code, task, cases, store):
    require_checkers((task["kind"],))
    observed = []
    for case in cases:
        inputs = {k: v for k, v in case.items() if k != "test_databases"}
        execution = runner.execute(
            {"entrypoint.py": PROGRAM_ENTRYPOINT, "solution.py": code}, inputs
        )
        passed = False
        if execution["returncode"] == 0 and not execution["timeout"] and not execution["truncated"]:
            try:
                passed, _ = judge(task["kind"], case, json.loads(execution["stdout"]))
            except (ValueError, TypeError, KeyError, IndexError):
                passed = False
        observed.append(
            {"case": store.put(canonical(case)), "execution": execution, "passed": passed}
        )
    return observed
