# AuthorityEffect: None.
"""
Exact Checker for C046: Knuth-Bendix Completion with Joinability Certificates.
Validates solver outputs against algebraic confluence, termination order, term reduction,
and (for COMPLETE) soundness: every submitted rule must follow from the input equations.
"""

from typing import Any, Dict, List, Tuple

from omega_engine_pfp.tests.demo_004.e_formal_math.c046_knuth_bendix_completion.judge_packet.checkers.judge_completion import (
    DEFAULT_PRECEDENCE,
    BudgetExceeded,
    F,
    T,
    V,
    critical_pairs_between,
    follows_from,
    lpo_gt,
    normal_form,
    read,
)


def _parse_term(value: Any) -> T:
    if not isinstance(value, str):
        raise ValueError("Term must be a string")
    return read(value)


def _normalize(term: T, rules: list[tuple[T, T]]) -> T:
    # Preserve the former 1000-iteration normalizer ceiling: it could certify
    # at most 999 rewrites before the final irreducibility check.
    return normal_form(term, rules, [999])


def _critical_pairs(rules: list[tuple[T, T]]):
    for first, left in enumerate(rules):
        for second, right in enumerate(rules):
            yield from critical_pairs_between(left, right, first == second)


def _rules(entries: Any) -> list[tuple[T, T]]:
    if not isinstance(entries, list):
        raise ValueError("Rules must be a list")
    pairs = []
    for entry in entries:
        if isinstance(entry, dict):
            lhs, rhs = entry["lhs"], entry["rhs"]
        elif isinstance(entry, (list, tuple)) and len(entry) == 2:
            lhs, rhs = entry
        else:
            raise ValueError("Malformed rule entry")
        pairs.append((_parse_term(lhs), _parse_term(rhs)))
    return pairs


def _term_text(term: T) -> str:
    if isinstance(term, V):
        return term.name
    if isinstance(term, F):
        return (
            f"{term.head}({', '.join(_term_text(arg) for arg in term.args)})"
            if term.args
            else term.head
        )
    raise ValueError("Unknown judge term")


def check_exact(case: Dict[str, Any], ans: Dict[str, Any]) -> Tuple[bool, str]:
    """Decide with checker one's own kernel; malformed/exhausted inputs fail closed."""
    try:
        return _check_exact(case, ans)
    except (BudgetExceeded, RecursionError, ValueError, TypeError, KeyError, IndexError) as error:
        return False, f"Certificate not verified: {error}"


def _check_exact(case: Dict[str, Any], ans: Dict[str, Any]) -> Tuple[bool, str]:
    if not isinstance(ans, dict):
        return False, "Answer must be a dictionary"

    if ans.get("case_id") != case.get("case_id"):
        return False, f"case_id mismatch: expected {case.get('case_id')}, got {ans.get('case_id')}"

    status = ans.get("status")
    if status not in {"SOLVED", "REFUSED"}:
        return False, f"Invalid status: {status}"

    task = case.get("task", "COMPLETE")

    if status == "REFUSED":
        if "reason" not in ans:
            return False, "Missing refusal reason"
        return True, f"Valid refusal with reason: {ans['reason']}"

    # Status is SOLVED
    if task == "COMPLETE":
        for field in ["converged", "rules_count", "rules", "joinability_certificates_count"]:
            if field not in ans:
                return False, f"Missing field in COMPLETE task: {field}"

        rules_list = ans["rules"]
        if not isinstance(rules_list, list) or len(rules_list) != ans["rules_count"]:
            return False, "rules list does not match rules_count"

        # Parse rules and check termination ordering
        precedence = case.get("precedence")
        order = precedence or DEFAULT_PRECEDENCE
        parsed_rules: List[Tuple[T, T]] = []
        for r_entry in rules_list:
            if not isinstance(r_entry, dict) or "lhs" not in r_entry or "rhs" not in r_entry:
                return False, f"Malformed rule entry: {r_entry}"
            try:
                lhs = _parse_term(r_entry["lhs"])
                rhs = _parse_term(r_entry["rhs"])
            except Exception as e:
                return False, f"Failed parsing rule: {r_entry}: {e}"

            if not lpo_gt(lhs, rhs, order):
                return (
                    False,
                    f"Rule fails reduction ordering: {r_entry['lhs']} is not > {r_entry['rhs']}",
                )
            parsed_rules.append((lhs, rhs))

        # Check local confluence via critical pairs
        cps = _critical_pairs(parsed_rules)
        for c1, c2 in cps:
            norm1 = _normalize(c1, parsed_rules)
            norm2 = _normalize(c2, parsed_rules)
            if norm1 != norm2:
                return (
                    False,
                    f"Rules not confluent! Critical pair ({c1}, {c2}) reduces to distinct normal forms: {norm1} != {norm2}",
                )

        # Verify that all original input equations join under the submitted rules
        for eq_pair in case.get("equations", []):
            try:
                s_t = _parse_term(str(eq_pair[0]))
                t_t = _parse_term(str(eq_pair[1]))
                s_norm = _normalize(s_t, parsed_rules)
                t_norm = _normalize(t_t, parsed_rules)
                if s_norm != t_norm:
                    return (
                        False,
                        f"Input equation {eq_pair} is not joinable under submitted TRS: {s_norm} != {t_norm}",
                    )
            except Exception as e:
                return False, f"Error validating input equation {eq_pair}: {e}"

        # Soundness: every submitted rule must follow from the input equations. The judge's own
        # completion (judge_completion.py; budget independent of the case's max_steps) decides it.
        try:
            input_eqs = [(str(eq[0]), str(eq[1])) for eq in case.get("equations", [])]
        except (TypeError, IndexError, KeyError) as e:
            return False, f"Cannot read input equations for the soundness check: {e}"
        sound, detail = follows_from(
            input_eqs, precedence, [(r["lhs"], r["rhs"]) for r in rules_list]
        )
        if sound is None:
            return False, f"Soundness not certified: {detail}"
        if not sound:
            return False, f"Unsound completion: {detail}"

        return (
            True,
            f"Convergent TRS verified with {len(parsed_rules)} rules and 0 unjoinable critical pairs",
        )

    elif task == "CHECK_CONFLUENCE":
        if type(ans.get("is_confluent")) is not bool:
            return False, "is_confluent must be a strict bool"

        # As in the published task, the input rule system is assumed terminating.
        # Recompute its critical-pair criterion without querying a proposer.
        rules = _rules(case["rules"])
        is_confluent = all(
            _normalize(left, rules) == _normalize(right, rules)
            for left, right in _critical_pairs(rules)
        )
        if ans["is_confluent"] != is_confluent:
            return (
                False,
                f"Confluence mismatch: expected {is_confluent}, got {ans['is_confluent']}",
            )

        return True, f"Confluence check verified: is_confluent={ans['is_confluent']}"

    elif task == "REDUCE":
        if "normal_form" not in ans or "term" not in ans:
            return False, "Missing normal_form or term field"

        if ans["term"] != case["term"]:
            return False, "Submitted term does not match the case term"
        rules = _rules(case.get("rules", []))
        expected = _term_text(_normalize(_parse_term(case["term"]), rules))
        if ans["normal_form"] != expected:
            return (
                False,
                f"Normal form mismatch: expected {expected}, got {ans['normal_form']}",
            )

        return True, f"Term reduced to unique normal form {ans['normal_form']}"

    return False, f"Unknown task: {task}"
