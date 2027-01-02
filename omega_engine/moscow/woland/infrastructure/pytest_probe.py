"""Translate one pytest 9.1.1 JUnit report into a host probe. AuthorityEffect: None."""
from __future__ import annotations

import xml.etree.ElementTree as ET

from omega_engine_woland.use_cases.teamwork.finding import HostTestProbe


def probe_from_junit(*, action_id: str, node_id: str, junit_xml: bytes, exit_status: int,
                     artifact_digest: str, invocation_digest: str) -> HostTestProbe:
    """Parse supplied bytes only; never infer a passing test from exit status."""
    outcome = "INTERNAL_ERROR"
    executed = 0
    try:
        if type(junit_xml) is not bytes or len(junit_xml) > 4 * 1024 * 1024 or b"<!DOCTYPE" in junit_xml.upper():
            raise ValueError("report bytes refused")
        root = ET.fromstring(junit_xml)
        cases = list(root.iter("testcase"))
        suites = list(root.iter("testsuite"))
        if len(cases) == 0 and len(suites) == 1:
            suite = suites[0]
            if suite.get("tests") == "0" and exit_status == 4:
                outcome = "NOT_FOUND"
            elif suite.get("errors") == "0" and exit_status == 2:
                outcome = "INTERRUPTED"
        elif len(cases) == 1:
            case = cases[0]
            nodes = node_id.split("::")
            module = nodes[0].removesuffix(".py").replace("/", ".")
            classname = ".".join([module, *nodes[1:-1]])
            name = nodes[-1] if len(nodes) > 1 else ""
            children = list(case)
            if len(children) == 1 and children[0].tag == "error" and children[0].get("message") == "collection failure":
                if case.get("classname", "") == "" and case.get("name") == module:
                    outcome = "COLLECTION_ERROR"
            elif len(nodes) > 1 and case.get("classname") == classname and case.get("name") == name:
                if not children:
                    outcome, executed = "PASSED", 1
                elif len(children) == 1 and children[0].tag == "failure":
                    outcome = "UNEXPECTED_PASS" if children[0].get("message", "").startswith("[XPASS(strict)]") else "FAILED"
                    executed = 1
                elif len(children) == 1 and children[0].tag == "skipped":
                    skipped_type = children[0].get("type")
                    if skipped_type == "pytest.skip":
                        outcome = "SKIPPED"
                    elif skipped_type == "pytest.xfail":
                        outcome = "EXPECTED_FAILURE"
    except (ET.ParseError, ValueError, TypeError):
        pass
    return HostTestProbe(action_id=action_id, test=node_id, outcome=outcome, executed=executed,
                         exit_status=exit_status, artifact_digest=artifact_digest, invocation_digest=invocation_digest)
