"""Freeze exact measurements and receipt-bound checks before their native port."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from omega_engine_operations.domain.rop.result import Refusal
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    MeasurementStatus,
    ObstructionMeasurementV1,
    canonical_rational,
    parse_exact_rational,
    sha256_ref,
)


def refusal(exc):
    code = (
        "WOLAND_EVIDENCE_TYPE_ERROR"
        if isinstance(exc, TypeError)
        else "WOLAND_EVIDENCE_VALUE_ERROR"
    )
    return {"error": Refusal(code, str(exc), "omega_engine_woland.domain.evidence").to_dict()}


def measurement_wire(data):
    return {
        **data,
        "status": data["status"].value,
        "phi1": None if data.get("phi1") is None else canonical_rational(data["phi1"]),
        "gamma2": None if data.get("gamma2") is None else canonical_rational(data["gamma2"]),
        "dual_witness": [
            [edge, canonical_rational(value)] for edge, value in data.get("dual_witness", ())
        ],
    }


def main():
    rows = []
    measured = dict(
        status=MeasurementStatus.MEASURED,
        backend="exact.host",
        phi1=Fraction(0),
        gamma2=Fraction(0),
        defect_count=0,
        active_obstructions=(),
        certificate_verified=True,
        dual_witness=(),
        reason="",
    )
    not_measured = dict(
        status=MeasurementStatus.NOT_MEASURED,
        backend="null.host",
        phi1=None,
        gamma2=None,
        defect_count=0,
        active_obstructions=(),
        certificate_verified=False,
        dual_witness=(),
        reason="no scorer",
    )
    cases = [measured, not_measured]
    for phi, gamma in (
        (Fraction(1, 3), Fraction(0)),
        (Fraction(0), Fraction(1, 10**90)),
        (Fraction(10**90, 7), Fraction(2, 3)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
    ):
        cases.append({**measured, "phi1": phi, "gamma2": gamma})
    cases += [
        {**measured, "certificate_verified": False},
        {**measured, "backend": " \u001f"},
        {**measured, "phi1": None},
        {**measured, "gamma2": None},
        {**measured, "defect_count": -1},
        {**measured, "defect_count": 1},
        {**measured, "defect_count": 2, "active_obstructions": ("x", "x")},
        {
            **measured,
            "defect_count": 1,
            "active_obstructions": ("Φ1",),
            "dual_witness": (("(0, 1)", Fraction(-2, 3)),),
        },
        {**not_measured, "reason": ""},
        {**not_measured, "phi1": Fraction(0)},
        {**not_measured, "gamma2": Fraction(0)},
        {**not_measured, "certificate_verified": True},
        {**not_measured, "dual_witness": (("e", Fraction(0)),)},
        {**not_measured, "defect_count": 10**90, "active_obstructions": ("diagnostic",)},
    ]
    for case in cases:
        try:
            value = ObstructionMeasurementV1(**case)
            expected = {
                "ok": value.to_dict(),
                "is_measured": value.is_measured,
                "is_exact_joint_zero": value.is_exact_joint_zero(),
                "has_open_obstruction": value.has_open_obstruction(),
            }
        except (TypeError, ValueError) as exc:
            expected = refusal(exc)
        rows.append(dict(op="measurement", input=measurement_wire(case), expected=expected))
    receipt = (
        b'{"verdict":"ACCEPTED","checker_id":"host.check","candidate_content_sha256":"'
        + sha256_ref(b"answer").encode()
        + b'"}'
    )
    check = dict(
        verdict=CheckerVerdict.ACCEPTED,
        candidate_id="candidate",
        candidate_content_sha256=sha256_ref(b"answer"),
        checker_id="host.check",
        checker_receipt_sha256=sha256_ref(receipt),
        checker_receipt_bytes=receipt,
        reason="",
    )
    absent = {
        **check,
        "verdict": CheckerVerdict.NOT_MEASURED,
        "checker_receipt_sha256": None,
        "checker_receipt_bytes": b"",
        "reason": "no checker",
    }
    cases = [
        check,
        absent,
        {**check, "verdict": CheckerVerdict.REJECTED},
        {**check, "candidate_id": ""},
        {**check, "checker_id": "\u001e"},
        {**check, "candidate_content_sha256": "sha256:" + "A" * 64},
        {**check, "candidate_content_sha256": "sha256:short"},
        {**check, "checker_receipt_bytes": b""},
        {**check, "checker_receipt_sha256": "sha256:" + "0" * 64},
        {**check, "checker_receipt_sha256": None},
        {
            **check,
            "checker_receipt_bytes": b"\x00\xff",
            "checker_receipt_sha256": sha256_ref(b"\x00\xff"),
        },
        {**absent, "reason": " \t"},
        {**absent, "checker_receipt_sha256": sha256_ref(receipt)},
        {**absent, "checker_receipt_bytes": receipt},
        {**check, "candidate_id": "核🙂", "checker_id": "host e\u0301"},
    ]
    bindings = [
        dict(candidate_id=identifier, artifact_refs=refs)
        for identifier, refs in (
            ("candidate", (sha256_ref(b"answer"),)),
            ("other", (sha256_ref(b"answer"),)),
            ("candidate", ()),
            ("candidate", (sha256_ref(b"other"), sha256_ref(b"answer"))),
        )
    ]
    for case in cases:
        try:
            value = CandidateCheckV1(**case)
            expected = {
                "ok": value.to_dict(),
                "can_authorize": value.can_authorize,
                "bindings": [value.binds(**binding) for binding in bindings],
            }
        except (TypeError, ValueError) as exc:
            expected = refusal(exc)
        wire = {
            **case,
            "verdict": case["verdict"].value,
            "checker_receipt_hex": case["checker_receipt_bytes"].hex(),
        }
        del wire["checker_receipt_bytes"]
        rows.append(dict(op="candidate_check", input=wire, bindings=bindings, expected=expected))
    for value in (
        0,
        -1,
        10**90,
        "0",
        "-0",
        "2/4",
        " -3/9 \u001f",
        "01",
        "+1",
        "1/0",
        "1/01",
        "1/-2",
        "1.0",
        "1e2",
        "",
        True,
        False,
        None,
        1.25,
        [],
        {},
    ):
        try:
            expected = {"ok": canonical_rational(parse_exact_rational(value))}
        except (TypeError, ValueError) as exc:
            expected = refusal(exc)
        rows.append(dict(op="rational", input=value, expected=expected))
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists())
    path = root / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_evidence_v1.json"
    path.write_text(
        json.dumps({"timing": "pre-implementation", "vectors": rows}, ensure_ascii=False, indent=2)
        + "\n",
        encoding="utf-8",
    )
    print(
        f"Frozen {len(rows)} measurement, candidate-check and strict-rational vectors before implementation."
    )


if __name__ == "__main__":
    main()
