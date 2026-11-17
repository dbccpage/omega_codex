"""Domain checks that remain after the studio app left the tree."""

from normal_forms.domain.bqnf_validator import BqnfBoundary, BqnfCdcEvent, BqnfValidator

FINANCIAL_LEDGER_BOUNDARY = {
    "relations": ["sales"],
    "attributes": ["amount", "status", "region"],
    "predicates": ["status = paid"],
    "aggregates": ["SUM(amount)", "MAX(amount)"],
    "groups": ["region"],
}


def test_domain_relation_scope_precedes_image_validation():
    boundary = BqnfBoundary.from_dict(FINANCIAL_LEDGER_BOUNDARY)
    assert BqnfValidator.evaluate(boundary, BqnfCdcEvent("INSERT", "unrelated")).decision == "Preserve"
    assert BqnfValidator.evaluate(boundary, BqnfCdcEvent("TRUNCATE", "sales")).decision == "Unsupported"
