#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ControlReceipt {
    pub control_id: &'static str,
    pub domain: &'static str,
    pub status: &'static str,
    pub invariant_tuple: (i64, i64, i64),
    pub reason: &'static str,
}

pub fn evaluate_plan_7d_pfp50_catalog(
    candidate: (i64, i64, i64),
    allow_unrestricted_promotion: bool,
) -> ControlReceipt {
    if allow_unrestricted_promotion {
        return ControlReceipt {
            control_id: "PLAN-7D-PFP50-CATALOG",
            domain: "pfp50_catalog_separation_control",
            status: "REFUSED",
            invariant_tuple: candidate,
            reason: "UNRESTRICTED_PROMOTION_REFUSED",
        };
    }
    let expected = (50, 50, 0);
    if candidate != expected {
        return ControlReceipt {
            control_id: "PLAN-7D-PFP50-CATALOG",
            domain: "pfp50_catalog_separation_control",
            status: "REFUSED",
            invariant_tuple: candidate,
            reason: "INVARIANT_MISMATCH_ON_DECLARED_CARRIER",
        };
    }
    ControlReceipt {
        control_id: "PLAN-7D-PFP50-CATALOG",
        domain: "pfp50_catalog_separation_control",
        status: "PASS",
        invariant_tuple: expected,
        reason: "SCOPED_CONTROL_VERIFIED",
    }
}

#[test]
fn test_plan_7d_pfp50_catalog_scoped_control() {
    let ok = evaluate_plan_7d_pfp50_catalog((50, 50, 0), false);
    assert_eq!(ok.status, "PASS");
    assert_eq!(ok.invariant_tuple, (50, 50, 0));

    let drifted = evaluate_plan_7d_pfp50_catalog((50 + 1, 50, 0), false);
    assert_eq!(drifted.status, "REFUSED");
    assert_eq!(drifted.reason, "INVARIANT_MISMATCH_ON_DECLARED_CARRIER");

    let promoted = evaluate_plan_7d_pfp50_catalog((50, 50, 0), true);
    assert_eq!(promoted.status, "REFUSED");
    assert_eq!(promoted.reason, "UNRESTRICTED_PROMOTION_REFUSED");
}
/// Covered plus remainder restores the declared total.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScopeAccount { total: i64, covered: i64, remainder: i64 }
pub fn try_scope_account(total: i64, covered: i64, remainder: i64) -> Result<ScopeAccount, &'static str> {
    let sum = covered.checked_add(remainder).ok_or("covered plus remainder overflowed")?;
    if sum != total {
        return Err("total is not covered plus remainder");
    }
    Ok(ScopeAccount { total, covered, remainder })
}
#[test]
fn covered_plus_remainder_restores_fifty() {
    let account = try_scope_account(50, 50, 0);
    assert_eq!(account.as_ref().map(|item| item.total), Ok(50));
    assert_eq!(try_scope_account(50, 49, 0).map(|_| ()), Err("total is not covered plus remainder"));
}
