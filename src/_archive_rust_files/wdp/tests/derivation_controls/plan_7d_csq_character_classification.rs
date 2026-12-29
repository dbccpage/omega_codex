#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ControlReceipt {
    pub control_id: &'static str,
    pub domain: &'static str,
    pub status: &'static str,
    pub invariant_tuple: (i64, i64, i64),
    pub reason: &'static str,
}

pub fn evaluate_plan_7d_csq_character_classification(
    candidate: (i64, i64, i64),
    allow_unrestricted_promotion: bool,
) -> ControlReceipt {
    if allow_unrestricted_promotion {
        return ControlReceipt {
            control_id: "PLAN-7D-CSQ-CHARACTER-CLASSIFICATION",
            domain: "dyadic_character_integer_classification",
            status: "REFUSED",
            invariant_tuple: candidate,
            reason: "UNRESTRICTED_PROMOTION_REFUSED",
        };
    }
    let expected = (8, 8, 1);
    if candidate != expected {
        return ControlReceipt {
            control_id: "PLAN-7D-CSQ-CHARACTER-CLASSIFICATION",
            domain: "dyadic_character_integer_classification",
            status: "REFUSED",
            invariant_tuple: candidate,
            reason: "INVARIANT_MISMATCH_ON_DECLARED_CARRIER",
        };
    }
    ControlReceipt {
        control_id: "PLAN-7D-CSQ-CHARACTER-CLASSIFICATION",
        domain: "dyadic_character_integer_classification",
        status: "PASS",
        invariant_tuple: expected,
        reason: "SCOPED_CONTROL_VERIFIED",
    }
}

#[test]
fn test_plan_7d_csq_character_classification_scoped_control() {
    let ok = evaluate_plan_7d_csq_character_classification((8, 8, 1), false);
    assert_eq!(ok.status, "PASS");
    assert_eq!(ok.invariant_tuple, (8, 8, 1));

    let drifted = evaluate_plan_7d_csq_character_classification((8 + 1, 8, 1), false);
    assert_eq!(drifted.status, "REFUSED");
    assert_eq!(drifted.reason, "INVARIANT_MISMATCH_ON_DECLARED_CARRIER");

    let promoted = evaluate_plan_7d_csq_character_classification((8, 8, 1), true);
    assert_eq!(promoted.status, "REFUSED");
    assert_eq!(promoted.reason, "UNRESTRICTED_PROMOTION_REFUSED");
}
/// Bijection of the order-8 carrier onto 0..8. Image count equals the order, and the identity label 0 occurs once.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DyadicLabeling { order: u64, images: u64, identity_hits: u64 }
pub fn try_dyadic_labeling(labels: &[u8]) -> Result<DyadicLabeling, &'static str> {
    if labels.len() != 8 {
        return Err("this control's carrier has order 8");
    }
    let mut seen = [0u8; 8];
    let mut identity_hits = 0u64;
    for &label in labels {
        let slot = seen.get_mut(usize::from(label)).ok_or("a label lies outside 0..8")?;
        if *slot != 0 {
            return Err("a label is repeated");
        }
        *slot = 1;
        if label == 0 {
            identity_hits += 1;
        }
    }
    let images = seen.iter().filter(|&&s| s != 0).count() as u64;
    if images != 8 || identity_hits != 1 {
        return Err("a bijection of an order-8 carrier hits the identity once");
    }
    Ok(DyadicLabeling { order: 8, images, identity_hits })
}
#[test]
fn the_identity_permutation_has_order_eight_and_one_identity() {
    let labeling = try_dyadic_labeling(&[0, 1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(labeling.as_ref().map(|item| (item.order, item.images, item.identity_hits)), Ok((8, 8, 1)));
    assert_eq!(try_dyadic_labeling(&[0, 0, 2, 3, 4, 5, 6, 7]).map(|_| ()), Err("a label is repeated"));
}
