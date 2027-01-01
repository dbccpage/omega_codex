use omega_operad_canon::{type_by_id, DdcOp, OperadColour, Status, TermsFacet};
use serde::de::{value::StrDeserializer, IntoDeserializer};
use serde::Deserialize;

#[test]
fn registered_colour_typed_and_serde_readers_agree() {
    let typed = OperadColour::from_name("Audit").unwrap();
    let wire: StrDeserializer<'_, serde::de::value::Error> = "Audit".into_deserializer();
    let decoded = OperadColour::deserialize(wire).unwrap();
    assert_eq!(typed, OperadColour::Audit);
    assert_eq!(decoded, typed);
    assert_eq!(decoded.as_str(), "Audit");
    assert_eq!(OperadColour::NAMES.len(), 10);
}

#[test]
fn both_colour_readers_refuse_an_undeclared_name() {
    assert_eq!(OperadColour::from_name("w03_foreign_colour"), None);
    let wire: StrDeserializer<'_, serde::de::value::Error> =
        "w03_foreign_colour".into_deserializer();
    let error = OperadColour::deserialize(wire).unwrap_err().to_string();
    assert!(error.starts_with("unknown variant `w03_foreign_colour`"));
}

#[test]
fn obs04_settled_entries_and_terms_facet_are_consistent() {
    let motif = type_by_id("operand_ddc_motif").unwrap();
    assert_eq!(motif.status, Status::Settled);
    assert!(!motif.values.contains(&"CP"));
    assert!(motif.values.contains(&"CM"));
    for word in motif.values {
        assert!(
            word.chars()
                .all(|c| DdcOp::from_canonical_letter(&c.to_string()).is_some()),
            "motif {word} has non-DDC letter"
        );
    }

    let op_col = type_by_id("operand_colour").unwrap();
    assert_eq!(op_col.status, Status::Settled);
    assert_eq!(op_col.values, OperadColour::NAMES);

    let obs_cls = type_by_id("obstruction_class").unwrap();
    assert_eq!(obs_cls.status, Status::Settled);

    let terms = type_by_id("lifecycle_terms").unwrap();
    assert_eq!(terms.status, Status::Settled);
    assert_eq!(terms.values, TermsFacet::NAMES);
    assert_eq!(TermsFacet::from_name("Held"), Some(TermsFacet::Held));
    assert_eq!(
        TermsFacet::from_legacy_name("Admitted"),
        Some(TermsFacet::Held)
    );
    assert_eq!(
        TermsFacet::from_legacy_name("Unadmitted"),
        Some(TermsFacet::Unheld)
    );
}
