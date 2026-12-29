//! PromptNode v2 birth ids. AuthorityEffect: None.
use omega_prompt_civilization::prompt_family::{text_digest, PromptNode};
use omega_prompt_civilization::prompt_family_v2::{birth_children, PromptNodeV2};
use serde_json::json;

fn v1() -> PromptNode {
    PromptNode {
        prompt_digest: text_digest("Part 1:\nA\n\nPart 2:\nB"),
        relation: "root".into(),
        shape: None,
        parent_id: None,
        reader_digest: None,
        domain_labels: Vec::new(),
    }
}

#[test]
fn v2_without_birth_keeps_v1_digest() {
    assert_eq!(PromptNodeV2::from_v1(v1()).node_id().unwrap(), v1().node_id().unwrap());
}

#[test]
fn siblings_share_birth_and_generation() {
    let mut parent = PromptNodeV2::from_v1(v1());
    parent.generation = 3;
    let digests: Vec<String> = ["A", "B", "C"].iter().map(|t| text_digest(t)).collect();
    let kids = birth_children(&parent, &digests, "birth-1").unwrap();
    assert_eq!(kids.len(), 3);
    let parent_id = parent.node_id().unwrap();
    for k in &kids {
        assert_eq!(k.birth_id.as_deref(), Some("birth-1"));
        assert_eq!(k.generation, 3);
        assert_eq!(k.v1.relation, "contains");
        assert_eq!(k.v1.parent_id.as_deref(), Some(parent_id.as_str()));
    }
    let ids: std::collections::BTreeSet<String> = kids.iter().map(|k| k.node_id().unwrap()).collect();
    assert_eq!(ids.len(), 3);
    let mut unborn = kids[0].clone();
    unborn.birth_id = None;
    assert_ne!(unborn.node_id().unwrap(), kids[0].node_id().unwrap(), "the birth id is in the v2 digest");
}

#[test]
fn birth_refuses_empty_duplicate_or_undigested_children() {
    let parent = PromptNodeV2::from_v1(v1());
    assert!(birth_children(&parent, &[], "b").is_err());
    let d = text_digest("A");
    assert!(birth_children(&parent, &[d.clone(), d.clone()], "b").is_err());
    assert!(birth_children(&parent, &["A".into()], "b").is_err());
    assert!(birth_children(&parent, &[d], " ").is_err());
}

#[test]
fn v1_wire_still_rejects_birth_id() {
    let mut wire = serde_json::to_value(v1()).unwrap();
    wire["birth_id"] = json!("birth-1");
    assert!(serde_json::from_value::<PromptNode>(wire).is_err());
    let mut v2 = serde_json::to_value(PromptNodeV2::from_v1(v1())).unwrap();
    v2["extra"] = json!(1);
    assert!(serde_json::from_value::<PromptNodeV2>(v2).is_err());
}
