//! Manifest and sealed-key falsifiers. AuthorityEffect: None.
mod common;
use common::{spec, temp_dir, RULE_A};
use omega_woland_bench::manifest::{
    estimate_cost_microusd, freeze, load_manifest, open_key, planned_calls, refuse_over_cap,
    validate_pin, KEYS_FILE, MANIFEST_FILE,
};
use std::collections::BTreeSet;

#[test]
fn freeze_is_deterministic() {
    let (a, b) = (temp_dir("det_a"), temp_dir("det_b"));
    let ha = freeze(&spec(42, Some(4)), RULE_A, &a).expect("a");
    let hb = freeze(&spec(42, Some(4)), RULE_A, &b).expect("b");
    assert_eq!(ha, hb);
    assert_ne!(ha, freeze(&spec(43, Some(4)), RULE_A, &temp_dir("det_c")).expect("c"));
}

#[test]
fn manifest_holds_no_truth_and_no_seed() {
    let dir = temp_dir("truth");
    freeze(&spec(4242, Some(4)), RULE_A, &dir).expect("freeze");
    let text = std::fs::read_to_string(dir.join(MANIFEST_FILE)).expect("read");
    for word in ["\"truth\"", "\"gauge\"", "\"cycle\"", "\"carrier\"", "\"beaten_by\"", "4242"] {
        assert!(!text.contains(word), "{word} leaked into the manifest");
    }
    let (manifest, _) = load_manifest(&dir).expect("load");
    assert_eq!(manifest.authority_effect, "None");
    assert_eq!(manifest.key_commitments.len(), manifest.instances.iter().filter(|i| i.parts.is_empty()).count());
}

#[test]
fn key_opens_only_after_settlement() {
    let dir = temp_dir("settle");
    freeze(&spec(7, Some(2)), RULE_A, &dir).expect("freeze");
    let (manifest, _) = load_manifest(&dir).expect("load");
    let id = manifest.instances[0].id.clone();
    assert_eq!(open_key(&dir, &manifest, &id, &BTreeSet::new()).unwrap_err().code(), "KEY_NOT_SETTLED");
    let settled = BTreeSet::from([id.clone()]);
    assert_eq!(open_key(&dir, &manifest, &id, &settled).expect("open").instance.id, id);
}

#[test]
fn tampered_key_line_is_refused() {
    let dir = temp_dir("tamper");
    freeze(&spec(7, Some(2)), RULE_A, &dir).expect("freeze");
    let (manifest, _) = load_manifest(&dir).expect("load");
    let id = manifest.instances[0].id.clone();
    let path = dir.join(KEYS_FILE);
    let text = std::fs::read_to_string(&path).expect("keys");
    let tampered = text.replacen("\"flipped\":false", "\"flipped\":true", 1);
    assert_ne!(tampered, text);
    std::fs::write(&path, tampered).expect("write");
    let settled: BTreeSet<String> = manifest.instances.iter().map(|i| i.id.clone()).collect();
    let refused = manifest
        .instances
        .iter()
        .filter(|i| i.parts.is_empty())
        .filter(|i| open_key(&dir, &manifest, &i.id, &settled).is_err())
        .count();
    assert_eq!(refused, 1);
    let _ = id;
}

#[test]
fn freeze_refuses_existing_dir_unset_seed_and_missing_price() {
    let dir = temp_dir("exists");
    std::fs::create_dir_all(&dir).expect("mkdir");
    assert_eq!(freeze(&spec(1, Some(1)), RULE_A, &dir).unwrap_err().code(), "DIR_EXISTS");
    assert_eq!(freeze(&spec(0, Some(1)), RULE_A, &temp_dir("seed0")).unwrap_err().code(), "SEED_UNSET");
    let committed: omega_woland_bench::manifest::Phase1Spec =
        serde_json::from_str(common::SPEC).expect("spec");
    assert_eq!(validate_pin(&committed.model).unwrap_err().code(), "PRICE_ROW_MISSING");
}

#[test]
fn decimal_price_is_refused() {
    let mut pin = common::pin();
    pin.price_in = "0.15".into();
    assert_eq!(validate_pin(&pin).unwrap_err().code(), "PRICE_NOT_FRACTION");
    pin.price_in = "3/0".into();
    assert_eq!(validate_pin(&pin).unwrap_err().code(), "PRICE_ROW_MISSING");
    pin.price_in = "3/20".into();
    pin.router = "openrouter".into();
    assert_eq!(validate_pin(&pin).unwrap_err().code(), "ROUTER_UNKNOWN");
}

#[test]
fn estimate_over_cap_refuses_and_full_spec_fits_five_dollars() {
    let dir = temp_dir("cap");
    freeze(&spec(9, None), RULE_A, &dir).expect("freeze");
    let (mut manifest, _) = load_manifest(&dir).expect("load");
    assert!(planned_calls(&manifest) <= 720, "planned {}", planned_calls(&manifest));
    let estimate = estimate_cost_microusd(&manifest).expect("estimate");
    refuse_over_cap(&manifest, &estimate).expect("fits the $5 cap at gpt-4o-mini prices");
    manifest.spec.cap_microusd = 1;
    assert_eq!(refuse_over_cap(&manifest, &estimate).unwrap_err().code(), "OVER_CAP");
}

#[test]
fn composites_reuse_earlier_texts_byte_for_byte() {
    let dir = temp_dir("composite");
    freeze(&spec(11, Some(4)), RULE_A, &dir).expect("freeze");
    let (manifest, _) = load_manifest(&dir).expect("load");
    let composites: Vec<_> = manifest.test_instances("T9a").collect();
    assert_eq!(composites.len(), 4);
    for c in composites {
        assert_eq!(c.parts.len(), 3);
        let seen = c.parts.iter().filter(|p| manifest.instance(p).is_some_and(|i| i.test == "T3")).count();
        assert_eq!(seen, 2);
        let texts = omega_woland_bench::composite::split_parts(&c.text, 3).expect("split");
        for (part, text) in c.parts.iter().zip(&texts) {
            assert_eq!(&manifest.instance(part).expect("part").text, text);
        }
    }
}
