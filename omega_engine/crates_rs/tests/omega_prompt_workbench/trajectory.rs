//! Slices S1 and S2: the purity trajectory with its companion gate vector, and
//! the clause-restart carrier. Exact values, asserted as rationals. No float
//! token or literal appears here: decimals are checked as text or through the
//! crate's integer rounding.

mod common;
use common::*;
use num_bigint::BigInt;
use omega_number_theory::Rational;
use omega_prompt_workbench::quantum::exact::{self, ExactState};
use omega_prompt_workbench::restart::{self, restart_state};
use omega_prompt_workbench::trajectory::{
    self, build, ChecksSummary, PointInput, PointKind, Preserve,
};
use omega_prompt_workbench::{prepare, receipt, FamilyChoice};
use serde_json::{json, Value};

const OPERADS: &str = include_str!("fixtures/supplier_operads.json");
const SENTENCE: &str =
    " If part of this cannot be done or established, say which part and why, instead of guessing.";

fn rat(s: &str) -> Rational {
    let (n, d) = s.split_once('/').unwrap_or((s, "1"));
    Rational::new(n.parse::<BigInt>().unwrap(), d.parse::<BigInt>().unwrap())
}

/// A rational rounded to `sig` significant digits by the crate's integer code.
fn rounded(exact_text: &str, sig: u32) -> String {
    exact::significant_text(&rat(exact_text), sig)
}

fn operads() -> Value {
    serde_json::from_str(OPERADS).unwrap()
}

/// The supplier operads shape, with `texts` as the leaves of `text` found in
/// order from byte 0 (each leaf must be a substring found after the last).
fn operads_for(text: &str, leaves: &[&str], residual: i64) -> Value {
    let mut o = operads();
    let mut at = 0usize;
    let mut out = Vec::new();
    for (i, l) in leaves.iter().enumerate() {
        let start = at + text[at..].find(l).expect("leaf in text");
        out.push(
            json!({"colour": "Task", "id": format!("c{i}"), "start_byte": start,
            "end_byte": start + l.len(), "text": l}),
        );
        at = start + l.len();
    }
    o["tree"]["leaves"] = Value::Array(out);
    if residual == 0 {
        o["witnesses"] = json!([]);
        o["operations"] = json!([]);
        o["l1_residual"]["value"] = json!(0);
        o["l1_residual"]["terms"] = json!([]);
    }
    o
}

const CLAUSES: [&str; 5] = [
    "Recommend the best supplier for 100 laptops.",
    "A costs $900 each and can deliver in 20 days.",
    "B costs $970 each and can deliver in 10 days.",
    "The budget is $100,000 and we need them in 14 days.",
    "Keep the answer short and don't make up missing details.",
];

fn required() -> Vec<String> {
    supplier()
        .family
        .facts
        .iter()
        .map(|f| f.text.clone())
        .collect()
}

fn seed_x(k: usize) -> (String, Vec<&'static str>) {
    let text = vec![SUPPLIER_SEED; k].join(" ");
    let mut leaves = Vec::new();
    for _ in 0..k {
        leaves.extend(CLAUSES);
    }
    (text, leaves)
}

fn point<'a>(kind: PointKind, text: &'a str, op: Option<&'a Value>, p: Preserve) -> PointInput<'a> {
    PointInput {
        kind,
        label: kind.name().to_owned(),
        text,
        operads: op,
        preserve: p,
        checks: None,
    }
}

fn gate<'a>(p: &'a Value, id: &str) -> &'a Value {
    p["gates"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| g["id"] == id)
        .unwrap()
}

// ------------------------------------------------------------------ S1

#[test]
fn s1a_p0_purity_is_exactly_22441_over_215040() {
    let t = trajectory::of_run(&supplier());
    let p0 = &t["points"][0];
    assert_eq!(p0["id"], "P0");
    assert_eq!(p0["kind"], "seed");
    assert_eq!(p0["tokens"], 48);
    assert_eq!(
        p0["quantum_picture"]["purity_current"]["exact"],
        "22441/215040"
    );
    assert_eq!(
        p0["quantum_picture"]["purity_restart"]["exact"],
        "18803/165888"
    );
    assert_eq!(p0["verdict"]["status"], "start");
    assert_eq!(p0["residual"]["l1_weight"], 2);
    assert_eq!(p0["residual"]["witnesses"], json!(["AP_PROMPT_009"]));
}

#[test]
fn s1b_recorded_v5_template_point_purity_overlap_hs_and_distinct_content() {
    // These exact diagnostics belong to the recorded v5 text. Production
    // formatting may evolve; it must not silently redefine historical numbers.
    let mut run = supplier();
    run.prompts.user = include_str!("fixtures/v5_supplier_user_prompt.txt").to_owned();
    let t = trajectory::of_run(&run);
    let p1 = &t["points"][1];
    assert_eq!(p1["kind"], "template");
    assert_eq!(p1["tokens"], 409);
    let q = &p1["quantum_picture"];
    let purity = q["purity_current"]["exact"].as_str().unwrap();
    assert_eq!(
        purity,
        "25448399665587184449643572910981/115923938132983778864557922051712"
    );
    assert_eq!(rounded(purity, 6), "0.219527");
    let overlap = q["overlap_previous"]["exact"].as_str().unwrap();
    assert_eq!(rounded(overlap, 5), "0.053513");
    let hs = q["hs_distance_squared_previous"]["exact"].as_str().unwrap();
    assert_eq!(rounded(hs, 6), "0.216858");
    // The restart carrier of the template: 27 lines, 149815255/2466056502.
    assert_eq!(q["purity_restart"]["exact"], "149815255/2466056502");
    assert_eq!(p1["clauses"]["clause_source"], "lines");
    assert_eq!(p1["clauses"]["clause_count"], 27);
    assert_eq!(rounded("2466056502/149815255", 4), "16.46");
    // The template is composed, not repaired: it is never marked healthier.
    assert_eq!(p1["verdict"]["status"], "not_a_repair");
    assert_eq!(p1["verdict"]["healthier"], false);
    assert_eq!(gate(p1, "G3")["status"], "PASS");
    assert_eq!(gate(p1, "G6")["status"], "FAIL"); // 409 tokens against 48
    assert_eq!(gate(p1, "G1")["status"], "NOT_MEASURED");
}

#[test]
fn s1c_seed_times_16_has_purity_but_is_not_healthier() {
    let (text, leaves) = seed_x(16);
    let before = operads();
    // Give the x16 copy a cleared residual, so only G4 and G6 stand in the way.
    let after = operads_for(&text, &leaves, 0);
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            &text,
            Some(&after),
            Preserve::Subsequence,
        ),
    ];
    let t = build(&pts, &required());
    let p = &t["points"][1];
    let purity = p["quantum_picture"]["purity_current"]["exact"]
        .as_str()
        .unwrap();
    assert_eq!(rounded(purity, 6), "0.785735");
    assert_eq!(
        purity,
        "12499705724311568276311232286417199153/15908299310450657909093088914969587200"
    );
    assert_eq!(p["tokens"], 768);
    assert_eq!(gate(p, "G1")["status"], "PASS");
    assert_eq!(gate(p, "G2")["status"], "PASS");
    assert_eq!(gate(p, "G3")["status"], "PASS");
    assert_eq!(gate(p, "G4")["status"], "FAIL");
    assert_eq!(
        gate(p, "G4")["measure"],
        "600 duplicate-clause pairs (was 0)"
    );
    assert_eq!(gate(p, "G6")["status"], "FAIL");
    assert_eq!(p["verdict"]["healthier"], false);
    assert_eq!(p["verdict"]["status"], "not_healthier");
    assert_eq!(p["verdict"]["blocked_by"], json!(["G4", "G6"]));
    assert_eq!(t["healthier_points"], json!([]));
    // Its restart purity is the seed's, unchanged.
    assert_eq!(
        p["quantum_picture"]["purity_restart"]["exact"],
        "18803/165888"
    );
}

#[test]
fn s1d_refusal_sentence_lowers_purity_and_is_marked_healthier() {
    let text = format!("{SUPPLIER_SEED}{SENTENCE}");
    let before = operads();
    let mut leaves: Vec<&str> = CLAUSES.to_vec();
    leaves.push(SENTENCE.trim_start());
    let after = operads_for(&text, &leaves, 0);
    let span = (SUPPLIER_SEED.len(), text.len());
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            &text,
            Some(&after),
            Preserve::InsertedOnly(vec![span]),
        ),
    ];
    let t = build(&pts, &required());
    let p = &t["points"][1];
    let new = p["quantum_picture"]["purity_current"]["exact"]
        .as_str()
        .unwrap();
    assert_eq!(new, "3959801879/39207112750");
    assert_eq!(rounded(new, 6), "0.100997");
    // Purity fell: 3959801879/39207112750 < 22441/215040, by cross-multiplying.
    assert!(rat(new) < rat("22441/215040"));
    let overlap = p["quantum_picture"]["overlap_previous"]["exact"]
        .as_str()
        .unwrap();
    assert_eq!(rounded(overlap, 5), "0.08092"); // 0.080920
    let hs = p["quantum_picture"]["hs_distance_squared_previous"]["exact"]
        .as_str()
        .unwrap();
    assert_eq!(rounded(hs, 5), "0.043514");
    assert_eq!(gate(p, "G1")["status"], "PASS");
    assert_eq!(gate(p, "G1")["measure"], "L1 weight 2 to 0");
    assert_eq!(gate(p, "G5")["status"], "NOT_MEASURED");
    assert_eq!(p["verdict"]["healthier"], true);
    assert_eq!(p["verdict"]["status"], "healthier");
    assert_eq!(t["healthier_points"], json!(["P1"]));
}

#[test]
fn s1d_a_residual_that_does_not_fall_is_not_healthier() {
    // The same repaired text, but the engine still finds the witness.
    let text = format!("{SUPPLIER_SEED}{SENTENCE}");
    let before = operads();
    let after = operads_for(&text, &CLAUSES, 2);
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            &text,
            Some(&after),
            Preserve::Subsequence,
        ),
    ];
    let p = &build(&pts, &required())["points"][1];
    assert_eq!(gate(p, "G1")["status"], "PASS"); // not rising
    assert_eq!(p["verdict"]["healthier"], false);
    assert_eq!(p["verdict"]["blocked_by"], json!(["G1"]));
    // No operads for the new text: nothing is claimed, so nothing is healthier.
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(PointKind::Repair, &text, None, Preserve::Subsequence),
    ];
    let p = &build(&pts, &required())["points"][1];
    assert_eq!(gate(p, "G1")["status"], "NOT_MEASURED");
    assert_eq!(p["verdict"]["healthier"], false);
}

#[test]
fn s1_deleting_or_flooding_fails_the_gates_not_the_purity() {
    let before = operads();
    // First clause only: purity 79/392, fails G2 and G3.
    let first = CLAUSES[0];
    let after = operads_for(first, &CLAUSES[..1], 0);
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            first,
            Some(&after),
            Preserve::Subsequence,
        ),
    ];
    let p = &build(&pts, &required())["points"][1];
    assert_eq!(p["quantum_picture"]["purity_current"]["exact"], "79/392");
    assert_eq!(gate(p, "G2")["status"], "FAIL");
    assert_eq!(gate(p, "G3")["status"], "FAIL");
    assert_eq!(p["verdict"]["healthier"], false);
    // `laptops` x 1600: purity near 1, fails G2 and G6.
    let flood = vec!["laptops"; 1600].join(" ");
    let after = operads_for(&flood, &["laptops"], 0);
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            &flood,
            Some(&after),
            Preserve::Subsequence,
        ),
    ];
    let p = &build(&pts, &required())["points"][1];
    let purity = p["quantum_picture"]["purity_current"]["exact"]
        .as_str()
        .unwrap();
    assert_eq!(rounded(purity, 6), "0.991068");
    assert_eq!(gate(p, "G2")["status"], "FAIL");
    assert_eq!(gate(p, "G6")["status"], "FAIL");
    assert_eq!(p["verdict"]["healthier"], false);
}

#[test]
fn s1_g5_a_rejected_authority_check_blocks_and_fewer_accepted_fails() {
    let before = operads();
    let after = operads_for(SUPPLIER_SEED, &CLAUSES, 0);
    let mut a = point(
        PointKind::Seed,
        SUPPLIER_SEED,
        Some(&before),
        Preserve::Subsequence,
    );
    let mut b = point(
        PointKind::Repair,
        SUPPLIER_SEED,
        Some(&after),
        Preserve::Subsequence,
    );
    a.checks = Some(ChecksSummary {
        accepted: 15,
        total: 17,
        critical_rejected: vec![],
    });
    b.checks = Some(ChecksSummary {
        accepted: 14,
        total: 17,
        critical_rejected: vec![],
    });
    let t = build(&[a.clone(), b.clone()], &required());
    assert_eq!(gate(&t["points"][1], "G5")["status"], "FAIL");
    b.checks = Some(ChecksSummary {
        accepted: 15,
        total: 17,
        critical_rejected: vec![],
    });
    let t = build(&[a.clone(), b.clone()], &required());
    assert_eq!(gate(&t["points"][1], "G5")["status"], "PASS");
    assert_eq!(t["points"][1]["verdict"]["healthier"], true);
    b.checks = Some(ChecksSummary {
        accepted: 17,
        total: 17,
        critical_rejected: vec!["no_self_authority".to_owned()],
    });
    let t = build(&[a, b], &required());
    assert_eq!(gate(&t["points"][1], "G5")["status"], "FAIL");
    assert_eq!(t["points"][1]["verdict"]["healthier"], false);
}

#[test]
fn s1_a_repaired_run_goes_through_prepare_and_is_marked_healthier() {
    let mut r = req(SUPPLIER_SEED);
    r.apply_ops = vec!["HP_PROMPT_009".to_owned()];
    r.family = FamilyChoice::Auto;
    let run = prepare::prepare(&r, &env(), &FixtureAnalyzer).unwrap();
    let t = trajectory::of_run(&run);
    let kinds: Vec<&str> = t["points"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["kind"].as_str().unwrap())
        .collect();
    assert_eq!(kinds, ["seed", "repair", "template"]);
    let repair = &t["points"][1];
    assert_eq!(gate(repair, "G1")["measure"], "L1 weight 2 to 0");
    assert_eq!(gate(repair, "G3")["status"], "PASS"); // insertions only
    assert_eq!(repair["verdict"]["healthier"], true);
    assert_eq!(t["points"][2]["final"], true);
    assert_eq!(t["healthier_points"], json!(["P1"]));
}

#[test]
fn s1e_no_purity_is_written_without_the_gate_vector_beside_it() {
    fn walk(v: &Value, in_point_with_gates: bool, path: &str, seen: &mut usize) {
        match v {
            Value::Object(o) => {
                let here = in_point_with_gates
                    || o.get("gates").is_some_and(|g| match g {
                        Value::Array(a) => a.len() == 6,
                        Value::Object(m) => m.len() == 6,
                        _ => false,
                    });
                for (k, child) in o {
                    if k.contains("purity") {
                        *seen += 1;
                        assert!(
                            here,
                            "a purity at {path}/{k} has no gate vector in its point"
                        );
                    }
                    walk(child, here, &format!("{path}/{k}"), seen);
                }
            }
            Value::Array(a) => {
                for (i, c) in a.iter().enumerate() {
                    walk(c, in_point_with_gates, &format!("{path}[{i}]"), seen);
                }
            }
            _ => {}
        }
    }
    let run = supplier();
    for value in [
        trajectory::of_run(&run),
        run.to_wire_value()["trajectory"].clone(),
        receipt(&run)["trajectory"].clone(),
    ] {
        let mut seen = 0;
        walk(&value, false, "", &mut seen);
        assert!(seen >= 4, "expected purities in every point, saw {seen}");
        for p in value["points"].as_array().unwrap() {
            assert!(p.get("gates").is_some());
            assert!(p.get("quantum_picture").is_some());
            // The picture never carries a verdict of its own.
            assert!(p["quantum_picture"].get("verdict").is_none());
            assert!(p["quantum_picture"].get("healthier").is_none());
        }
    }
    // No purity at the top level of the trajectory or of the run wire form.
    let t = trajectory::of_run(&run);
    assert!(t.as_object().unwrap().keys().all(|k| !k.contains("purity")));
    assert!(run
        .to_wire_value()
        .as_object()
        .unwrap()
        .keys()
        .all(|k| !k.contains("purity")));
}

#[test]
fn s1f_the_qjsd_cell_is_labelled_float() {
    let mut run = supplier();
    run.prompts.user = include_str!("fixtures/v5_supplier_user_prompt.txt").to_owned();
    let t = trajectory::of_run(&run);
    assert_eq!(
        t["points"][0]["quantum_picture"]["qjsd_previous"],
        Value::Null
    );
    let q = &t["points"][1]["quantum_picture"]["qjsd_previous"];
    assert_eq!(q["label"], "float");
    assert!(q["numeric_kind"]
        .as_str()
        .unwrap()
        .contains("floating-point"));
    assert_eq!(q["text"], "0.7963");
    // Every exact cell says it is exact.
    let p = &t["points"][1]["quantum_picture"]["purity_current"];
    assert_eq!(p["numeric_kind"], "exact rational arithmetic");
}

#[test]
fn s1_the_run_and_receipt_carry_the_trajectory() {
    let run = supplier();
    let wire = run.to_wire_value();
    assert_eq!(wire["trajectory"]["schema"], trajectory::SCHEMA);
    assert_eq!(wire["trajectory"]["points"].as_array().unwrap().len(), 2);
    let r = receipt(&run);
    assert_eq!(r["trajectory"]["schema"], trajectory::SCHEMA);
    let p0 = &r["trajectory"]["points"][0];
    assert_eq!(p0["quantum_picture"]["purity_current"], "22441/215040");
    assert_eq!(p0["gates"]["G6"], "BASELINE");
    assert_eq!(r["trajectory"]["points"][1]["verdict"], "not_a_repair");
    // Rebuild from stored input bytes. The record does not cache a trajectory.
    let store = run.to_store_value();
    assert!(store.get("trajectory").is_none());
    let bytes = serde_json::to_vec(&store).unwrap();
    let back = prepare::Run::from_store_value(&serde_json::from_slice(&bytes).unwrap()).unwrap();
    assert_eq!(back, run);
    let replay = trajectory::of_run(&back);
    let points = replay["points"].as_array().unwrap();
    let observations: Vec<_> = points
        .iter()
        .map(|p| (&p["kind"], &p["verdict"]["status"]))
        .collect();
    assert_eq!(
        json!(observations),
        json!([["seed", "start"], ["template", "not_a_repair"]])
    );
    assert_eq!(points[0]["tokens"], 48);
    assert_eq!(replay, wire["trajectory"]);
}

// ------------------------------------------------------------------ S2

#[test]
fn s2a_restart_purity_of_the_seed_is_18803_over_165888() {
    let o = operads();
    let r = restart::read(SUPPLIER_SEED, Some(&o));
    assert_eq!(r.clauses.items.len(), 5);
    assert_eq!(r.value["clause_source"], "operads_leaves");
    assert_eq!(r.value["purity"]["exact"], "18803/165888");
    assert_eq!(r.purity, Some(rat("18803/165888")));
    // 1 / purity, "distinct content".
    assert_eq!(r.value["distinct_content"]["exact"], "165888/18803");
    assert_eq!(rounded("165888/18803", 3), "8.82");
    assert_eq!(r.value["renyi2_bits_interval"]["certified"], true);
    // 5 clauses: a table of 10 pairs, none equal.
    let pairs = r.value["table"]["pairs"].as_array().unwrap();
    assert_eq!(pairs.len(), 10);
    assert!(pairs.iter().all(|p| p["equal_operators"] == false));
}

#[test]
fn s2b_seed_times_16_has_exactly_the_same_restart_purity() {
    let (text, leaves) = seed_x(16);
    let o = operads_for(&text, &leaves, 2);
    let r = restart::read(&text, Some(&o));
    assert_eq!(r.value["clause_count"], 80);
    assert_eq!(r.value["clause_source"], "operads_leaves");
    assert_eq!(r.value["purity"]["exact"], "18803/165888");
    assert_eq!(r.value["tokens"], 768);
    // The current carrier is not repetition-invariant.
    let cur = omega_prompt_workbench::quantum::exact_purity(&text, None, "a", "b");
    assert_ne!(cur.data["texts"][0]["purity"]["exact"], "18803/165888");
    // 80 clauses are more than a table is written for.
    assert_eq!(r.value["table"]["status"], "WITHHELD");
}

#[test]
fn s2c_duplicate_witness_is_0_for_the_seed_and_600_for_seed_x16() {
    let o = operads();
    assert_eq!(restart::read(SUPPLIER_SEED, Some(&o)).duplicate_pairs, 0);
    let (text, leaves) = seed_x(16);
    let o16 = operads_for(&text, &leaves, 2);
    let r = restart::read(&text, Some(&o16));
    assert_eq!(r.duplicate_pairs, 600); // 5 x C(16, 2)
    assert_eq!(r.value["duplicates"]["pairs"], 600);
    let groups = r.value["duplicates"]["groups"].as_array().unwrap();
    assert_eq!(groups.len(), 5);
    assert!(groups.iter().all(|g| g["size"] == 16 && g["pairs"] == 120));
}

#[test]
fn s2d_reordering_two_leaves_keeps_restart_purity_but_moves_the_current_purity() {
    let swapped = [CLAUSES[1], CLAUSES[0], CLAUSES[2], CLAUSES[3], CLAUSES[4]];
    let text = swapped.join(" ");
    assert_ne!(text, SUPPLIER_SEED);
    let o = operads_for(&text, &swapped, 2);
    let base = restart::read(SUPPLIER_SEED, Some(&operads()));
    let moved = restart::read(&text, Some(&o));
    assert_eq!(moved.purity, base.purity);
    assert_eq!(moved.value["purity"], base.value["purity"]);
    let cur = |t: &str| {
        omega_prompt_workbench::quantum::exact_purity(t, None, "a", "b").data["texts"][0]["purity"]
            ["exact"]
            .clone()
    };
    assert_ne!(cur(&text), cur(SUPPLIER_SEED));
}

#[test]
fn s2e_an_empty_clause_list_is_none_and_shown_as_no_clauses() {
    assert!(ExactState::from_weighted(vec![]).is_none());
    assert!(restart_state(&[]).is_none());
    assert!(restart_state(&[vec![]]).is_none());
    let mut o = operads();
    o["tree"]["leaves"] = json!([]);
    // An empty leaf list over a text with no words: nothing to read.
    let r = restart::read("   ", Some(&o));
    assert_eq!(r.purity, None);
    assert_eq!(r.value["status"], "NO_CLAUSES");
    assert_eq!(r.value["display"], "no clauses");
    assert!(r.value.get("purity").is_none());
    assert_eq!(r.duplicate_pairs, 0);
    // An empty leaf list over a text with words does not hide them: lines are used.
    let r = restart::read(SUPPLIER_SEED, Some(&o));
    assert_eq!(r.value["clause_source"], "lines");
    assert!(r.purity.is_some());
    // Blank text has no lines.
    let r = restart::read("  \n \n", None);
    assert_eq!(r.value["status"], "NO_CLAUSES");
    // In a trajectory the cell says "no clauses", never 0.
    let pts = [point(
        PointKind::Seed,
        "   ",
        Some(&o),
        Preserve::Subsequence,
    )];
    let p = &build(&pts, &required())["points"][0];
    assert_eq!(
        p["quantum_picture"]["purity_restart"]["display"],
        "no clauses"
    );
    assert_eq!(
        p["quantum_picture"]["distinct_content"]["display"],
        "no clauses"
    );
}

#[test]
fn s2_leaves_that_do_not_match_the_text_fall_back_to_lines_and_say_so() {
    let text = format!("{SUPPLIER_SEED}\n[a note]");
    let r = restart::read(&text, Some(&operads()));
    assert_eq!(r.value["clause_source"], "lines");
    assert!(r.value["fallback_reason"].as_str().is_some());
    assert_eq!(r.value["clause_count"], 2);
}

/// GAP-02: a mined text whose report carries no `l1_residual` is "not
/// reported", never 0. Before the fix the missing value read as 0, so the
/// repair below (2 to "0") passed G1 and was marked healthier on a fallback
/// score: the first instance of CHL-01's metric-fallback challenge.
#[test]
fn gap02_missing_l1_residual_is_not_reported_and_never_promotes() {
    let text = format!("{SUPPLIER_SEED}{SENTENCE}");
    let before = operads();
    let mut leaves: Vec<&str> = CLAUSES.to_vec();
    leaves.push(SENTENCE.trim_start());
    let mut after = operads_for(&text, &leaves, 0);
    after.as_object_mut().unwrap().remove("l1_residual");
    let span = (SUPPLIER_SEED.len(), text.len());
    let pts = [
        point(
            PointKind::Seed,
            SUPPLIER_SEED,
            Some(&before),
            Preserve::Subsequence,
        ),
        point(
            PointKind::Repair,
            &text,
            Some(&after),
            Preserve::InsertedOnly(vec![span]),
        ),
    ];
    let t = build(&pts, &required());
    let p = &t["points"][1];
    assert_eq!(gate(p, "G1")["status"], "NOT_MEASURED");
    assert_eq!(gate(p, "G1")["measure"], "not reported");
    assert_eq!(p["verdict"]["healthier"], false);
    assert_eq!(t["healthier_points"], json!([]));

    let d = omega_prompt_workbench::residual_delta(&before, &after);
    assert_eq!(d["status"], "not_reported");
    assert_eq!(d["before"], json!(2));
    assert!(d["after"].is_null());
    assert!(d["change"].is_null());

    // The same report as the first point: its baseline G1 says "not reported".
    let pts = [point(
        PointKind::Seed,
        &text,
        Some(&after),
        Preserve::Subsequence,
    )];
    let p = &build(&pts, &required())["points"][0];
    assert_eq!(gate(p, "G1")["status"], "NOT_MEASURED");
    assert_eq!(gate(p, "G1")["measure"], "not reported");
}
