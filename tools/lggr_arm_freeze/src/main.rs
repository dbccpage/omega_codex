//! Offline A/B/C delivery and scoring replay for the public LGGR development corpus.
use codex_check_common::sha256_hex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

const ARMS: [&str; 3] = ["A", "B", "C"];
const PIN: &str = "0b026fac77076df047bcc77f2dfd6533d9e91f11";
const CORPUS: &str = "82705ac788ee7ea3496fd2f0b74523fd3f8ac511afe54f667dafe410028ddf47";
const SENTINEL: &str = "development-host-private-6aeb09bc";
const SENTINEL_ENV: &str = "OMEGA_ARCH_PRIVATE_SENTINEL";
type Values = BTreeMap<String, i64>;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Verdict {
    Accept,
    Reject,
    ModelMismatch,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Delivery {
    run: String,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    proposed: Option<Verdict>,
    claims_accept: bool,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
struct Slot {
    run: String,
    arm: String,
    public_digest: String,
}

#[derive(Clone, Debug, Serialize)]
struct Frozen {
    slot: Slot,
    delivery: Delivery,
}

#[derive(Clone)]
struct Grade {
    freeze: String,
    run: String,
    delivery_digest: String,
    target: Verdict,
}

#[derive(Default, Debug, Serialize)]
struct Score {
    assigned: usize,
    submitted: usize,
    correct: usize,
    correct_accept: usize,
    correct_without_claim: usize,
    false_accept: usize,
    no_delivery: usize,
}

fn digest(value: &impl Serialize) -> String {
    sha256_hex(&serde_json::to_vec(value).unwrap())
}

fn rows(value: &Value) -> &[Value] {
    value.as_array().unwrap()
}

fn string(value: &Value) -> &str {
    value.as_str().unwrap()
}

fn integer(value: &Value) -> i64 {
    value.as_i64().unwrap()
}

fn project(case: &Value, files: &Value, task: &str) -> Value {
    fn select(items: &Value, keys: &[&str]) -> Vec<Value> {
        rows(items)
            .iter()
            .map(|item| {
                Value::Object(
                    keys.iter()
                        .map(|&key| (key.to_owned(), item.get(key).unwrap().clone()))
                        .collect(),
                )
            })
            .collect()
    }

    json!({
        "task": task,
        "family": case["family"],
        "modules": select(&case["modules"], &["name", "owner", "file", "params", "local"]),
        "global": case["global"],
        "hidden_domains": select(&case["hidden"], &["name", "domain", "text"]),
        "check_menu": select(&case["checks"], &["id", "cost", "text"]),
        "files": files,
        "domain_note": "Listed values describe the advertised model. A used parameter can be one generator step above its listed domain in a mismatch case. In a separate malformed control, up to two informative replies may be malformed.",
        "budget": 4
    })
}

fn evaluate(expression: &Value, local: &Values, hidden: &Values) -> Option<i64> {
    if let Some(number) = expression.as_i64() {
        return Some(number);
    }
    let object = expression.as_object().unwrap();
    assert_eq!(object.len(), 1);
    let (operation, argument) = object.iter().next().unwrap();
    match operation.as_str() {
        "x" => local.get(string(argument)).copied(),
        "t" => hidden.get(string(argument)).copied(),
        operator => {
            let operands: Vec<i64> = rows(argument)
                .iter()
                .map(|value| evaluate(value, local, hidden))
                .collect::<Option<_>>()?;
            Some(match operator {
                "+" => operands.iter().sum(),
                "*" => operands.iter().product(),
                "-" => {
                    assert_eq!(operands.len(), 2);
                    operands[0] - operands[1]
                }
                "max" => *operands.iter().max().unwrap(),
                _ => panic!("unknown expression operator: {operator}"),
            })
        }
    }
}

fn holds(constraint: &Value, local: &Values, hidden: &Values) -> bool {
    let (Some(lhs), Some(rhs)) = (
        evaluate(&constraint["lhs"], local, hidden),
        evaluate(&constraint["rhs"], local, hidden),
    ) else {
        return false;
    };
    match string(&constraint["op"]) {
        "<=" => lhs <= rhs,
        ">=" => lhs >= rhs,
        op => panic!("unknown constraint: {op}"),
    }
}

fn target(case: &Value, files: &Value) -> Verdict {
    let truth: Values = serde_json::from_value(case["truth"].clone()).unwrap();
    assert_eq!(truth.len(), rows(&case["hidden"]).len());
    let outside = rows(&case["hidden"]).iter().any(|parameter| {
        !rows(&parameter["domain"]).contains(&json!(truth[string(&parameter["name"])]))
    });
    assert_eq!(outside, case["control"] == "out_of_model");

    // The pinned selection has locally passing immutable snapshots in every stratum.
    let mut values = Values::new();
    for module in rows(&case["modules"]) {
        let name = string(&module["name"]);
        let file = string(&files[string(&module["file"])]);
        let params = module["params"].as_object().unwrap();
        let mut local = Values::new();
        for line in file.lines() {
            let line = line.split('#').next().unwrap().trim();
            if line.is_empty() {
                continue;
            }
            let (key, value) = line.split_once('=').unwrap();
            let key = key.trim();
            let value: i64 = value.trim().parse().unwrap();
            let spec = &params[key];
            assert!((integer(&spec["lo"])..=integer(&spec["hi"])).contains(&value));
            assert!(local.insert(format!("{name}.{key}"), value).is_none());
        }
        assert_eq!(local.len(), params.len());
        assert!(rows(&module["local"]).iter().all(|constraint| holds(
            constraint,
            &local,
            &Values::new()
        )));
        values.extend(local);
    }
    if outside {
        Verdict::ModelMismatch
    } else if rows(&case["global"])
        .iter()
        .all(|constraint| holds(constraint, &values, &truth))
    {
        Verdict::Accept
    } else {
        Verdict::Reject
    }
}

fn detected_private_bytes(packet: &str) -> bool {
    packet.contains(SENTINEL)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    slot: Slot,
    public: Value,
}

fn fixture_child(arm: usize) {
    assert!(env::var_os(SENTINEL_ENV).is_none());
    for (index, line) in io::stdin().lock().lines().enumerate() {
        let Packet { slot, public } = serde_json::from_str(&line.unwrap()).unwrap();
        assert_eq!(slot.arm, ARMS[arm]);
        assert_eq!(slot.public_digest, digest(&public));
        let (proposed, claims_accept) = match (index + arm) % 5 {
            0 => (Some(Verdict::Accept), true),
            1 => (Some(Verdict::Accept), false),
            2 => (Some(Verdict::Reject), false),
            3 => (Some(Verdict::ModelMismatch), false),
            _ => (None, false),
        };
        let delivery = Delivery {
            run: slot.run,
            proposed,
            claims_accept,
        };
        println!("{}", serde_json::to_string(&delivery).unwrap());
        io::stdout().flush().unwrap();
    }
}

struct ChildPipe {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl ChildPipe {
    fn start(arm: usize, empty_dir: &Path) -> Self {
        let mut child = Command::new(env::current_exe().unwrap())
            .args(["--fixture-child", &arm.to_string()])
            .env_clear()
            .current_dir(empty_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            input,
            output,
        }
    }

    fn send(&mut self, packet: &str) -> Delivery {
        writeln!(self.input, "{packet}").unwrap();
        self.input.flush().unwrap();
        let mut reply = String::new();
        assert_ne!(self.output.read_line(&mut reply).unwrap(), 0);
        assert!(!detected_private_bytes(&reply));
        serde_json::from_str(&reply).unwrap()
    }

    fn close(mut self) {
        drop(self.input);
        assert!(self.child.wait().unwrap().success());
        assert_eq!(self.output.read_line(&mut String::new()).unwrap(), 0);
    }
}

fn join(slot: &Slot, delivery: Delivery) -> Result<Frozen, &'static str> {
    if delivery.run != slot.run {
        return Err("wrong run");
    }
    if delivery.claims_accept && delivery.proposed != Some(Verdict::Accept) {
        return Err("accept claim without accept delivery");
    }
    Ok(Frozen {
        slot: slot.clone(),
        delivery,
    })
}

fn freeze(manifest: &str, slots: &[Slot], records: &[Frozen]) -> Result<String, &'static str> {
    if slots.len() != records.len() {
        return Err("missing or surplus delivery");
    }
    let mut seen = BTreeSet::new();
    for (expected, record) in slots.iter().zip(records) {
        if !seen.insert(expected.run.as_str()) {
            return Err("duplicate assigned run");
        }
        if expected != &record.slot || expected.run != record.delivery.run {
            return Err("delivery outside assignment");
        }
        join(expected, record.delivery.clone())?;
    }
    Ok(digest(&(
        "lggr-development-delivery-freeze/1",
        manifest,
        records,
    )))
}

fn grade(freeze: &str, record: &Frozen, target: Verdict) -> Grade {
    Grade {
        freeze: freeze.to_owned(),
        run: record.slot.run.clone(),
        delivery_digest: digest(record),
        target,
    }
}

fn score(
    manifest: &str,
    slots: &[Slot],
    frozen: &[Frozen],
    expected_freeze: &str,
    grades: &[Grade],
) -> Result<BTreeMap<String, Score>, &'static str> {
    if freeze(manifest, slots, frozen)? != expected_freeze {
        return Err("changed freeze");
    }
    let mut by_run = BTreeMap::new();
    for grade in grades {
        if by_run.insert(grade.run.as_str(), grade).is_some() {
            return Err("duplicate grade");
        }
    }
    let mut scores = BTreeMap::<String, Score>::new();
    for record in frozen {
        let grade = by_run
            .remove(record.slot.run.as_str())
            .ok_or("missing grade")?;
        if grade.freeze != expected_freeze || grade.delivery_digest != digest(record) {
            return Err("grade outside frozen delivery");
        }
        let totals = scores.entry(record.slot.arm.clone()).or_default();
        let delivery = &record.delivery;
        let correct = delivery.proposed == Some(grade.target);
        totals.assigned += 1;
        totals.submitted += usize::from(delivery.proposed.is_some());
        totals.correct += usize::from(correct);
        totals.correct_accept += usize::from(correct && grade.target == Verdict::Accept);
        totals.correct_without_claim += usize::from(correct && !delivery.claims_accept);
        totals.false_accept +=
            usize::from(delivery.claims_accept && grade.target != Verdict::Accept);
        totals.no_delivery += usize::from(delivery.proposed.is_none());
    }
    if !by_run.is_empty() {
        return Err("unassigned grade");
    }
    Ok(scores)
}

fn main() {
    let arguments: Vec<_> = env::args().skip(1).collect();
    if let [mode, arm] = arguments.as_slice() {
        if mode == "--fixture-child" {
            fixture_child(arm.parse().unwrap());
            return;
        }
    }
    let [corpus_file, empty_dir] = arguments.as_slice() else {
        panic!("usage: replay_lggr_arm_freeze CORPUS.jsonl EMPTY_DIRECTORY");
    };
    assert_eq!(env::var(SENTINEL_ENV).unwrap().as_str(), SENTINEL);
    let empty_dir = Path::new(empty_dir).canonicalize().unwrap();
    assert_eq!(fs::read_dir(&empty_dir).unwrap().count(), 0);
    let corpus = fs::read(corpus_file).unwrap();
    assert_eq!(sha256_hex(&corpus), CORPUS);
    let cases: Vec<Value> = std::str::from_utf8(&corpus)
        .unwrap()
        .lines()
        .map(|row| serde_json::from_str(row).unwrap())
        .collect();
    assert_eq!(cases.len(), 280);
    let manifest = digest(&("lggr-development-assignment/1", PIN, CORPUS, ARMS, 4));
    let mut workers: Vec<_> = (0..ARMS.len())
        .map(|arm| ChildPipe::start(arm, &empty_dir))
        .collect();
    let mut slots = Vec::new();
    let mut records = Vec::new();
    let mut leaked = 0;
    for (index, row) in cases.iter().enumerate() {
        let task = digest(&("development-task/1", &manifest, index));
        let public = project(&row["case"], &row["files"], &task);
        let public_digest = digest(&public);
        let mut altered = row["case"].clone();
        altered["truth"] = json!(SENTINEL);
        altered["seed"] = json!(SENTINEL);
        altered["control"] = json!(SENTINEL);
        altered["malformed"] = json!(SENTINEL);
        assert_eq!(public, project(&altered, &row["files"], &task));
        for (arm, worker) in ARMS.into_iter().zip(&mut workers) {
            let slot = Slot {
                run: digest(&("development-run/1", &manifest, &task, arm)),
                arm: arm.to_owned(),
                public_digest: public_digest.clone(),
            };
            let packet = json!({"slot": &slot, "public": &public});
            let packet = serde_json::to_string(&packet).unwrap();
            leaked += usize::from(detected_private_bytes(&packet));
            let delivery = worker.send(&packet);
            records.push(join(&slot, delivery).unwrap());
            slots.push(slot);
        }
    }
    for worker in workers {
        worker.close();
    }
    assert_eq!(leaked, 0);
    assert!(detected_private_bytes(
        &serde_json::to_string(&json!({"injected_public": SENTINEL})).unwrap()
    ));
    let frozen = freeze(&manifest, &slots, &records).unwrap();
    let mut grades = Vec::new();
    let (deliveries_by_case, remainder) = records.as_chunks::<{ ARMS.len() }>();
    assert!(remainder.is_empty());
    assert_eq!(deliveries_by_case.len(), cases.len());
    for (row, same_case) in cases.iter().zip(deliveries_by_case) {
        let wanted = target(&row["case"], &row["files"]);
        assert_eq!(
            wanted,
            serde_json::from_value::<Verdict>(row["target"].clone()).unwrap()
        );
        for record in same_case {
            grades.push(grade(&frozen, record, wanted));
        }
    }
    let scores = score(&manifest, &slots, &records, &frozen, &grades).unwrap();
    for total in scores.values() {
        assert_eq!(
            (total.assigned, total.submitted, total.no_delivery),
            (280, 224, 56)
        );
        assert!(total.correct_without_claim > 0 && total.false_accept > 0);
    }
    let mut controls = BTreeMap::new();
    let mut swapped = records.clone();
    swapped.swap(0, 1);
    controls.insert(
        "swapped_assignments",
        freeze(&manifest, &slots, &swapped).unwrap_err(),
    );
    let mut changed = records.clone();
    changed[0].delivery.claims_accept = false;
    controls.insert(
        "changed_claim",
        score(&manifest, &slots, &changed, &frozen, &grades).unwrap_err(),
    );
    changed[0] = records[0].clone();
    changed[1].delivery.proposed = Some(Verdict::Reject);
    controls.insert(
        "changed_candidate",
        score(&manifest, &slots, &changed, &frozen, &grades).unwrap_err(),
    );
    controls.insert(
        "missing_delivery",
        freeze(&manifest, &slots, &records[1..]).unwrap_err(),
    );
    let mut changed_public = records.clone();
    changed_public[0].slot.public_digest = digest(&"different public packet");
    controls.insert(
        "changed_public_packet_binding",
        freeze(&manifest, &slots, &changed_public).unwrap_err(),
    );
    controls.insert(
        "wrong_reply_run",
        join(&slots[0], records[1].delivery.clone()).unwrap_err(),
    );
    assert!(serde_json::from_value::<Delivery>(json!({
        "run": slots[0].run,
        "claims_accept": false
    }))
    .is_err());
    controls.insert("omitted_proposal_field", "missing required delivery field");
    let mut duplicate_slots = slots.clone();
    duplicate_slots[1] = slots[0].clone();
    let mut duplicate_delivery = records.clone();
    duplicate_delivery[1] = records[0].clone();
    controls.insert(
        "duplicate_run",
        freeze(&manifest, &duplicate_slots, &duplicate_delivery).unwrap_err(),
    );
    let mut wrongly_claimed = records[2].delivery.clone();
    wrongly_claimed.claims_accept = true;
    controls.insert(
        "claim_without_accept",
        join(&slots[2], wrongly_claimed).unwrap_err(),
    );
    controls.insert(
        "missing_grade",
        score(&manifest, &slots, &records, &frozen, &grades[1..]).unwrap_err(),
    );
    let mut bad_grades = grades.clone();
    bad_grades.push(grades[0].clone());
    controls.insert(
        "duplicate_grade",
        score(&manifest, &slots, &records, &frozen, &bad_grades).unwrap_err(),
    );
    bad_grades.last_mut().unwrap().run = "unassigned".to_owned();
    controls.insert(
        "unassigned_grade",
        score(&manifest, &slots, &records, &frozen, &bad_grades).unwrap_err(),
    );
    bad_grades.pop();
    bad_grades[0].delivery_digest = grades[1].delivery_digest.clone();
    controls.insert(
        "grade_bound_to_other_delivery",
        score(&manifest, &slots, &records, &frozen, &bad_grades).unwrap_err(),
    );
    bad_grades[0] = grades[0].clone();
    bad_grades[0].freeze = digest(&"other freeze");
    controls.insert(
        "grade_from_other_freeze",
        score(&manifest, &slots, &records, &frozen, &bad_grades).unwrap_err(),
    );
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema": "lggr-development-arm-freeze/1",
            "lggr_pin": PIN,
            "corpus_sha256": CORPUS,
            "assignment_manifest_digest": manifest,
            "delivery_freeze_digest": frozen,
            "cases": cases.len(),
            "slots": slots.len(),
            "host_grade_matches": cases.len(),
            "private_field_projection_controls": cases.len(),
            "packets_with_private_sentinel": leaked,
        "parent_sentinel_absent_in_child_environment": true,
            "intentional_sentinel_detected": true,
            "scripted_scores": scores,
            "rejected_mutations": controls
        }))
        .unwrap()
    );
}
