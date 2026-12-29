//! Exact finite check: the two record_reading lifts. No program of the source rung writes
//! the demand tape, and the minimal programs of the next rung, counted by enablements, are
//! 2 at cost 3 (step0) and 16 at cost 5 (step1).
//!
//! Setting (transcribed from the lift proposal of the source): three points 0, 1, 2 and
//! three operations in index order, op0 = (1, 2, 0) (cycle), op1 = (0, 0, 0) (constant),
//! op2 = (1, 2, 2) (climb), each read as a map point -> point. A program of rung w
//! (w = 0, 1, 2) is a table from keys to at most one operation, a key being the last w + 1
//! tape entries with the active datum last; a key that reaches before the first entry
//! repeats the earliest entry. A run starts at the demand's first entry and makes at most
//! len(demand) - 1 steps; it stops at a key with no operation. A program WRITES the demand
//! when its run tape equals it. Move universe of rung w: every table, 4^(3^(w+1)) programs.
//!
//! Binding of the transcription. N, OPS, the two demands and the two answers are bound by a
//! SHA-256 digest of their canonical JSON (keys sorted, answers as sorted [key, op] pairs,
//! no spaces), the digest that the same fields of proposals.json at the pin give. The
//! digest is the only check that pins each operation entry (op2 at point 2 is used by
//! neither demand). A changed transcription is refused (R_DATA_DIGEST) before anything runs.
//!
//! TASK: write the demand tape. COMPARISON CLASS: the pre-registered extension class
//! {rung0, rung1, rung2}, ordered by key width; the lift goes to the lowest rung with a
//! writer. COST MEASURE: the number of enabled keys of the program. All three are the
//! source's choices, recorded as admissions.
//!
//! What is recomputed:
//!  1. step0, demand (0, 1, 0, 0): all 64 rung0 programs are run; 0 write it. The dual
//!     witness positions (0, 2) have equal rung0 keys and different successors. All 262144
//!     rung1 programs are run: the writers, the minimum enablement count 3, 2 attaining it.
//!  2. step1, demand (0, 1, 2, 0, 1, 0): all 262144 rung1 and all 64 rung0 programs are
//!     run; 0 write it. Dual witness positions (1, 4). Rung2 minima: every rung2 writer
//!     reads the keys of the demand's own run (5 distinct keys), so it enables at least 5;
//!     the 3^5 = 243 programs enabling exactly those keys are run, and 16 write the demand.
//!     (The full rung2 universe, 4^27 programs, is not enumerated.)
//!  3. The source's answers are replayed: each writes its demand at cost 3 and 5, and the
//!     new entry separates the dual-witness pair.
//!  4. Preservation: every rung0 program from every start (192) writes the same tape as its
//!     lift to rung1, and every rung1 program from every start (786432) the same tape as
//!     its lift to rung2. These counts are structural (a lift that ignores the older entry
//!     reads the same operation at every step); they test the lift and key machinery, not
//!     the transcribed setting.
//!  5. Restriction to the diagonal keys (a, a) recovers each of the 64 rung0 programs from
//!     its lift. This down map is chosen here; no licensing or non-descent verdict of the
//!     source is reproduced.
//!
//! Refusal controls (each must be refused with its code): op2 transcribed as (1, 2, 1)
//! (R_DATA_DIGEST); an operation value outside the points (R_SETTING); key width 0
//! (R_KEY_WIDTH); a demand entry outside the points (R_DEMAND); the step0 answer with key
//! (0, 1) changed to op0 (R_ANSWER_MISMATCH); the step0 answer with one extra unused key,
//! claimed minimal (R_NOT_MINIMAL); a dual witness pair (0, 1) that does not collide
//! (R_DUAL_WITNESS).
//!
//! Sources: PFP@8050c66900899771766f33e8f5fdd200b7dd9120, under
//! pfp/infrastructure/tower_evidence/level_engine/v1/: bindings/generated/lifts/
//! record_reading.json, lifts/record_reading/proposals.json, lifts/record_reading/
//! CLASS.json, tests/test_ladder.py. The engine modules are not in the pin, so the program
//! model is reconstructed from these files. Ported from scripts/check_record_reading_lift.py.
//!
//! A pass shows: the counts 0/64, 0/262144, 2 at cost 3, 16 at cost 5, 192 and 786432 for
//! this setting, demand, class and cost measure, and every refusal. A pass does not show:
//! anything about other settings or demands, any depth beyond rung2, or the licensing
//! audit of the source.
//!
//! AuthorityEffect: None; finite integer check.

use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const N: usize = 3;
pub const OPS: [[usize; 3]; 3] = [[1, 2, 0], [0, 0, 0], [1, 2, 2]];
pub const DEMAND0: [usize; 4] = [0, 1, 0, 0];
pub const DEMAND1: [usize; 6] = [0, 1, 2, 0, 1, 0];
pub const DUAL0: (usize, usize) = (0, 2);
pub const DUAL1: (usize, usize) = (1, 4);
/// SHA-256 of the canonical JSON of setting.n, setting.ops and steps[].{id, demand, answer}
/// of lifts/record_reading/proposals.json at the PFP pin (see `transcription`).
pub const DATA_SHA256: &str = "48181ec0a2e8f463ff9c14745c53c91258a9e32bcea681056cf96e18d95f7138";

/// A program as a table: key (oldest first, active last) -> operation index.
pub type Table = BTreeMap<Vec<usize>, usize>;

/// Source answer of step0 (rung1).
pub fn answer0() -> Table {
    [(vec![0, 0], 0), (vec![0, 1], 1), (vec![1, 0], 1)].into_iter().collect()
}

/// Source answer of step1 (rung2).
pub fn answer1() -> Table {
    [(vec![0, 0, 0], 0), (vec![0, 0, 1], 0), (vec![0, 1, 2], 0), (vec![1, 2, 0], 0), (vec![2, 0, 1], 1)].into_iter().collect()
}

#[derive(Clone, Debug, PartialEq)]
pub struct Refusal {
    pub code: &'static str,
    pub detail: String,
}

fn require(cond: bool, code: &'static str, detail: &str) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code, detail: detail.to_string() })
    }
}

pub fn transcription(n: usize, ops: &[[usize; 3]], demands: &[&[usize]], answers: &[&Table]) -> J {
    let steps: Vec<J> = demands
        .iter()
        .zip(answers)
        .enumerate()
        .map(|(i, (d, a))| {
            obj(vec![
                ("id", J::from(format!("step{i}"))),
                ("demand", J::from(d.to_vec())),
                // BTreeMap order is the lexicographic order of the keys, as sorted() gives.
                ("answer", J::Arr(a.iter().map(|(k, v)| J::Arr(vec![J::from(k.clone()), J::from(*v)])).collect())),
            ])
        })
        .collect();
    obj(vec![("n", J::from(n)), ("ops", J::Arr(ops.iter().map(|op| J::from(op.to_vec())).collect())), ("steps", J::Arr(steps))])
}

/// The transcription of the constants of this module.
pub fn own_transcription() -> J {
    transcription(N, &OPS, &[&DEMAND0, &DEMAND1], &[&answer0(), &answer1()])
}

/// JSON with sorted keys and no spaces (`separators=(",", ":")`), for values without
/// strings that need escaping beyond what `pyjson` does.
fn canonical(v: &J) -> String {
    match v {
        J::Arr(a) => format!("[{}]", a.iter().map(canonical).collect::<Vec<_>>().join(",")),
        J::Obj(o) => {
            let mut items: Vec<&(String, J)> = o.iter().collect();
            items.sort_by(|a, b| a.0.cmp(&b.0));
            format!("{{{}}}", items.iter().map(|(k, v)| format!("{}:{}", J::from(k).dumps(Style::PLAIN), canonical(v))).collect::<Vec<_>>().join(","))
        }
        other => other.dumps(Style::PLAIN),
    }
}

pub fn data_digest(data: &J) -> String {
    codex_check_common::sha256_hex(canonical(data).as_bytes())
}

pub fn admit_transcription(data: &J) -> Result<bool, Refusal> {
    require(data_digest(data) == DATA_SHA256, "R_DATA_DIGEST", "")?;
    Ok(true)
}

pub fn admit_setting(n: i64, ops: &[Vec<i64>]) -> Result<(), Refusal> {
    require(n >= 1 && !ops.is_empty(), "R_SETTING", "")?;
    for op in ops {
        require(op.len() as i64 == n && op.iter().all(|&x| 0 <= x && x < n), "R_SETTING", "")?;
    }
    Ok(())
}

pub fn admit_demand(n: i64, demand: &[i64]) -> Result<Vec<usize>, Refusal> {
    require(!demand.is_empty() && demand.iter().all(|&x| 0 <= x && x < n), "R_DEMAND", "")?;
    Ok(demand.iter().map(|&x| x as usize).collect())
}

/// Key of rung width - 1: the last `width` entries up to i, padded with the earliest.
pub fn key_at(tape: &[usize], i: usize, width: usize) -> Result<Vec<usize>, Refusal> {
    require(width >= 1, "R_KEY_WIDTH", "")?;
    Ok((0..width).map(|t| tape[(i + 1 + t).saturating_sub(width)]).collect())
}

/// Run a table (missing key: no operation) from `start` for at most `fuel` steps.
pub fn run(table: &Table, width: usize, ops: &[[usize; 3]], start: usize, fuel: usize) -> Result<Vec<usize>, Refusal> {
    let mut tape = vec![start];
    for _ in 0..fuel {
        match table.get(&key_at(&tape, tape.len() - 1, width)?) {
            None => break,
            Some(&op) => tape.push(ops[op][tape[tape.len() - 1]]),
        }
    }
    Ok(tape)
}

// ------------------------------------------------------------------ fast enumeration
// A program of key width w is a tuple over the N^w keys in lexicographic order, entry 0 for
// "no operation" and k + 1 for operation k.

pub fn key_index(key: &[usize]) -> usize {
    key.iter().fold(0, |out, &x| N * out + x)
}

pub fn run_coded(code: &[u8], width: usize, ops: &[[usize; 3]], start: usize, fuel: usize) -> Vec<usize> {
    let mut tape = vec![start];
    for _ in 0..fuel {
        let i = tape.len() - 1;
        let mut idx = 0;
        for t in 0..width {
            idx = N * idx + tape[(i + 1 + t).saturating_sub(width)];
        }
        let c = code[idx];
        if c == 0 {
            break;
        }
        tape.push(ops[c as usize - 1][tape[tape.len() - 1]]);
    }
    tape
}

fn pow(base: usize, e: usize) -> usize {
    base.pow(e as u32)
}

/// Every program of key width `width`, as coded tuples.
fn universe(width: usize) -> impl Iterator<Item = Vec<u8>> {
    let len = pow(N, width);
    let base = OPS.len() + 1;
    (0..pow(base, len)).map(move |mut idx| {
        let mut code = vec![0u8; len];
        for slot in code.iter_mut().rev() {
            *slot = (idx % base) as u8;
            idx /= base;
        }
        code
    })
}

/// All keys of the given width in lexicographic order.
fn all_keys(width: usize) -> Vec<Vec<usize>> {
    (0..pow(N, width))
        .map(|mut idx| {
            let mut k = vec![0; width];
            for slot in k.iter_mut().rev() {
                *slot = idx % N;
                idx /= N;
            }
            k
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Writers {
    pub programs: u64,
    pub writers: u64,
    pub min_enabled: Option<usize>,
    pub at_min: u64,
}

/// Programs run, writer count, minimum enablements, programs at the minimum.
pub fn writers(width: usize, demand: &[usize]) -> Writers {
    let mut w = Writers { programs: 0, writers: 0, min_enabled: None, at_min: 0 };
    let fuel = demand.len() - 1;
    for code in universe(width) {
        w.programs += 1;
        if run_coded(&code, width, &OPS, demand[0], fuel) == demand {
            w.writers += 1;
            let e = code.iter().filter(|&&c| c != 0).count();
            match w.min_enabled {
                Some(b) if e > b => {}
                Some(b) if e == b => w.at_min += 1,
                _ => {
                    w.min_enabled = Some(e);
                    w.at_min = 1;
                }
            }
        }
    }
    w
}

pub fn run_keys(demand: &[usize], width: usize) -> Result<Vec<Vec<usize>>, Refusal> {
    (0..demand.len() - 1).map(|i| key_at(demand, i, width)).collect()
}

/// Number of distinct keys of the demand's run, and the programs that enable exactly those
/// keys and write the demand.
pub fn minima_on_run_keys(width: usize, demand: &[usize]) -> Result<(usize, Vec<Table>), Refusal> {
    let keys: Vec<Vec<usize>> = run_keys(demand, width)?.into_iter().collect::<BTreeSet<_>>().into_iter().collect();
    let mut found = Vec::new();
    for mut idx in 0..pow(OPS.len(), keys.len()) {
        let mut choice = vec![0; keys.len()];
        for slot in choice.iter_mut().rev() {
            *slot = idx % OPS.len();
            idx /= OPS.len();
        }
        let table: Table = keys.iter().cloned().zip(choice).collect();
        if run(&table, width, &OPS, demand[0], demand.len() - 1)? == demand {
            found.push(table);
        }
    }
    Ok((keys.len(), found))
}

pub fn dual_witness(demand: &[usize], width: usize, pair: (usize, usize)) -> Result<bool, Refusal> {
    let (i, j) = pair;
    require(i < j && j < demand.len() - 1, "R_DUAL_WITNESS", "positions")?;
    require(key_at(demand, i, width)? == key_at(demand, j, width)?, "R_DUAL_WITNESS", "keys differ")?;
    require(demand[i + 1] != demand[j + 1], "R_DUAL_WITNESS", "same successor")?;
    Ok(true)
}

pub fn check_answer(table: &Table, width: usize, demand: &[usize], claimed_cost: usize, minimum: Option<usize>) -> Result<bool, Refusal> {
    require(run(table, width, &OPS, demand[0], demand.len() - 1)? == demand, "R_ANSWER_MISMATCH", "")?;
    require(
        table.len() == claimed_cost && Some(claimed_cost) == minimum,
        "R_NOT_MINIMAL",
        &format!("cost {}, claimed {}, minimum {:?}", table.len(), claimed_cost, minimum),
    )?;
    Ok(true)
}

fn lift_index(width: usize) -> Vec<usize> {
    all_keys(width + 1).iter().map(|k| key_index(&k[1..])).collect()
}

/// Every program of key width `width` from every start against its lift to width + 1:
/// (programs by start, of which the two tapes agree).
pub fn preservation(width: usize) -> (u64, u64) {
    let fuel = if width == 1 { DEMAND0.len() - 1 } else { DEMAND1.len() - 1 };
    let lift_idx = lift_index(width);
    let (mut checked, mut agree) = (0, 0);
    for code in universe(width) {
        let lifted: Vec<u8> = lift_idx.iter().map(|&j| code[j]).collect();
        for s in 0..N {
            checked += 1;
            if run_coded(&code, width, &OPS, s, fuel) == run_coded(&lifted, width + 1, &OPS, s, fuel) {
                agree += 1;
            }
        }
    }
    (checked, agree)
}

/// Number of rung0 programs recovered from their lift by restriction to the keys (a, a).
pub fn rollback() -> u64 {
    let lift_idx = lift_index(1);
    let diag: Vec<usize> = (0..N).map(|a| key_index(&[a, a])).collect();
    let mut ok = 0;
    for code in universe(1) {
        let lifted: Vec<u8> = lift_idx.iter().map(|&j| code[j]).collect();
        ok += (diag.iter().map(|&d| lifted[d]).collect::<Vec<u8>>() == code) as u64;
    }
    ok
}

// ------------------------------------------------------------------ computation

fn to_i64(xs: &[usize]) -> Vec<i64> {
    xs.iter().map(|&x| x as i64).collect()
}

pub fn compute() -> Result<J, Refusal> {
    admit_transcription(&own_transcription())?;
    admit_setting(N as i64, &OPS.iter().map(|op| to_i64(op)).collect::<Vec<_>>())?;
    let d0 = admit_demand(N as i64, &to_i64(&DEMAND0))?;
    let d1 = admit_demand(N as i64, &to_i64(&DEMAND1))?;
    let s0_r0 = writers(1, &d0);
    let s0_r1 = writers(2, &d0);
    let s1_r0 = writers(1, &d1);
    let s1_r1 = writers(2, &d1);
    let (k1, found1) = minima_on_run_keys(3, &d1)?;
    let (k0, found0) = minima_on_run_keys(2, &d0)?;
    let pres0 = preservation(1);
    let pres1 = preservation(2);
    Ok(obj(vec![
        (
            "step0",
            obj(vec![
                ("rung0_programs", J::from(s0_r0.programs)),
                ("rung0_writers", J::from(s0_r0.writers)),
                ("dual_witness", J::from(dual_witness(&d0, 1, DUAL0)?)),
                ("new_entry_separates", J::from(key_at(&d0, DUAL0.0, 2)? != key_at(&d0, DUAL0.1, 2)?)),
                ("rung1_programs", J::from(s0_r1.programs)),
                ("rung1_writers", J::from(s0_r1.writers)),
                ("min_cost", J::from(s0_r1.min_enabled)),
                ("tied_minima", J::from(s0_r1.at_min)),
                ("run_key_minima", J::from(vec![k0, found0.len()])),
                ("answer_ok", J::from(check_answer(&answer0(), 2, &d0, 3, s0_r1.min_enabled)?)),
            ]),
        ),
        (
            "step1",
            obj(vec![
                ("rung0_writers", J::from(s1_r0.writers)),
                ("rung1_programs", J::from(s1_r1.programs)),
                ("rung1_writers", J::from(s1_r1.writers)),
                ("dual_witness", J::from(dual_witness(&d1, 2, DUAL1)?)),
                ("new_entry_separates", J::from(key_at(&d1, DUAL1.0, 3)? != key_at(&d1, DUAL1.1, 3)?)),
                ("run_keys", J::from(k1)),
                ("min_cost", J::from(k1)),
                ("tied_minima", J::from(found1.len())),
                ("answer_ok", J::from(check_answer(&answer1(), 3, &d1, 5, Some(k1))?)),
            ]),
        ),
        ("preserved", obj(vec![("rung0_by_start", J::from(vec![pres0.0, pres0.1])), ("rung1_by_start", J::from(vec![pres1.0, pres1.1]))])),
        ("rollback_identity", J::from(rollback())),
    ]))
}

/// One refusal control: name, the code it must be refused with (None: must be accepted),
/// the code it was refused with (None: accepted).
pub type ControlRow = (&'static str, Option<&'static str>, Option<&'static str>);

pub fn refusal_controls() -> Vec<ControlRow> {
    fn raised<T>(r: Result<T, Refusal>) -> Option<&'static str> {
        r.err().map(|e| e.code)
    }
    let mut rows: Vec<ControlRow> = Vec::new();
    let changed_ops = [OPS[0], OPS[1], [1, 2, 1]];
    rows.push((
        "op2_changed_transcription",
        Some("R_DATA_DIGEST"),
        raised(admit_transcription(&transcription(N, &changed_ops, &[&DEMAND0, &DEMAND1], &[&answer0(), &answer1()]))),
    ));
    rows.push(("op_out_of_range", Some("R_SETTING"), raised(admit_setting(3, &[vec![1, 2, 3]]))));
    rows.push(("key_width_zero", Some("R_KEY_WIDTH"), raised(key_at(&[0], 0, 0))));
    rows.push(("demand_out_of_range", Some("R_DEMAND"), raised(admit_demand(3, &[0, 3]))));
    let mut bad = answer0();
    bad.insert(vec![0, 1], 0);
    rows.push(("answer_changed_op", Some("R_ANSWER_MISMATCH"), raised(check_answer(&bad, 2, &DEMAND0, 3, Some(3)))));
    let mut extra = answer0();
    extra.insert(vec![2, 2], 1);
    rows.push(("answer_extra_key_claimed_minimal", Some("R_NOT_MINIMAL"), raised(check_answer(&extra, 2, &DEMAND0, 3, Some(3)))));
    rows.push(("dual_witness_no_collision", Some("R_DUAL_WITNESS"), raised(dual_witness(&DEMAND0, 1, (0, 1)))));
    rows.push(("source_answer_accepted", None, raised(check_answer(&answer0(), 2, &DEMAND0, 3, Some(3)))));
    rows
}

pub fn expected() -> J {
    obj(vec![
        (
            "step0",
            obj(vec![
                ("rung0_programs", J::from(64)),
                ("rung0_writers", J::from(0)),
                ("dual_witness", J::from(true)),
                ("new_entry_separates", J::from(true)),
                ("rung1_programs", J::from(262144)),
                ("rung1_writers", J::from(8192)),
                ("min_cost", J::from(3)),
                ("tied_minima", J::from(2)),
                ("run_key_minima", J::from(vec![3, 2])),
                ("answer_ok", J::from(true)),
            ]),
        ),
        (
            "step1",
            obj(vec![
                ("rung0_writers", J::from(0)),
                ("rung1_programs", J::from(262144)),
                ("rung1_writers", J::from(0)),
                ("dual_witness", J::from(true)),
                ("new_entry_separates", J::from(true)),
                ("run_keys", J::from(5)),
                ("min_cost", J::from(5)),
                ("tied_minima", J::from(16)),
                ("answer_ok", J::from(true)),
            ]),
        ),
        ("preserved", obj(vec![("rung0_by_start", J::from(vec![192, 192])), ("rung1_by_start", J::from(vec![786432, 786432]))])),
        ("rollback_identity", J::from(64)),
        ("refusals_refused", J::from(7)),
    ])
}

/// The value with every object's keys sorted, so that `==` compares objects as mappings.
pub fn sorted_keys(v: &J) -> J {
    match v {
        J::Arr(a) => J::Arr(a.iter().map(sorted_keys).collect()),
        J::Obj(o) => {
            let mut items: Vec<(String, J)> = o.iter().map(|(k, v)| (k.clone(), sorted_keys(v))).collect();
            items.sort_by(|a, b| a.0.cmp(&b.0));
            J::Obj(items)
        }
        other => other.clone(),
    }
}

fn code_json(c: Option<&str>) -> J {
    J::from(c)
}

/// Compare `computed` (default: `compute()`) with `expected` and run the refusal controls.
pub fn run_checks(expected: &J, computed: Option<&J>) -> J {
    let got = match computed {
        Some(c) => c.clone(),
        None => match compute() {
            Ok(c) => c,
            Err(r) => {
                return obj(vec![
                    ("ok", J::from(false)),
                    ("mismatches", J::Arr(vec![obj(vec![("count", J::from("compute")), ("got", J::from(r.code)), ("expected", J::Null)])])),
                    ("label", J::from(LABEL)),
                    ("source", J::from(SOURCE)),
                    ("results", obj::<&str>(vec![])),
                ]);
            }
        },
    };
    let mut mism = Vec::new();
    let J::Obj(exp_items) = expected else { panic!("expected must be an object") };
    for (k, e) in exp_items {
        if k == "refusals_refused" {
            continue;
        }
        let g = got.get(k).cloned().unwrap_or(J::Null);
        if sorted_keys(&g) != sorted_keys(e) {
            mism.push(obj(vec![("count", J::from(k)), ("got", g), ("expected", e.clone())]));
        }
    }
    let rows = refusal_controls();
    let mut refused = 0;
    for (name, code, raised) in &rows {
        if raised != code {
            mism.push(obj(vec![("count", J::from(format!("refusal:{name}"))), ("got", code_json(*raised)), ("expected", code_json(*code))]));
        } else if code.is_some() {
            refused += 1;
        }
    }
    let exp_refused = expected.get("refusals_refused").cloned().unwrap_or(J::Null);
    if J::from(refused) != exp_refused {
        mism.push(obj(vec![("count", J::from("refusals_refused")), ("got", J::from(refused)), ("expected", exp_refused)]));
    }
    let J::Obj(mut results) = got else { panic!("computed must be an object") };
    results.push((
        "refusals".to_string(),
        J::Arr(rows.iter().map(|(n, c, r)| obj(vec![("name", J::from(*n)), ("expected", code_json(*c)), ("raised", code_json(*r))])).collect()),
    ));
    obj(vec![("ok", J::from(mism.is_empty())), ("mismatches", J::Arr(mism)), ("label", J::from(LABEL)), ("source", J::from(SOURCE)), ("results", J::Obj(results))])
}

/// Prints the sorted JSON result and PASS (exit code 0) or FAIL (exit code 1).
pub fn main() -> i32 {
    let r = run_checks(&expected(), None);
    println!("{}", r.dumps(Style::SORTED));
    let ok = r.get("ok") == Some(&J::Bool(true));
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
