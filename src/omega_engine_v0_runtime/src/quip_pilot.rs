//! `omega-v0 quip-pilot`: does the spread of sampled readings spot ambiguous
//! questions, and do a model's samples vary enough to measure at all?
//!
//! For each question: `k` readings at temperature 1, one pairwise judgement at
//! temperature 0, and one direct "is this ambiguous?" rating as the baseline.
//! Every failed call is written to the output. AuthorityEffect: None.

use std::io::Write;
use std::path::Path;

use _v0::app::ports::{ModelPort, Seat};
use _v0::domain::quip::{group_claims, PairVerdict, QuipState, Reading, Terms};
use _v0::domain::trace::json_escape;
use _v0::sha256_hex;

pub const SAMPLER: &str = "quip-reading-v1;temperature=1";
pub const PAIR_CHECKER: &str = "quip-pairs-v1;temperature=0";
pub const FEATURE_MAP: &str = "mean-similarity-to-group-v1";

/// Calls made with the model's hidden reasoning switched off. A reasoning model
/// can spend its whole reply limit comparing readings that differ, which loses
/// the ambiguous items first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReasoningOff {
    None,
    Judge,
    All,
}

impl ReasoningOff {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "none" => Ok(Self::None),
            "judge" => Ok(Self::Judge),
            "all" => Ok(Self::All),
            _ => Err(format!("--reasoning-off must be none, judge or all, not {s:?}")),
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Judge => "judge",
            Self::All => "all",
        }
    }
}

/// A model port whose temperature and reasoning can be set between calls.
pub trait Tempered: ModelPort {
    fn set_temperature_milli(&mut self, t: u64);
    fn set_reasoning_off(&mut self, off: bool);
    fn spent_microusd(&self) -> u64;
}

pub struct Item {
    pub index: usize,
    pub label: u8,
    pub subclass: String,
    pub question: String,
    pub context: String,
}

/// Tab-separated `index, label, subclass, question, context`, one per line,
/// with newlines and tabs already replaced by spaces.
pub fn parse_items(text: &str) -> Result<Vec<Item>, String> {
    let mut seen = std::collections::BTreeSet::new();
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .enumerate()
        .map(|(n, line)| {
            let f: Vec<&str> = line.split('\t').collect();
            let bad = || format!("line {}: expected 5 tab-separated fields", n + 1);
            if f.len() != 5 || f[3].trim().is_empty() {
                return Err(bad());
            }
            let index = f[0].parse().map_err(|_| bad())?;
            if !seen.insert(index) {
                return Err(format!("line {}: item {index} appears twice", n + 1));
            }
            Ok(Item {
                index,
                label: match f[1] {
                    "0" => 0,
                    "1" => 1,
                    _ => return Err(bad()),
                },
                subclass: f[2].into(),
                question: f[3].into(),
                context: f[4].into(),
            })
        })
        .collect()
}

fn block(item: &Item) -> String {
    if item.context.trim().is_empty() {
        format!("Question: {}", item.question)
    } else {
        format!("Context: {}\nQuestion: {}", item.context, item.question)
    }
}

fn reading_prompt(item: &Item) -> String {
    format!(
        "A person sent the message below. Do not answer it. In one sentence, state exactly what this person wants to know, \
naming the specific people, places, times and things you take them to mean. If more than one reading is possible, \
pick one at random in proportion to how likely it is, and state only that one.\n\n{}",
        block(item)
    )
}

fn pairs_prompt(readings: &[String]) -> String {
    let list: Vec<String> = readings.iter().enumerate().map(|(i, r)| format!("{}. {r}", i + 1)).collect();
    format!(
        "Below are numbered interpretations of one message. For every pair, write one line `i j WORD` with i < j, where WORD is \
SAME if they ask for the same thing, DIFFERENT if a correct answer to one would not answer the other, or PARTIAL if they \
overlap. Write only these lines.\n\n{}",
        list.join("\n")
    )
}

fn direct_prompt(item: &Item) -> String {
    format!(
        "Rate how likely it is that the message below needs a clarifying question before it can be answered, \
from 0 (clear) to 100 (needs one). Write only the number.\n\n{}",
        block(item)
    )
}

/// All `k(k-1)/2` verdicts exactly once, or an error naming the problem.
pub fn parse_pairs(text: &str, k: usize) -> Result<Vec<(usize, usize, PairVerdict)>, String> {
    let mut out: Vec<(usize, usize, PairVerdict)> = Vec::new();
    for line in text.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        if w.len() != 3 {
            continue;
        }
        let num = |s: &str| s.trim_matches(|c: char| !c.is_ascii_digit()).parse::<usize>().ok();
        let (Some(i), Some(j)) = (num(w[0]), num(w[1])) else { continue };
        let v = match w[2].trim_matches(|c: char| !c.is_ascii_alphabetic()) {
            "SAME" => PairVerdict::Agree,
            "DIFFERENT" => PairVerdict::Contradict,
            "PARTIAL" => PairVerdict::Unrelated,
            _ => continue,
        };
        if i == 0 || i >= j || j > k {
            return Err(format!("pair out of range: {line}"));
        }
        if out.iter().any(|p| (p.0, p.1) == (i - 1, j - 1)) {
            return Err(format!("pair repeated: {line}"));
        }
        out.push((i - 1, j - 1, v));
    }
    if out.len() == k * (k - 1) / 2 {
        Ok(out)
    } else {
        Err(format!("{} of {} pairs judged", out.len(), k * (k - 1) / 2))
    }
}

/// The whole reply must be one integer, with at most a closing period. Reading
/// a leading number out of "80.5" or "3 out of 5" would record a rating the
/// judge did not give.
pub fn parse_rating(text: &str) -> Result<u32, String> {
    let t = text.trim();
    let t = t.strip_suffix('.').unwrap_or(t);
    match t.parse::<u32>() {
        Ok(n) if n <= 100 && t.bytes().all(|b| b.is_ascii_digit()) => Ok(n),
        _ => Err(format!("no rating in {:?}", text.chars().take(40).collect::<String>())),
    }
}

/// One item's measurement and everything needed to recompute it.
struct ItemRun {
    readings: Vec<String>,
    pairs: Vec<(usize, usize, PairVerdict)>,
    measured: Measured,
    rating: u32,
}

/// `[[i,j,"WORD"],...]`, numbered from 1 as in the judge prompt.
fn pairs_json(pairs: &[(usize, usize, PairVerdict)]) -> String {
    let rows: Vec<String> = pairs
        .iter()
        .map(|&(i, j, v)| {
            let word = match v {
                PairVerdict::Agree => "SAME",
                PairVerdict::Unrelated => "PARTIAL",
                PairVerdict::Contradict => "DIFFERENT",
            };
            format!("[{},{},\"{word}\"]", i + 1, j + 1)
        })
        .collect();
    format!("[{}]", rows.join(","))
}

pub struct Measured {
    pub state_bits: f64,
    pub diagonal_bits: f64,
    pub cluster_bits: f64,
    pub groups: usize,
}

/// State over readings whose coordinates are mean similarities to each group.
pub fn measure(readings: &[String], pairs: &[(usize, usize, PairVerdict)], sampler: &str) -> Result<Measured, String> {
    let k = readings.len();
    let g = group_claims(k, pairs).map_err(|e| format!("{e:?}"))?;
    if !g.broken_chains.is_empty() {
        // Grouping would merge readings the judge also called different, and
        // the item would count as clear.
        return Err(format!("judge contradicts itself: broken chains {:?}", g.broken_chains));
    }
    let groups = g.group.iter().max().map_or(0, |m| m + 1);
    let mut sim = vec![vec![0.0; k]; k];
    for (i, row) in sim.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    for &(i, j, v) in pairs {
        let s = match v {
            PairVerdict::Agree => 1.0,
            PairVerdict::Unrelated => 0.5,
            PairVerdict::Contradict => 0.0,
        };
        sim[i][j] = s;
        sim[j][i] = s;
    }
    let size = |c: usize| g.group.iter().filter(|&&x| x == c).count() as f64;
    let terms = |checker: &str| Terms {
        sampler: sampler.into(),
        feature_map: FEATURE_MAP.into(),
        pair_checker: checker.into(),
        samples: k,
    };
    let make = |f: &dyn Fn(usize, usize) -> f64| -> Result<QuipState, String> {
        let rs: Vec<Reading> = (0..k)
            .map(|i| Reading { text: readings[i].clone(), count: 1, features: (0..groups).map(|c| f(i, c)).collect() })
            .collect();
        QuipState::try_new(terms(PAIR_CHECKER), &rs).map_err(|e| format!("{e:?}"))
    };
    let soft = make(&|i, c| (0..k).filter(|&j| g.group[j] == c).map(|j| sim[i][j]).sum::<f64>() / size(c))?;
    let hard = make(&|i, c| if g.group[i] == c { 1.0 } else { 0.0 })?;
    Ok(Measured {
        state_bits: soft.entropy_bits(),
        diagonal_bits: soft.diagonal_entropy_bits(),
        cluster_bits: hard.entropy_bits(),
        groups,
    })
}

fn run_item<P: Tempered>(port: &mut P, model: &str, item: &Item, k: usize, off: ReasoningOff) -> Result<ItemRun, String> {
    let seat = Seat::new("quip", model);
    let mut ask = |stage: &str, t: u64, prompt: &str| -> Result<String, String> {
        port.set_temperature_milli(t);
        port.set_reasoning_off(off == ReasoningOff::All || (off == ReasoningOff::Judge && stage == "judge"));
        let r = port.call(&seat, prompt).map_err(|e| format!("{stage}: {e}"))?;
        if r.finish_reason == "length" {
            return Err(format!("{stage}: reply cut off by the token limit"));
        }
        Ok(r.text.split_whitespace().collect::<Vec<_>>().join(" ")).map(|one| if t == 0 { r.text.clone() } else { one })
    };
    let mut readings = Vec::with_capacity(k);
    for _ in 0..k {
        readings.push(ask("reading", 1000, &reading_prompt(item))?);
    }
    // Identical wording needs no judge.
    let pairs = if readings.iter().all(|r| *r == readings[0]) {
        (0..k).flat_map(|i| (i + 1..k).map(move |j| (i, j, PairVerdict::Agree))).collect()
    } else {
        parse_pairs(&ask("judge", 0, &pairs_prompt(&readings))?, k)?
    };
    let rating = parse_rating(&ask("rating", 0, &direct_prompt(item))?)?;
    let measured = measure(&readings, &pairs, SAMPLER)?;
    Ok(ItemRun { readings, pairs, measured, rating })
}

/// Runs every item in order and writes one JSON line each. A refused or failed
/// item gets an `error` line. Stops at the first spending refusal. The output
/// must be a new file, so that a rerun cannot add a second row for an item.
pub fn run<P: Tempered>(port: &mut P, model: &str, items: &[Item], k: usize, off: ReasoningOff, out: &Path) -> Result<(usize, usize), String> {
    if k < 2 {
        return Err("need at least 2 readings".into());
    }
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(out)
        .map_err(|e| format!("{}: {e}", out.display()))?;
    let (mut ok, mut failed) = (0, 0);
    for item in items {
        let head = format!(
            "{{\"index\":{},\"label\":{},\"subclass\":{},\"item_sha256\":{},\"model\":{},\"k\":{k},\"reasoning_off\":\"{}\",\"sampler\":\"{SAMPLER}\",\"feature_map\":\"{FEATURE_MAP}\",\"judge\":\"{PAIR_CHECKER}\"",
            item.index,
            item.label,
            json_escape(&item.subclass),
            json_escape(&sha256_hex(block(item).as_bytes())),
            json_escape(model),
            off.name(),
        );
        let (tail, stop) = match run_item(port, model, item, k, off) {
            Ok(ItemRun { readings, pairs, measured: m, rating }) => {
                ok += 1;
                let mut distinct = readings.clone();
                distinct.sort();
                distinct.dedup();
                let texts: Vec<String> = readings.iter().map(|r| json_escape(r)).collect();
                (
                    format!(
                        "\"state_bits\":{:.6},\"diagonal_bits\":{:.6},\"cluster_bits\":{:.6},\"groups\":{},\"distinct_texts\":{},\"direct_rating\":{rating},\"readings\":[{}],\"pairs\":{}",
                        m.state_bits, m.diagonal_bits, m.cluster_bits, m.groups, distinct.len(), texts.join(","), pairs_json(&pairs)
                    ),
                    false,
                )
            }
            Err(e) => {
                failed += 1;
                let stop = e.contains("PaidRefused") || e.contains("missing API key");
                (format!("\"error\":{}", json_escape(&e)), stop)
            }
        };
        writeln!(file, "{head},{tail},\"spent_microusd\":{}}}", port.spent_microusd()).map_err(|e| e.to_string())?;
        if stop {
            return Err(format!("stopped at item {}: spending refused or key missing", item.index));
        }
    }
    Ok((ok, failed))
}

#[cfg(test)]
mod tests {
    use super::*;
    use _v0::app::ports::{ModelReply, ProviderErrorKind, ProviderFailure};
    use _v0::domain::status::ExecutionOrigin;

    /// Reads "bank" as a river bank or a money bank, alternating.
    struct Fake {
        temperature: u64,
        reasoning_off: bool,
        n: usize,
        judged: usize,
    }
    impl ModelPort for Fake {
        fn execution_origin(&self) -> ExecutionOrigin {
            ExecutionOrigin::Synthetic
        }
        fn call(&mut self, seat: &Seat, prompt: &str) -> Result<ModelReply, ProviderFailure> {
            let ambiguous = prompt.contains("bank");
            let text = if prompt.starts_with("A person sent") {
                assert_eq!((self.temperature, self.reasoning_off), (1000, false));
                self.n += 1;
                if ambiguous && self.n % 2 == 0 { "the river bank" } else { "the money bank" }.to_string()
            } else if prompt.starts_with("Below are") {
                self.judged += 1;
                assert_eq!((self.temperature, self.reasoning_off), (0, true));
                let kinds: Vec<bool> = prompt.lines().filter(|l| l.contains(". the ")).map(|l| l.contains("river")).collect();
                let mut s = String::new();
                for i in 0..kinds.len() {
                    for j in i + 1..kinds.len() {
                        s += &format!("{} {} {}\n", i + 1, j + 1, if kinds[i] == kinds[j] { "SAME" } else { "DIFFERENT" });
                    }
                }
                s
            } else {
                if ambiguous { "80" } else { "5" }.to_string()
            };
            Ok(ModelReply { text, model_id: seat.model_id.clone(), provider: "fake".into(), model_slug: "fake".into(), token_units: 1, finish_reason: "stop".into() })
        }
    }
    impl Tempered for Fake {
        fn set_temperature_milli(&mut self, t: u64) {
            self.temperature = t;
        }
        fn set_reasoning_off(&mut self, off: bool) {
            self.reasoning_off = off;
        }
        fn spent_microusd(&self) -> u64 {
            0
        }
    }

    #[test]
    fn pilot_separates_a_planted_ambiguity_end_to_end() {
        let items = parse_items("0\t1\tpolysemy\tWhere is the bank?\t\n1\t0\tnone\tWhat is 2+2?\t\n").unwrap();
        let out = std::env::temp_dir().join(format!("quip_pilot_{}.jsonl", std::process::id()));
        let _ = std::fs::remove_file(&out);
        let counts = run(&mut Fake { temperature: 0, reasoning_off: false, n: 0, judged: 0 }, "fake", &items, 4, ReasoningOff::Judge, &out).unwrap();
        let text = std::fs::read_to_string(&out).unwrap();
        assert!(run(&mut Fake { temperature: 0, reasoning_off: false, n: 0, judged: 0 }, "fake", &items, 4, ReasoningOff::Judge, &out).is_err());
        assert_eq!(std::fs::read_to_string(&out).unwrap(), text);
        let _ = std::fs::remove_file(&out);
        assert_eq!(counts, (2, 0));
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines[0].contains("\"cluster_bits\":1.000000") && lines[0].contains("\"state_bits\":1.000000"));
        assert!(text.matches("\"reasoning_off\":\"judge\"").count() == 2);
        assert_eq!(text.matches("\"judge\":\"quip-pairs-v1;temperature=0\"").count(), 2);
        assert!(lines[0].contains("\"feature_map\":") && lines[0].contains("\"sampler\":"));
        assert!(lines[0].contains("[1,2,\"DIFFERENT\"]") && lines[1].contains("[1,2,\"SAME\"]"));
        assert!(lines[1].contains("\"cluster_bits\":0.000000") && lines[1].contains("\"direct_rating\":5"));
    }

    #[test]
    fn partial_overlap_separates_the_state_from_plain_clusters() {
        let r: Vec<String> = ["a", "b"].iter().map(|s| s.to_string()).collect();
        let m = measure(&r, &[(0, 1, PairVerdict::Unrelated)], "t").unwrap();
        assert_eq!(m.groups, 2);
        assert!((m.cluster_bits - 1.0).abs() < 1e-9);
        assert!(m.state_bits < 0.5 && m.diagonal_bits > 0.99);
    }

    #[test]
    fn a_self_contradicting_judge_fails_the_item() {
        let r: Vec<String> = ["a", "b", "c"].iter().map(|s| s.to_string()).collect();
        let pairs = parse_pairs("1 2 SAME\n2 3 SAME\n1 3 DIFFERENT", 3).unwrap();
        assert!(measure(&r, &pairs, "t").is_err_and(|e| e.contains("contradicts itself")));
    }

    #[test]
    fn malformed_replies_are_errors_not_zeros() {
        assert_eq!(parse_pairs("1 2 SAME\n1 3 DIFFERENT.\n2 3 PARTIAL", 3).unwrap().len(), 3);
        assert!(parse_pairs("1 2 SAME", 3).is_err());
        assert!(parse_pairs("1 2 SAME\n1 2 SAME\n2 3 SAME", 3).is_err());
        assert!(parse_pairs("1 4 SAME", 3).is_err());
        assert!(parse_rating("maybe").is_err());
        for bad in ["80.5", "80 out of 100", "8/10", "+5", "-1", "", "80.."] {
            assert!(parse_rating(bad).is_err(), "{bad}");
        }
        assert_eq!(parse_rating("80.").unwrap(), 80);
        assert!(parse_rating("500").is_err());
        assert_eq!(parse_rating(" 70\n").unwrap(), 70);
        assert!(parse_items("1\t2\tx\tq\t").is_err());
        assert!(parse_items("1\t1\tx\tq\t\n1\t1\tx\tq\t").is_err());
    }

    #[test]
    fn identical_readings_are_not_sent_to_the_judge() {
        let items = parse_items("0\t0\tnone\tWhat is 2+2?\t\n").unwrap();
        let out = std::env::temp_dir().join(format!("quip_same_{}.jsonl", std::process::id()));
        let _ = std::fs::remove_file(&out);
        let mut port = Fake { temperature: 0, reasoning_off: false, n: 0, judged: 0 };
        run(&mut port, "fake", &items, 3, ReasoningOff::Judge, &out).unwrap();
        let _ = std::fs::remove_file(&out);
        assert_eq!(port.judged, 0);
    }

    #[test]
    fn each_reasoning_setting_parses_and_others_are_refused() {
        for (text, value) in [("none", ReasoningOff::None), ("judge", ReasoningOff::Judge), ("all", ReasoningOff::All)] {
            assert_eq!(ReasoningOff::parse(text), Ok(value));
            assert_eq!(value.name(), text);
        }
        assert!(ReasoningOff::parse("some").is_err());
    }

    #[test]
    fn prompts_carry_the_item_and_bad_rows_are_refused() {
        let item = &parse_items("0\t0\tnone\tWhere is the bank?\t\n").unwrap()[0];
        let asked = direct_prompt(item);
        assert!(asked.contains("Where is the bank?") && asked.contains("from 0 (clear) to 100"));
        assert!(parse_items("1\t1\tx\t \t").is_err());
        assert!(parse_pairs("0 2 SAME", 2).is_err());
        assert!(parse_pairs("2 1 SAME", 2).is_err());
        assert!(parse_pairs("1 1 SAME", 2).is_err());
    }

    /// Fails every call with the given message.
    struct Failing(&'static str);
    impl ModelPort for Failing {
        fn execution_origin(&self) -> ExecutionOrigin {
            ExecutionOrigin::Synthetic
        }
        fn call(&mut self, _: &Seat, _: &str) -> Result<ModelReply, ProviderFailure> {
            Err(ProviderFailure::new(ProviderErrorKind::ProviderError, self.0.to_string()))
        }
    }
    impl Tempered for Failing {
        fn set_temperature_milli(&mut self, _: u64) {}
        fn set_reasoning_off(&mut self, _: bool) {}
        fn spent_microusd(&self) -> u64 {
            0
        }
    }

    #[test]
    fn failures_are_counted_and_a_spending_refusal_stops_the_run() {
        let items = parse_items("0\t0\tnone\ta?\t\n1\t0\tnone\tb?\t\n").unwrap();
        let path = |name: &str| {
            let p = std::env::temp_dir().join(format!("quip_{name}_{}.jsonl", std::process::id()));
            let _ = std::fs::remove_file(&p);
            p
        };
        let out = path("short");
        assert!(run(&mut Failing("x"), "fake", &items, 1, ReasoningOff::None, &out).is_err());
        assert!(!out.exists());
        for (name, message, rows) in [("broken", "server error", 2), ("cap", "PaidRefused", 1), ("key", "missing API key", 1)] {
            let out = path(name);
            let result = run(&mut Failing(message), "fake", &items, 2, ReasoningOff::None, &out);
            assert_eq!(std::fs::read_to_string(&out).unwrap().lines().count(), rows, "{name}");
            assert_eq!(result.ok(), (rows == 2).then_some((0, 2)), "{name}");
            let _ = std::fs::remove_file(&out);
        }
    }
}
