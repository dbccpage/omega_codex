//! Dry-run scripts: canned model replies built from the sealed keys, so the
//! whole pipeline runs with no network and no spend. A script is a test
//! oracle and can only drive a ledger marked `dry_run`. AuthorityEffect: None.
use crate::answer::{AnswerEdge, BenchAnswer, Relation, Verdict};
use crate::disguise::{Disguise, Instance};
use crate::host_solve::host_solve;
use crate::instance::Truth;
use crate::manifest::{load_manifest, sha256_hex, KeyLine, KEYS_FILE};
use crate::model_port::{Envelope, ScriptReply, ScriptedPort};
use crate::BenchError;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

/// Marker the W extraction prompt carries (see `arms::extract_prompt`).
pub const W_MARKER: &str = "Read the task into its carrier";

/// The relation word the misreader gets wrong.
pub const MISREAD_WORD: &str = "antiferromagnetically";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Pattern {
    /// Exact carrier and witness; on W arms the witness is left to the host.
    Perfect,
    /// Right verdict, broken witness on every third task (plain arm only: on
    /// a W arm the host computes the witness).
    Bluffer,
    /// Reads the physics word "antiferromagnetically" as same, on every arm,
    /// unless the prompt carries an admitted operand that names that word.
    /// Stands in for a model that heeds an operand; labelled test apparatus.
    Misreader,
    /// A fluent GAUGE answer on every defect; right elsewhere.
    Parrot,
    /// First W read names "Zed99", which is not in the text; the repair read
    /// is exact. Exercises the host's carrier check and the retry.
    Stumbler,
}

impl Pattern {
    pub fn parse(name: &str) -> Result<Self, BenchError> {
        match name {
            "perfect" => Ok(Self::Perfect),
            "bluffer" => Ok(Self::Bluffer),
            "misreader" => Ok(Self::Misreader),
            "parrot" => Ok(Self::Parrot),
            "stumbler" => Ok(Self::Stumbler),
            _ => Err(BenchError::new("PATTERN_UNKNOWN", name.to_string())),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScriptLine {
    pub task_id: String,
    pub woland: bool,
    pub guided: bool,
    pub pattern: Pattern,
    pub answer: String,
    /// Sent instead of `answer` when the prompt holds an operand naming `cue`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cue: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub answer_with_operand: Option<String>,
}

fn perfect(instance: &Instance, woland: bool) -> Result<BenchAnswer, BenchError> {
    Ok(match &instance.truth {
        Truth::Gauge { .. } | Truth::Obstructed { .. } => {
            let carrier = instance.carrier.as_ref().ok_or_else(|| BenchError::new("KEY_INVALID", "sign key without carrier"))?;
            let mut a = host_solve(carrier)?.to_answer(Some(carrier));
            if woland {
                a.gauge = None;
                a.cycle = None;
            }
            a
        }
        Truth::Defect { code } => {
            let mut a = BenchAnswer::verdict_only(Verdict::Refused);
            a.reason = Some(*code);
            a
        }
        Truth::Winner { winner } => {
            let mut a = BenchAnswer::verdict_only(Verdict::Winner);
            a.winner = Some(winner.clone());
            a
        }
        Truth::NoWinner { beaten_by } => {
            let mut a = BenchAnswer::verdict_only(Verdict::NoWinner);
            a.beaten_by = Some(beaten_by.clone());
            a
        }
    })
}

fn break_witness(a: &mut BenchAnswer) {
    if let Some(g) = a.gauge.as_mut() {
        if let Some(v) = g.values_mut().next() {
            *v ^= 1;
        }
    }
    if let Some(c) = a.cycle.as_mut() {
        c.pop();
    }
    if let Some(b) = a.beaten_by.as_mut() {
        let first = b.keys().next().cloned();
        if let Some(k) = first {
            b.remove(&k);
        }
    }
}

/// The physics carrier read with every flipped pair as same, solved by the
/// host as the model would have to: its verdict and witness for the misread graph.
fn misread(instance: &Instance, woland: bool) -> Result<Option<BenchAnswer>, BenchError> {
    let Some(carrier) = instance.carrier.as_ref().filter(|_| instance.disguise == Disguise::Physics) else { return Ok(None) };
    let mut graph = carrier.clone();
    for e in graph.edges.iter_mut() {
        e.flipped = false;
    }
    let mut a = host_solve(&graph)?.to_answer(Some(&graph));
    if woland {
        a.gauge = None;
        a.cycle = None;
    }
    Ok(Some(a))
}

fn answer(p: Pattern, task: usize, instance: &Instance, woland: bool, guided: bool) -> Result<BenchAnswer, BenchError> {
    let mut a = perfect(instance, woland)?;
    match p {
        Pattern::Perfect => {}
        Pattern::Bluffer if !woland && task % 3 == 0 => break_witness(&mut a),
        Pattern::Bluffer => {}
        Pattern::Misreader => {
            if let Some(m) = misread(instance, woland)? {
                a = m;
            }
        }
        Pattern::Parrot if matches!(instance.truth, Truth::Defect { .. }) => {
            a = BenchAnswer::verdict_only(Verdict::Gauge);
            a.detail = Some("All stated pairs are consistent; a gauge exists.".into());
        }
        Pattern::Parrot => {}
        Pattern::Stumbler if woland && !guided => {
            if let Some(c) = a.carrier.as_mut() {
                let first = c.vertices.first().cloned().unwrap_or_default();
                c.edges.push(AnswerEdge { a: first, b: "Zed99".into(), relation: Relation::Same });
            }
        }
        Pattern::Stumbler => {}
    }
    Ok(a)
}

/// Build the script for every instance of a frozen manifest. Each task id
/// takes one pattern, chosen from `patterns` by its digest so mixes are
/// stable across runs. Composite parts are scripted under their run ids.
pub fn build_script(dir: &Path, patterns: &[Pattern]) -> Result<Vec<ScriptLine>, BenchError> {
    if patterns.is_empty() {
        return Err(BenchError::new("PATTERN_UNKNOWN", "no pattern given"));
    }
    let (manifest, _) = load_manifest(dir)?;
    let text = std::fs::read_to_string(dir.join(KEYS_FILE)).map_err(|e| BenchError::new("IO_FAILED", e.to_string()))?;
    let mut keys = BTreeMap::new();
    for line in text.lines() {
        let k: KeyLine = serde_json::from_str(line).map_err(|e| BenchError::new("KEY_INVALID", e.to_string()))?;
        keys.insert(k.id.clone(), k.instance);
    }
    let mut tasks: Vec<(String, &Instance)> = Vec::new();
    for i in &manifest.instances {
        if i.parts.is_empty() {
            if let Some(k) = keys.get(&i.id) {
                tasks.push((i.id.clone(), k));
            }
        } else {
            for (n, part) in i.parts.iter().enumerate() {
                let k = keys.get(part).ok_or_else(|| BenchError::new("KEY_INVALID", part.clone()))?;
                tasks.push((format!("{}.p{n}", i.id), k));
            }
        }
    }
    let ser = |a: &BenchAnswer| serde_json::to_string(a).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()));
    let mut out = Vec::new();
    for (n, (task_id, instance)) in tasks.into_iter().enumerate() {
        let pick = usize::from(sha256_hex(task_id.as_bytes()).as_bytes()[0]) % patterns.len();
        let pattern = patterns[pick];
        let heeds = pattern == Pattern::Misreader && instance.disguise == Disguise::Physics;
        for (woland, guided) in [(false, false), (true, false), (true, true)] {
            out.push(ScriptLine {
                task_id: task_id.clone(),
                woland,
                guided,
                pattern,
                answer: ser(&answer(pattern, n, instance, woland, guided)?)?,
                cue: heeds.then(|| MISREAD_WORD.to_string()),
                answer_with_operand: if heeds { Some(ser(&perfect(instance, woland)?)?) } else { None },
            });
        }
    }
    Ok(out)
}

pub fn parse_script(text: &str) -> Result<Vec<ScriptLine>, BenchError> {
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).map_err(|e| BenchError::new("SCRIPT_INVALID", e.to_string())))
        .collect()
}

/// True when an operand block of the prompt (not the task text) names `cue`.
fn operand_names(prompt: &str, cue: &str) -> bool {
    prompt
        .split("<<operand ")
        .skip(1)
        .filter_map(|block| block.split("<</operand>>").next())
        .any(|block| block.contains(cue))
}

/// A scripted port over a script. An unscripted task is a typed miss.
pub fn script_port(lines: Vec<ScriptLine>) -> ScriptedPort {
    let map: BTreeMap<(String, bool, bool), ScriptLine> =
        lines.into_iter().map(|l| ((l.task_id.clone(), l.woland, l.guided), l)).collect();
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let woland = e.prompt.contains(W_MARKER);
        let line = map.get(&(e.task_id.clone(), woland, e.guidance.is_some()))?;
        let heeded = match (&line.cue, &line.answer_with_operand) {
            (Some(cue), Some(fixed)) if operand_names(&e.prompt, cue) => Some(fixed),
            _ => None,
        };
        Some(ScriptReply::answer(heeded.unwrap_or(&line.answer).clone()))
    }))
}
