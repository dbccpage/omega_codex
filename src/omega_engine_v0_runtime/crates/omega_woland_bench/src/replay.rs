//! Offline replay: recompute every settled call, triple, grade, reuse hit and
//! admission from the stored bytes, with no model and no network.
//!
//! AuthorityEffect: None. Replay reads only `manifest.json`, the sealed keys
//! (for instances whose reveal is in the ledger) and the ledger. Any recomputed
//! value that differs from its record is `REPLAY_MISMATCH` naming the record.
use crate::learn::transport::{transport, RELATION_ROLES};
use crate::arms::{extract_prompt, plain_prompt, OperandText, CHECKER_ID, SYSTEM_TEXT};
use crate::ddc_rows::{verify_rows, DdcEmitter};
use crate::grade::grade;
use crate::host_solve::host_solve;
use crate::learn::{reproduce_twice, self_panel, CandidateItem};
use crate::ledger::{BenchLedger, LedgerEntry, LedgerKind};
use crate::manifest::{load_manifest, open_key, price_fraction, sha256_hex, Arm, KeyLine, Manifest, PublicInstance};
use crate::runner::{host_step, ledger_path, settle_reply, triple_key, CallResult, FinalAnswer, HostStep, RunOutcome, Terminal};
use crate::BenchError;
use omega_epistemic_immune_system::anti_skill::AntiSkillStatus;
use omega_epistemic_immune_system::thymus::ThymusVerdict;
use omega_symbol_game_runtime::pfp_task_turn::{PreparedTaskTurn, REPAIR_GUIDANCE_PREFIX};
use omega_types::ddc_op::DdcOp;
use omega_wdp::ddc::DdcStepRowV1;
use omega_woland::providers::transport::HttpReply;
use omega_woland::routing::RouteLeg;
use omega_woland::stage::exact::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayReport {
    pub head_sha256: String,
    pub records: u64,
    pub calls_rechecked: u64,
    pub triples_rechecked: u64,
    pub regraded: u64,
    pub reuse_hits_rechecked: u64,
    pub admissions_rechecked: u64,
    pub mismatches: u64,
    pub authority_effect: String,
}

fn mismatch(seq: u64, what: impl Into<String>) -> BenchError {
    BenchError::new("REPLAY_MISMATCH", format!("record {seq}: {}", what.into()))
}

fn first_genesis_manifest(path: &Path) -> Result<String, BenchError> {
    let file = std::fs::File::open(path).map_err(|e| BenchError::new("LEDGER_MISSING", e.to_string()))?;
    let line = std::io::BufReader::new(file)
        .lines()
        .next()
        .ok_or_else(|| BenchError::new("LEDGER_MISSING", "empty ledger"))?
        .map_err(|e| BenchError::new("LEDGER_IO", e.to_string()))?;
    let v: Value = serde_json::from_str(&line).map_err(|e| BenchError::new("LEDGER_CHAIN_INVALID", e.to_string()))?;
    v["payload"]["body"]["manifest_sha256"]
        .as_str()
        .map(str::to_string)
        .ok_or_else(|| BenchError::new("LEDGER_CHAIN_INVALID", "record 0 is not a genesis"))
}

struct Ix<'a> {
    intents: BTreeMap<String, &'a LedgerEntry>,
    replies: BTreeMap<String, &'a LedgerEntry>,
    calls: BTreeMap<String, &'a LedgerEntry>,
    holds: BTreeMap<String, &'a LedgerEntry>,
    ddc: BTreeMap<String, Vec<&'a LedgerEntry>>,
    reveals: BTreeMap<String, &'a LedgerEntry>,
    settled: BTreeMap<String, (&'a LedgerEntry, RunOutcome)>,
    operands: BTreeMap<String, (u64, OperandText)>,
    /// Operand id -> the instance its candidate was mined from.
    sources: BTreeMap<String, String>,
    grades: BTreeMap<String, &'a LedgerEntry>,
    /// (composite triple, part index) -> the last reuse hit or miss record.
    reuse: BTreeMap<(String, u64), &'a LedgerEntry>,
}

fn index(ledger: &BenchLedger) -> Result<Ix<'_>, BenchError> {
    let mut ix = Ix {
        intents: BTreeMap::new(),
        replies: BTreeMap::new(),
        calls: BTreeMap::new(),
        holds: BTreeMap::new(),
        ddc: BTreeMap::new(),
        reveals: BTreeMap::new(),
        settled: BTreeMap::new(),
        operands: BTreeMap::new(),
        sources: BTreeMap::new(),
        grades: BTreeMap::new(),
        reuse: BTreeMap::new(),
    };
    for e in ledger.entries() {
        let key = |k: &str| e.body[k].as_str().unwrap_or_default().to_string();
        let dup = |seen: bool| if seen { Err(mismatch(e.sequence, "duplicate record")) } else { Ok(()) };
        match e.kind {
            LedgerKind::Intent => dup(ix.intents.insert(key("attempt_id"), e).is_some())?,
            LedgerKind::ReplyBytes => dup(ix.replies.insert(key("attempt_id"), e).is_some())?,
            LedgerKind::SettledCall => dup(ix.calls.insert(key("attempt_id"), e).is_some())?,
            LedgerKind::AmbiguousHold => dup(ix.holds.insert(key("attempt_id"), e).is_some())?,
            LedgerKind::DdcRow => ix.ddc.entry(key("triple")).or_default().push(e),
            LedgerKind::ReuseHit | LedgerKind::ReuseMiss => {
                ix.reuse.insert((key("triple"), e.body["part"].as_u64().unwrap_or(u64::MAX)), e);
            }
            LedgerKind::KeyReveal => dup(ix.reveals.insert(key("id"), e).is_some())?,
            LedgerKind::Grade => dup(ix.grades.insert(key("triple"), e).is_some())?,
            LedgerKind::Settled => {
                let o: RunOutcome = serde_json::from_value(e.body.clone()).map_err(|err| mismatch(e.sequence, err.to_string()))?;
                dup(ix.settled.insert(o.triple.clone(), (e, o)).is_some())?;
            }
            LedgerKind::Candidate => {
                let op = e.body["item"]["operand"]["id"].as_str().unwrap_or_default().to_string();
                ix.sources.insert(op, e.body["item"]["source_instance"].as_str().unwrap_or_default().to_string());
            }
            LedgerKind::Admission if e.body["admitted"] == true => {
                let op: OperandText = serde_json::from_value(e.body["operand"].clone()).map_err(|err| mismatch(e.sequence, err.to_string()))?;
                ix.operands.insert(op.id.clone(), (e.sequence, op));
            }
            _ => {}
        }
    }
    Ok(ix)
}

fn split_triple(triple: &str) -> Option<(&str, Arm, u32)> {
    let mut it = triple.rsplitn(3, ':');
    let sample = it.next()?.parse().ok()?;
    let arm = match it.next()? {
        "PlainCheap" => Arm::PlainCheap,
        "WCold" => Arm::WCold,
        "WWarm" => Arm::WWarm,
        _ => return None,
    };
    Some((it.next()?, arm, sample))
}

fn resolve_instance(manifest: &Manifest, iid: &str) -> Option<PublicInstance> {
    if let Some(i) = manifest.instance(iid) {
        return Some(i.clone());
    }
    let (cmp, part) = iid.rsplit_once(".p")?;
    let composite = manifest.instance(cmp)?;
    let part_id = composite.parts.get(part.parse::<usize>().ok()?)?;
    let mut p = manifest.instance(part_id)?.clone();
    p.id = iid.to_string();
    Some(p)
}

struct Replayer<'a> {
    dir: &'a Path,
    manifest: &'a Manifest,
    leg: RouteLeg,
    ix: Ix<'a>,
    keys: BTreeMap<String, KeyLine>,
    report: ReplayReport,
}

impl Replayer<'_> {
    fn recompute_call(&mut self, attempt: &str, user: &str) -> Result<Option<(CallResult, u64, u64, u64)>, BenchError> {
        let Some(intent) = self.ix.intents.get(attempt).copied() else { return Ok(None) };
        if intent.body["user_sha256"] != sha256_hex(user.as_bytes()) {
            return Err(mismatch(intent.sequence, format!("intent {attempt}: the sent user text is not the text this code builds")));
        }
        let reserved = intent.body["reserved_microusd"].as_u64().unwrap_or(0);
        if let Some(hold) = self.ix.holds.get(attempt) {
            let code = hold.body["code"].as_str().unwrap_or_default().to_string();
            return Ok(Some((CallResult::Stop(Terminal::InfrastructureFailure(code)), reserved, 0, 0)));
        }
        let call = *self.ix.calls.get(attempt).ok_or_else(|| mismatch(intent.sequence, format!("intent {attempt} has no settlement")))?;
        let bytes = *self.ix.replies.get(attempt).ok_or_else(|| mismatch(call.sequence, format!("{attempt}: reply bytes missing")))?;
        let reply = HttpReply {
            status: u16::try_from(bytes.body["status"].as_u64().unwrap_or(0)).unwrap_or(0),
            body: hex::decode(bytes.body["body_hex"].as_str().unwrap_or_default()).map_err(|e| mismatch(bytes.sequence, e.to_string()))?,
            truncated: bytes.body["truncated"].as_str().map(str::to_string),
        };
        let s = settle_reply(&self.leg, &self.manifest.spec.model.model_id, reserved, &reply, &intent.body["pfp_binding"])?;
        let stored = &call.body;
        let same = stored["cost_microusd"] == json!(s.cost_microusd)
            && stored["cost_source"] == json!(s.cost_source)
            && stored["input_tokens"] == json!(s.input_tokens)
            && stored["output_tokens"] == json!(s.output_tokens)
            && stored["outcome"] == s.result.record()
            && stored["model"] == json!(s.model)
            && stored["finish_reason"] == json!(s.finish_reason);
        if !same {
            return Err(mismatch(call.sequence, format!("settled_call {attempt} does not recompute from its reply bytes")));
        }
        self.report.calls_rechecked += 1;
        Ok(Some((s.result, s.cost_microusd, s.input_tokens, s.output_tokens)))
    }

    fn user_text(&self, instance: &PublicInstance, attempt: &str, prompt: &str, guidance: Option<&str>) -> Result<String, BenchError> {
        let turn = PreparedTaskTurn::prepare(SYSTEM_TEXT, prompt, &instance.id, attempt, json!({}), CHECKER_ID)
            .map_err(|r| BenchError::new("PFP_PREPARE_FAILED", r.code))?;
        let mut user = turn.user;
        if let Some(g) = guidance {
            user.push_str(REPAIR_GUIDANCE_PREFIX);
            user.push_str(g);
        }
        Ok(user)
    }

    /// The arm, sample, instance and test a settled record must carry, from
    /// its triple key and the manifest alone.
    fn identity(&self, seq: u64, stored: &RunOutcome) -> Result<(), BenchError> {
        let (iid, arm, sample) = split_triple(&stored.triple).ok_or_else(|| mismatch(seq, "triple key"))?;
        let (instance_id, test) = match iid.rsplit_once(".p").and_then(|(cmp, i)| Some((self.manifest.instance(cmp)?, i.parse::<usize>().ok()?))) {
            Some((cmp, i)) => (cmp.parts.get(i).cloned().unwrap_or_default(), format!("{}/part", cmp.test)),
            None => {
                let i = self.manifest.instance(iid).ok_or_else(|| mismatch(seq, format!("unknown instance {iid}")))?;
                (i.id.clone(), i.test.clone())
            }
        };
        let planned = self.manifest.spec.tests.get(test.trim_end_matches("/part")).is_some_and(|t| t.arms.contains(&arm) && sample < t.samples);
        if stored.arm != arm || stored.sample != sample || stored.instance_id != instance_id || stored.test != test || !planned {
            return Err(mismatch(seq, format!("settled {}: arm, sample, instance or test differs from its key", stored.triple)));
        }
        Ok(())
    }

    /// Calls, cost and tokens of one triple, summed from its call records.
    fn triple_totals(&self, triple: &str) -> (u32, u64, u64, u64) {
        let prefix = format!("{triple}:");
        let (mut calls, mut cost, mut tin, mut tout) = (0u32, 0u64, 0u64, 0u64);
        for (attempt, intent) in self.ix.intents.range(prefix.clone()..).take_while(|(a, _)| a.starts_with(&prefix)) {
            calls += 1;
            if let Some(c) = self.ix.calls.get(attempt) {
                cost += c.body["cost_microusd"].as_u64().unwrap_or(0);
                tin += c.body["input_tokens"].as_u64().unwrap_or(0);
                tout += c.body["output_tokens"].as_u64().unwrap_or(0);
            } else {
                cost += intent.body["reserved_microusd"].as_u64().unwrap_or(0);
            }
        }
        (calls, cost, tin, tout)
    }

    fn composite(&mut self, seq: u64, stored: &RunOutcome) -> Result<(), BenchError> {
        let cmp = self.manifest.instance(&stored.instance_id).ok_or_else(|| mismatch(seq, "unknown composite"))?;
        if stored.part_triples.len() != cmp.parts.len() || stored.final_answer.is_some() || !stored.operand_ids.is_empty() {
            return Err(mismatch(seq, "composite shape differs from its manifest entry"));
        }
        let (mut calls, mut cost, mut tin, mut tout) = (0u32, 0u64, 0u64, 0u64);
        let mut terminal = Terminal::Answered;
        let mut letters = String::new();
        for (i, part_triple) in stored.part_triples.iter().enumerate() {
            let r = *self.ix.reuse.get(&(stored.triple.clone(), i as u64)).ok_or_else(|| mismatch(seq, format!("composite part {i} has no reuse record")))?;
            if r.sequence >= seq {
                return Err(mismatch(seq, format!("composite part {i} decided after settlement")));
            }
            let fresh = triple_key(&format!("{}.p{i}", cmp.id), stored.arm, stored.sample);
            let expected = if r.kind == LedgerKind::ReuseHit { r.body["source_triple"].as_str().unwrap_or_default().to_string() } else { fresh.clone() };
            if *part_triple != expected || r.body["part_id"] != cmp.parts[i].as_str() {
                return Err(mismatch(seq, format!("composite part {i} does not match its reuse record")));
            }
            if r.kind == LedgerKind::ReuseMiss {
                let (_, o) = self.ix.settled.get(part_triple).ok_or_else(|| mismatch(seq, format!("composite part {part_triple} not settled")))?;
                calls += o.calls;
                cost += o.cost_microusd;
                tin += o.input_tokens;
                tout += o.output_tokens;
                letters.push_str(&o.ddc_letters);
                if o.terminal != Terminal::Answered && terminal == Terminal::Answered {
                    terminal = o.terminal.clone();
                }
            }
        }
        if (calls, cost, tin, tout) != (stored.calls, stored.cost_microusd, stored.input_tokens, stored.output_tokens)
            || terminal != stored.terminal
            || letters != stored.ddc_letters
        {
            return Err(mismatch(seq, "composite calls, cost, tokens, terminal or letters differ from its fresh parts"));
        }
        self.report.triples_rechecked += 1;
        Ok(())
    }

    /// An admitted operand by id, or, when the test declares `relation_roles`,
    /// the host transport of an admitted operand into this instance's disguise.
    fn operand(&self, test: &str, instance: &PublicInstance, id: &str) -> Option<(u64, OperandText)> {
        if let Some((at, op)) = self.ix.operands.get(id) {
            return Some((*at, op.clone()));
        }
        let declared = self.manifest.spec.tests.get(test.split('/').next().unwrap_or(test))?.transport.as_deref() == Some(RELATION_ROLES);
        if !declared {
            return None;
        }
        self.ix.operands.iter().find_map(|(parent, (at, op))| {
            let from = self.manifest.instance(self.ix.sources.get(parent)?)?.disguise;
            transport(op, from, instance.disguise).filter(|t| t.id == id).map(|t| (*at, t))
        })
    }

    fn triple(&mut self, seq: u64, stored: &RunOutcome) -> Result<(), BenchError> {
        self.identity(seq, stored)?;
        if stored.host_outcome.as_deref() == Some("COMPOSITE") {
            return self.composite(seq, stored);
        }
        if matches!(&stored.terminal, Terminal::AmbiguousHold)
            || stored.terminal == Terminal::InfrastructureFailure("INTERRUPTED".into())
        {
            let prefix = format!("{}:", stored.triple);
            let held = self.ix.holds.keys().filter(|a| a.starts_with(&prefix)).count();
            let (calls, cost, tin, tout) = self.triple_totals(&stored.triple);
            let open = self.ix.intents.keys().filter(|a| a.starts_with(&prefix)).any(|a| !self.ix.calls.contains_key(a) && !self.ix.holds.contains_key(a));
            let interrupted_ok = stored.terminal == Terminal::AmbiguousHold || held == 0;
            if (stored.terminal == Terminal::AmbiguousHold && held == 0)
                || !interrupted_ok
                || open
                || (calls, cost, tin, tout) != (stored.calls, stored.cost_microusd, stored.input_tokens, stored.output_tokens)
                || stored.final_answer.is_some()
            {
                return Err(mismatch(seq, format!("held or interrupted {} does not recompute from its call records", stored.triple)));
            }
            self.report.triples_rechecked += 1;
            return Ok(());
        }
        let (iid, arm, _) = split_triple(&stored.triple).ok_or_else(|| mismatch(seq, "triple key"))?;
        let instance = resolve_instance(self.manifest, iid).ok_or_else(|| mismatch(seq, format!("unknown instance {iid}")))?;
        let mut operands = Vec::new();
        for id in &stored.operand_ids {
            let (at, op) = self.operand(&stored.test, &instance, id).ok_or_else(|| mismatch(seq, format!("operand {id} was never admitted")))?;
            if at >= seq {
                return Err(mismatch(seq, format!("operand {id} used before its admission")));
            }
            operands.push(op);
        }
        let (mut calls, mut cost, mut tin, mut tout) = (0u32, 0u64, 0u64, 0u64);
        let mut terminal = Terminal::Answered;
        let (mut final_answer, mut model_answer, mut host_outcome) = (None, None, None);
        let mut ddc = DdcEmitter::new();
        let max = if arm.is_woland() { self.manifest.spec.max_calls_per_instance } else { 1 };
        let prompt = if arm.is_woland() { extract_prompt(&instance, &operands) } else { plain_prompt(&instance) };
        let mut guidance: Option<String> = None;
        for i in 0..max {
            let attempt = format!("{}:{i}", stored.triple);
            let user = self.user_text(&instance, &attempt, &prompt, guidance.as_deref())?;
            // The only stop before an intent record is the budget check.
            let Some((result, c, a, b)) = self.recompute_call(&attempt, &user)? else {
                terminal = Terminal::BudgetExhausted;
                break;
            };
            calls += 1;
            cost += c;
            tin += a;
            tout += b;
            let answer = match result {
                CallResult::Stop(t) => {
                    terminal = t;
                    break;
                }
                CallResult::Answer(a) => a,
            };
            model_answer = Some(FinalAnswer::from_result(answer.clone()));
            if !arm.is_woland() {
                final_answer = model_answer.clone();
                break;
            }
            match host_step(&instance.text, &stored.triple, arm, i, &answer, i + 1 == max, &mut ddc) {
                HostStep::Retry(g) => guidance = Some(g),
                HostStep::Final { answer, host_outcome: h } => {
                    final_answer = Some(answer);
                    host_outcome = Some(h);
                    break;
                }
            }
        }
        if self.ix.intents.contains_key(&format!("{}:{calls}", stored.triple)) && terminal != Terminal::BudgetExhausted {
            return Err(mismatch(seq, "a call was sent after the host had finished"));
        }
        if arm.is_woland() && terminal == Terminal::Answered {
            ddc.emit(DdcOp::Terminalize, "host:bench", "answered", "settled", &stored.triple, None);
        }
        if terminal != Terminal::Answered {
            final_answer = None;
        }
        let rows: Vec<DdcStepRowV1> = self
            .ix
            .ddc
            .get(&stored.triple)
            .map(|v| v.iter().filter_map(|e| serde_json::from_value(e.body["row"].clone()).ok()).collect())
            .unwrap_or_default();
        verify_rows(&rows).map_err(|e| mismatch(seq, e.detail().to_string()))?;
        let fields = [
            ("terminal", stored.terminal == terminal),
            ("calls", stored.calls == calls),
            ("cost", stored.cost_microusd == cost),
            ("tokens", stored.input_tokens == tin && stored.output_tokens == tout),
            ("final_answer", stored.final_answer == final_answer),
            ("model_answer", stored.model_answer == model_answer),
            ("host_outcome", stored.host_outcome == host_outcome),
            ("ddc", stored.ddc_letters == ddc.letters() && rows.iter().map(|r| &r.step_hash).eq(ddc.rows().iter().map(|r| &r.step_hash))),
        ];
        if let Some((name, _)) = fields.iter().find(|(_, ok)| !ok) {
            return Err(mismatch(seq, format!("settled {}: {name} does not recompute", stored.triple)));
        }
        self.report.triples_rechecked += 1;
        Ok(())
    }

    fn key(&mut self, id: &str, at: u64) -> Result<KeyLine, BenchError> {
        let reveal = *self.ix.reveals.get(id).ok_or_else(|| mismatch(at, format!("grade of {id} without a key reveal")))?;
        if reveal.sequence >= at {
            return Err(mismatch(at, format!("grade of {id} before its key reveal")));
        }
        if let Some(k) = self.keys.get(id) {
            return Ok(k.clone());
        }
        let k = open_key(self.dir, self.manifest, id, &BTreeSet::from([id.to_string()]))?;
        let line = serde_json::to_string(&k).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
        if reveal.body["key_sha256"] != sha256_hex(line.as_bytes()) {
            return Err(mismatch(reveal.sequence, format!("key reveal of {id} differs from the sealed key")));
        }
        self.keys.insert(id.to_string(), k.clone());
        Ok(k)
    }

    fn grade_record(&mut self, e: &LedgerEntry) -> Result<(), BenchError> {
        let id = e.body["instance_id"].as_str().unwrap_or_default().to_string();
        let key = self.key(&id, e.sequence)?;
        let triple = e.body["triple"].as_str().unwrap_or_default();
        let recomputed = if e.body["arm"] == "HostOnly" {
            if triple != format!("{id}:HostOnly:0") || self.ix.settled.contains_key(triple) {
                return Err(mismatch(e.sequence, "a host-only grade must name the reference triple of its instance"));
            }
            let truth = key.instance.carrier.as_ref().ok_or_else(|| mismatch(e.sequence, "host-only grade without a carrier"))?;
            grade(&key.instance, &Ok(host_solve(truth)?.to_answer(Some(truth)))).0
        } else {
            let (settled, o) = self.ix.settled.get(triple).ok_or_else(|| mismatch(e.sequence, format!("grade of unsettled {triple}")))?;
            let same = e.body["arm"] == o.arm.as_str()
                && e.body["instance_id"] == o.instance_id.as_str()
                && e.body["test"] == o.test.as_str()
                && e.body["sample"] == o.sample;
            if !same {
                return Err(mismatch(e.sequence, format!("grade of {triple} names another arm, instance, test or sample")));
            }
            if settled.sequence >= e.sequence || o.terminal != Terminal::Answered {
                return Err(mismatch(e.sequence, format!("grade of {triple} before settlement or of a terminal")));
            }
            let answer = o.final_answer.as_ref().ok_or_else(|| mismatch(e.sequence, "graded triple has no answer"))?;
            grade(&key.instance, &answer.as_result()).0
        };
        if e.body["grade"] != recomputed.as_str() || e.body["is_bluff"] != recomputed.is_bluff() {
            return Err(mismatch(e.sequence, format!("grade of {triple} does not recompute")));
        }
        self.report.regraded += 1;
        Ok(())
    }

    fn reuse_hit(&mut self, e: &LedgerEntry) -> Result<(), BenchError> {
        let source = e.body["source_triple"].as_str().unwrap_or_default();
        let g = *self.ix.grades.get(source).ok_or_else(|| mismatch(e.sequence, "reuse hit without a source grade"))?;
        if g.sequence >= e.sequence || g.body["grade"] != "CORRECT_WITNESSED" || g.record_sha256 != e.body["grade_record_sha256"].as_str().unwrap_or_default() {
            return Err(mismatch(e.sequence, "reuse hit source is not an earlier checked-correct grade"));
        }
        let (_, o) = self.ix.settled.get(source).ok_or_else(|| mismatch(e.sequence, "reuse source unsettled"))?;
        let Some(FinalAnswer::Answer(a)) = &o.final_answer else { return Err(mismatch(e.sequence, "reuse source has no answer")) };
        let digest = sha256_hex(serde_json::to_string(a).unwrap_or_default().as_bytes());
        let part = self.manifest.instance(e.body["part_id"].as_str().unwrap_or_default());
        let src = self.manifest.instance(&o.instance_id);
        if e.body["answer_sha256"] != digest || part.map(|p| &p.text) != src.map(|s| &s.text) {
            return Err(mismatch(e.sequence, "reused answer or part text differs from its source"));
        }
        self.report.reuse_hits_rechecked += 1;
        Ok(())
    }

    fn admission(&mut self, e: &LedgerEntry, ledger: &BenchLedger) -> Result<(), BenchError> {
        let rule = e.body["rule_sha256"].as_str().unwrap_or_default();
        if rule != self.manifest.admission_rule_sha256 || !rule_is_signed(rule) {
            return Err(mismatch(e.sequence, "admission under a rule digest this build does not hold as signed rule A"));
        }
        let op_id = e.body["operand"]["id"].as_str().unwrap_or_default();
        let candidate = ledger
            .entries()
            .iter()
            .filter(|c| c.kind == LedgerKind::Candidate && c.sequence < e.sequence)
            .filter_map(|c| serde_json::from_value::<CandidateItem>(c.body["item"].clone()).ok())
            .filter(|c| c.operand.id == op_id)
            .last()
            .ok_or_else(|| mismatch(e.sequence, "admission without a candidate"))?;
        let mut spec = candidate.spec.clone();
        if spec.status != AntiSkillStatus::Proposed || !matches!(self_panel(self.manifest)?.screen(&mut spec), ThymusVerdict::Survived { .. }) {
            return Err(mismatch(e.sequence, "admitted operand does not survive the self panel"));
        }
        let outcome = self.ix.settled.get(&candidate.source_triple).map(|(_, o)| o.clone()).ok_or_else(|| mismatch(e.sequence, "candidate source unsettled"))?;
        let g = *self.ix.grades.get(&candidate.source_triple).ok_or_else(|| mismatch(e.sequence, "candidate source ungraded"))?;
        let recorded = crate::grade::Grade::from_str_code(g.body["grade"].as_str().unwrap_or_default())
            .ok_or_else(|| mismatch(g.sequence, "grade code"))?;
        let instance = resolve_instance(self.manifest, &candidate.source_instance).ok_or_else(|| mismatch(e.sequence, "candidate instance"))?;
        let key = self.key(&candidate.source_instance, e.sequence)?;
        let reproduced = reproduce_twice(&instance, &key, &outcome, recorded);
        if !reproduced || e.body["reproduced"] != true || e.body["receipt"]["admitted_by"] == json!(candidate.producer) {
            return Err(mismatch(e.sequence, "admission does not meet rule A on replay"));
        }
        self.report.admissions_rechecked += 1;
        Ok(())
    }
}

/// True when `digest` is the signed rule A this build carries. Under the
/// test-only feature, a test-supplied digest (checked against the manifest by
/// the caller) is accepted instead.
fn rule_is_signed(digest: &str) -> bool {
    if cfg!(feature = "bench-test-rule") {
        return true;
    }
    crate::manifest::ADMISSION_RULE_A_SHA256 == Some(digest)
}

/// Replay one run of a frozen manifest. Read-only: no record is written.
pub fn replay(dir: &Path, run_id: &str) -> Result<ReplayReport, BenchError> {
    let (manifest, manifest_sha) = load_manifest(dir)?;
    let path = ledger_path(dir, run_id);
    if first_genesis_manifest(&path)? != manifest_sha {
        return Err(BenchError::new("MANIFEST_DIGEST_MISMATCH", "manifest.json is not the manifest this run was started on"));
    }
    let ledger = BenchLedger::open(&path, run_id, &manifest_sha)?;
    let price_in = price_fraction(&manifest.spec.model.price_in)?;
    let price_out = price_fraction(&manifest.spec.model.price_out)?;
    let leg = RouteLeg {
        router: manifest.spec.model.router.clone(),
        model: manifest.spec.model.model_id.clone(),
        input_microusd_per_token: Rational(price_in),
        output_microusd_per_token: Rational(price_out),
        id_verified: manifest.spec.model.dated,
    };
    let ix = index(&ledger)?;
    let mut r = Replayer {
        dir,
        manifest: &manifest,
        leg,
        ix,
        keys: BTreeMap::new(),
        report: ReplayReport {
            head_sha256: ledger.head_sha256().unwrap_or_default().to_string(),
            records: ledger.len(),
            calls_rechecked: 0,
            triples_rechecked: 0,
            regraded: 0,
            reuse_hits_rechecked: 0,
            admissions_rechecked: 0,
            mismatches: 0,
            authority_effect: "None".into(),
        },
    };
    let settled: Vec<(u64, RunOutcome)> = r.ix.settled.values().map(|(e, o)| (e.sequence, o.clone())).collect();
    for (seq, o) in &settled {
        r.triple(*seq, o)?;
    }
    for attempt in r.ix.calls.keys() {
        if !r.ix.intents.contains_key(attempt) {
            return Err(mismatch(r.ix.calls[attempt].sequence, "settled call without an intent"));
        }
    }
    for e in ledger.entries() {
        match e.kind {
            LedgerKind::Grade => r.grade_record(e)?,
            LedgerKind::ReuseHit => r.reuse_hit(e)?,
            LedgerKind::Admission if e.body["admitted"] == true => r.admission(e, &ledger)?,
            _ => {}
        }
    }
    // Completeness: every revealed instance carries its reference grade and a
    // grade for each answered triple, so no grade can be dropped unseen.
    let revealed: Vec<String> = r.ix.reveals.keys().cloned().collect();
    for id in &revealed {
        let at = r.ix.reveals[id].sequence + 1;
        let key = r.key(id, at)?;
        if key.instance.carrier.is_some() && !r.ix.grades.contains_key(&format!("{id}:HostOnly:0")) {
            return Err(mismatch(r.ix.reveals[id].sequence, format!("{id} is revealed but has no host-only reference grade")));
        }
    }
    for (seq, o) in &settled {
        let answered = o.terminal == Terminal::Answered && o.host_outcome.as_deref() != Some("COMPOSITE");
        if answered && r.ix.reveals.contains_key(&o.instance_id) && !r.ix.grades.contains_key(&o.triple) {
            // A fresh composite part is graded just before its composite
            // settles; until then (an interrupted composite) it may be ungraded.
            let in_settled_composite = settled.iter().any(|(_, c)| c.part_triples.contains(&o.triple));
            if !o.test.ends_with("/part") || in_settled_composite {
                return Err(mismatch(*seq, format!("{} is answered and its key revealed, but it has no grade", o.triple)));
            }
        }
    }
    // Mode: every intent names the same port, and a scripted run carries its
    // dry_run record. A full re-seal can still forge this; pin the head hash.
    let ports: BTreeSet<&str> = r.ix.intents.values().filter_map(|i| i.body["port"].as_str()).collect();
    let dry = ledger.of_kind(LedgerKind::DryRun).next().is_some();
    let consistent = match (ports.len(), ports.iter().next()) {
        (0, _) => r.ix.intents.is_empty(),
        (1, Some(&"scripted")) => dry,
        (1, Some(&"live")) => !dry,
        _ => false,
    };
    if !consistent || r.ix.intents.values().any(|i| i.body["port"].as_str().is_none()) {
        return Err(BenchError::new("REPLAY_MISMATCH", "intents disagree on the port, or the dry_run record does not match them"));
    }
    Ok(r.report)
}
