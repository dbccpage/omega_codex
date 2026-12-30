//! Candidate and law-pattern detection application orchestration.
//!
//! AuthorityEffect: None.

use crate::domain::detect::{
    alias_whitelist_from_text, detect_cli_payload, AliasWhitelist, DetectCliPayload, DetectRecord,
};
use crate::infrastructure::jsonl::{
    parse_json_bounded, read_bounded_line, LineRead, MAX_JSON_DEPTH,
};
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome};
use std::io::BufRead;
use std::path::Path;

pub struct DetectOptions<'a> {
    pub mode: &'a str,
    pub max_pairs_per_bucket: Option<usize>,
    pub max_scores: Option<usize>,
    pub max_postings: Option<usize>,
    pub aliases_path: Option<&'a Path>,
    pub max_rare_df: usize,
}

pub fn load_detect_records<R: BufRead>(mut reader: R) -> Result<Vec<DetectRecord>, EngineError> {
    let mut records = Vec::new();
    let mut buf = Vec::new();
    let mut line_idx = 0usize;
    loop {
        let res = read_bounded_line(&mut reader, &mut buf, None)
            .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match res {
            LineRead::Eof => break,
            LineRead::MemoryCap(_) => {
                return Err(EngineError::new(
                    crate::infrastructure::memory_cap::REFUSAL_CODE,
                    crate::infrastructure::memory_cap::refusal_detail(&format!("detect: loading line {line_idx}")),
                ));
            }
            LineRead::TooLong(_) => {
                return Err(EngineError::new("io-error", "unexpected line length bound"));
            }
            LineRead::Line(()) => {}
        }
        let text = std::str::from_utf8(&buf)
            .map_err(|e| EngineError::new("invalid-utf8", format!("line {line_idx}: {e}")))?;
        let trimmed = text.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json_bounded(trimmed, MAX_JSON_DEPTH).map_err(|e| {
            EngineError::new("malformed-json", format!("line {line_idx}: {}", e.detail))
        })?;
        records.push(DetectRecord::from_json_value(&val)?);
    }
    Ok(records)
}

pub fn run_detect<R: BufRead>(
    reader: R,
    opts: &DetectOptions<'_>,
) -> EngineResult<DetectCliPayload> {
    let records = load_detect_records(reader)?;
    let whitelist: Option<AliasWhitelist> = match opts.aliases_path {
        Some(path) => {
            let text = std::fs::read_to_string(path)
                .map_err(|e| EngineError::new("io-error", format!("{}: {e}", path.display())))?;
            Some(alias_whitelist_from_text(&text)?)
        }
        None => None,
    };
    let payload = detect_cli_payload(
        &records,
        opts.mode,
        opts.max_pairs_per_bucket,
        whitelist.as_ref(),
        opts.max_rare_df,
        opts.max_scores,
        opts.max_postings,
    )?;
    Ok(MathematicalOutcome::Accepted(payload))
}
