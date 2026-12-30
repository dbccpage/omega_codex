//! Bounded JSONL streaming and depth-bounded JSON deserialization.
//!
//! AuthorityEffect: None.

use crate::outcome::EngineError;
use serde::Deserialize;
use serde_json::Value;
use std::io::BufRead;

/// One nesting bound for every JSON loader in the engine (ALEPHIR_REFACTOR_003):
/// `dag-stats`, `verify-witness`, `ingest`, `detect`, `generalize`, and the CLI
/// file/inline loaders all accept exactly the same depth, so a witness emitted
/// by one command is always readable by the others.
pub const MAX_JSON_DEPTH: usize = 2048;

/// Parse JSON while enforcing an explicit bracket/brace nesting depth bound
/// prior to deserialization.
pub fn parse_json_bounded(s: &str, max_depth: usize) -> Result<Value, EngineError> {
    let mut depth: usize = 0;
    let mut in_str = false;
    let mut esc = false;
    for b in s.bytes() {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'[' | b'{' => {
                depth += 1;
                if depth > max_depth {
                    return Err(EngineError::new(
                        "malformed-json",
                        format!("JSON nesting depth exceeded limit {max_depth}"),
                    ));
                }
            }
            b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    let mut de = serde_json::Deserializer::from_str(s);
    de.disable_recursion_limit();
    let val = Value::deserialize(&mut de)
        .map_err(|e| EngineError::new("malformed-json", e.to_string()))?;
    de.end()
        .map_err(|e| EngineError::new("malformed-json", e.to_string()))?;
    Ok(val)
}

/// Pre-allocation bounded line read result.
pub enum LineRead {
    Eof,
    Line(()),
    TooLong(usize),
    /// The memory cap's soft line (`infrastructure::memory_cap`) was
    /// passed: before reading (payload 0) or while buffering a line that
    /// would not fit (payload = bytes consumed of that line). The caller
    /// spills or stops; it never sees a partial line as a record.
    MemoryCap(usize),
}

/// Read up to one LF-terminated line without allocating beyond `max_record_bytes`.
pub fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    buf: &mut Vec<u8>,
    max_record_bytes: Option<usize>,
) -> std::io::Result<LineRead> {
    buf.clear();
    if crate::infrastructure::memory_cap::over_soft() {
        buf.shrink_to(0);
        return Ok(LineRead::MemoryCap(0));
    }
    loop {
        let avail = reader.fill_buf()?;
        if avail.is_empty() {
            return if buf.is_empty() {
                Ok(LineRead::Eof)
            } else {
                Ok(LineRead::Line(()))
            };
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let chunk = &avail[..=pos];
            let new_len = buf.len().saturating_add(chunk.len());
            if let Some(limit) = max_record_bytes {
                let mut content_len = new_len.saturating_sub(1);
                if (pos > 0 && avail[pos - 1] == b'\r') || (pos == 0 && buf.last() == Some(&b'\r'))
                {
                    content_len = content_len.saturating_sub(1);
                }
                if content_len > limit {
                    reader.consume(pos + 1);
                    return Ok(LineRead::TooLong(content_len));
                }
            }
            buf.extend_from_slice(chunk);
            reader.consume(pos + 1);
            return Ok(LineRead::Line(()));
        } else {
            let n = avail.len();
            let new_len = buf.len().saturating_add(n);
            if let Some(limit) = max_record_bytes {
                if new_len > limit.saturating_add(1) {
                    reader.consume(n);
                    return Ok(LineRead::TooLong(new_len));
                }
            }
            // A Vec grows by doubling: what the next extend may allocate is
            // the growth of capacity, not just this chunk.
            let growth = if buf.len() + n > buf.capacity() {
                (buf.capacity().max(8) * 2).max(buf.len() + n) as u64
            } else {
                0
            };
            if max_record_bytes.is_none()
                && crate::infrastructure::memory_cap::would_exceed_soft(growth)
            {
                reader.consume(n);
                buf.clear();
                buf.shrink_to(0);
                return Ok(LineRead::MemoryCap(new_len));
            }
            buf.extend_from_slice(avail);
            reader.consume(n);
        }
    }
}
