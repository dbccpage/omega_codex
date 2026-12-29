use super::{json, Result, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{BufRead, Write};

pub(super) fn disposition(row: &Value) -> Result<&'static str> {
    let t = &row["translation"];
    Ok(match (t["status"].as_str(), row["kind"].as_str()) {
        (Some("supported"), _) => "checked_mappings",
        (Some("proof"), _) => "proofs",
        (Some("unreviewed"), _) if t["equation_probe"] == "accepted" => "equations_without_mapping",
        (Some("unreviewed"), _) => "pending_definitions",
        (Some("unsupported"), Some("Lean.Parser.Command.definition")) => {
            if t["equation_probe"] == "rejected" {
                "exporter_rejections"
            } else if t["reason"] == "noncomputable" {
                "noncomputable_definitions"
            } else {
                "modifier_rejections"
            }
        }
        (Some("unsupported"), Some(_)) => "other_declarations",
        _ => return Err("unknown translation disposition".into()),
    })
}

type Counts = BTreeMap<&'static str, u64>;

#[derive(Default)]
pub(super) struct Report {
    totals: Counts,
    subjects: BTreeMap<String, Counts>,
    pub mappings: Vec<Value>,
    pub accepted_without_mapping: Vec<Value>,
    hash: Sha256,
}

impl Report {
    pub fn record(&mut self, record: &mut Value) -> Result<()> {
        let subject = record["placement"]["subject"]
            .as_str()
            .ok_or("missing subject")?;
        let subject = self.subjects.entry(subject.into()).or_default();
        let mut count = |name, n| {
            *self.totals.entry(name).or_default() += n;
            *subject.entry(name).or_default() += n;
        };
        count("files", 1);
        count(
            "source_bytes",
            record["source"]["bytes"].as_u64().ok_or("missing size")?,
        );
        count(
            if record["parse"]["status"] == "complete" {
                "complete_files"
            } else {
                "partial_files"
            },
            1,
        );
        if record["source"]["role"] == "package" {
            count("package_files", 1);
        }
        count(
            match record["placement"]["status"].as_str() {
                Some("confirmed") => "confirmed_owner_files",
                Some("candidate") => "candidate_owner_files",
                Some("unresolved") => "unresolved_owner_files",
                _ => return Err("unknown ownership state".into()),
            },
            1,
        );
        let path = record["source"]["path"].clone();
        let blob = record["source"]["git_blob"].clone();
        let rows = record["declarations"]
            .as_array_mut()
            .ok_or("missing declarations")?;
        if rows.is_empty() {
            count("zero_declaration_files", 1);
        }
        count("declarations", rows.len() as u64);
        for row in rows {
            let bucket = disposition(row)?;
            row["disposition"] = json!(bucket);
            count(bucket, 1);
            if row["kind"] == "Lean.Parser.Command.definition" {
                count("definitions", 1);
            }
            if matches!(bucket, "checked_mappings" | "equations_without_mapping") {
                let evidence = json!({"path":path, "git_blob":blob, "name":row["name"],
                    "line":row["line"], "translation":row["translation"]});
                if bucket == "checked_mappings" {
                    self.mappings.push(evidence);
                } else {
                    self.accepted_without_mapping.push(evidence);
                }
            }
        }
        Ok(())
    }

    pub fn emit(
        &mut self,
        record: &Value,
        expected: &mut Option<impl BufRead>,
        out: &mut impl Write,
    ) -> Result<()> {
        let mut bytes = serde_json::to_vec(record)?;
        bytes.push(b'\n');
        if let Some(input) = expected {
            let mut rest = bytes.as_slice();
            while !rest.is_empty() {
                let buf = input.fill_buf()?;
                let n = buf.len().min(rest.len());
                if n == 0 || buf[..n] != rest[..n] {
                    return Err(format!("catalog differs at {}", record["source"]["path"]).into());
                }
                input.consume(n);
                rest = &rest[n..];
            }
        }
        self.hash.update(&bytes);
        out.write_all(&bytes)?;
        Ok(())
    }

    pub fn finish(self, expected_files: usize) -> Result<Value> {
        let actual = self.totals.get("files").copied().unwrap_or(0);
        if actual != expected_files as u64 {
            return Err(
                format!("incomplete catalog: {actual} of {expected_files} tracked paths").into(),
            );
        }
        Ok(json!({"totals":self.totals, "by_subject":self.subjects,
            "checked_mappings":self.mappings,"accepted_without_mapping":self.accepted_without_mapping,
            "catalog_sha256":format!("{:x}", self.hash.finalize())}))
    }
}
