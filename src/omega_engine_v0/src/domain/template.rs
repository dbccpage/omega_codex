//! Versioned prompt template contracts with constructor antibody exclusion.
//!
//! Pure domain module (zero external deps, zero I/O). Enforces:
//! - Every template carries a canonical SHA-256 over its metadata and body
//!   (`template-v1`).
//! - Constructor templates (`permits_antibodies == false`) refuse any attempt
//!   to render an `ANTIBODY_CONSTRAINTS` slot or any active antibody definition
//!   substring.
//! - Single-pass placeholder substitution: inserted user/model text is never
//!   re-scanned for `{{...}}` tokens.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::sha256_hex;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SeatRole {
    /// Hella's intake duty.
    Intake,
    Constructor,
    Opposer,
    Adjudicator,
    Consolidator,
    Mutator,
    Specialist,
}

impl SeatRole {
    pub fn as_str(&self) -> &'static str {
        match self {
            SeatRole::Intake => "intake",
            SeatRole::Constructor => "constructor",
            SeatRole::Opposer => "opposer",
            SeatRole::Adjudicator => "adjudicator",
            SeatRole::Consolidator => "consolidator",
            SeatRole::Mutator => "mutator",
            SeatRole::Specialist => "specialist",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputContract {
    AssertClaim,
    NumberedOpposition,
    AdvisoryDisposition,
    StateDelta,
    FreeForm,
}

impl OutputContract {
    pub fn as_str(&self) -> &'static str {
        match self {
            OutputContract::AssertClaim => "assert_claim",
            OutputContract::NumberedOpposition => "numbered_opposition",
            OutputContract::AdvisoryDisposition => "advisory_disposition",
            OutputContract::StateDelta => "state_delta",
            OutputContract::FreeForm => "free_form",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplateRefusal {
    EmptyField(&'static str),
    ConstructorPermitsAntibodies(String),
    AntibodyForbiddenInSlot(String),
    AntibodyLeakDetected {
        template_id: String,
        antibody_id: String,
    },
    MissingInput {
        template_id: String,
        input: String,
    },
    UnfilledPlaceholder {
        template_id: String,
        placeholder: String,
    },
}

impl fmt::Display for TemplateRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TEMPLATE_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemplateSpec {
    id: String,
    version: u32,
    seat_role: SeatRole,
    stage_id: String,
    permits_antibodies: bool,
    declared_inputs: BTreeSet<String>,
    output_contract: OutputContract,
    refusal_tokens: BTreeSet<String>,
    body: String,
    sha256: String,
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
    buf.extend_from_slice(s.as_bytes());
}

impl TemplateSpec {
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        id: impl Into<String>,
        version: u32,
        seat_role: SeatRole,
        stage_id: impl Into<String>,
        permits_antibodies: bool,
        declared_inputs: BTreeSet<String>,
        output_contract: OutputContract,
        refusal_tokens: BTreeSet<String>,
        body: impl Into<String>,
    ) -> Result<Self, TemplateRefusal> {
        let id = id.into();
        let stage_id = stage_id.into();
        let body = body.into();
        if id.trim().is_empty() || id.trim() != id {
            return Err(TemplateRefusal::EmptyField("id"));
        }
        if stage_id.trim().is_empty() || stage_id.trim() != stage_id {
            return Err(TemplateRefusal::EmptyField("stage_id"));
        }
        if body.trim().is_empty() {
            return Err(TemplateRefusal::EmptyField("body"));
        }
        if version == 0 {
            return Err(TemplateRefusal::EmptyField("version"));
        }
        if seat_role == SeatRole::Constructor && permits_antibodies {
            return Err(TemplateRefusal::ConstructorPermitsAntibodies(id));
        }
        if !permits_antibodies && declared_inputs.contains("ANTIBODY_CONSTRAINTS") {
            return Err(TemplateRefusal::AntibodyForbiddenInSlot(id));
        }
        let mut buf = Vec::new();
        push_str(&mut buf, "template-v1");
        push_str(&mut buf, &id);
        buf.extend_from_slice(&version.to_be_bytes());
        push_str(&mut buf, seat_role.as_str());
        push_str(&mut buf, &stage_id);
        buf.push(if permits_antibodies { 1 } else { 0 });
        buf.extend_from_slice(&(declared_inputs.len() as u64).to_be_bytes());
        for inp in &declared_inputs {
            push_str(&mut buf, inp);
        }
        push_str(&mut buf, output_contract.as_str());
        buf.extend_from_slice(&(refusal_tokens.len() as u64).to_be_bytes());
        for tok in &refusal_tokens {
            push_str(&mut buf, tok);
        }
        push_str(&mut buf, &body);
        let sha256 = sha256_hex(&buf);
        Ok(Self {
            id,
            version,
            seat_role,
            stage_id,
            permits_antibodies,
            declared_inputs,
            output_contract,
            refusal_tokens,
            body,
            sha256,
        })
    }

    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn version(&self) -> u32 {
        self.version
    }
    pub fn seat_role(&self) -> SeatRole {
        self.seat_role
    }
    pub fn stage_id(&self) -> &str {
        &self.stage_id
    }
    pub fn permits_antibodies(&self) -> bool {
        self.permits_antibodies
    }
    pub fn declared_inputs(&self) -> &BTreeSet<String> {
        &self.declared_inputs
    }
    pub fn output_contract(&self) -> OutputContract {
        self.output_contract
    }
    pub fn refusal_tokens(&self) -> &BTreeSet<String> {
        &self.refusal_tokens
    }
    pub fn body(&self) -> &str {
        &self.body
    }
    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    /// Single-pass `{{KEY}}` substitution. Values are never re-scanned.
    /// Rejects missing declared inputs, unfilled placeholders, and antibody
    /// definition leaks into non-antibody templates.
    pub fn render(
        &self,
        values: &BTreeMap<String, String>,
        forbidden_antibodies: &[(String, String)],
    ) -> Result<String, TemplateRefusal> {
        for req in &self.declared_inputs {
            if !values.contains_key(req) {
                return Err(TemplateRefusal::MissingInput {
                    template_id: self.id.clone(),
                    input: req.clone(),
                });
            }
        }
        if !self.permits_antibodies && values.contains_key("ANTIBODY_CONSTRAINTS") {
            return Err(TemplateRefusal::AntibodyForbiddenInSlot(self.id.clone()));
        }
        let mut out = String::with_capacity(self.body.len());
        let mut rest = self.body.as_str();
        while let Some(start) = rest.find("{{") {
            out.push_str(&rest[..start]);
            let after_open = &rest[start + 2..];
            let Some(end) = after_open.find("}}") else {
                return Err(TemplateRefusal::UnfilledPlaceholder {
                    template_id: self.id.clone(),
                    placeholder: after_open.chars().take(32).collect(),
                });
            };
            let key = &after_open[..end];
            match values.get(key) {
                Some(val) => out.push_str(val),
                None => {
                    return Err(TemplateRefusal::UnfilledPlaceholder {
                        template_id: self.id.clone(),
                        placeholder: key.to_string(),
                    });
                }
            }
            rest = &after_open[end + 2..];
        }
        out.push_str(rest);
        if !self.permits_antibodies {
            for (ab_id, ab_def) in forbidden_antibodies {
                if !ab_def.is_empty() && out.contains(ab_def.as_str()) {
                    return Err(TemplateRefusal::AntibodyLeakDetected {
                        template_id: self.id.clone(),
                        antibody_id: ab_id.clone(),
                    });
                }
            }
        }
        Ok(out)
    }
}

/// RN-020: the prompt-response template audit record.
///
/// A template is auditable only when it identifies six things: its
/// actual operation, its input, its output, the distinctions it
/// preserves, the distinctions it erases, and its verification
/// demand. [`TemplateAudit::try_new`] refuses a record with any of
/// the six missing or empty. The distinction lists must be supplied
/// explicitly: a template that erases nothing declares the single
/// entry `"none"`, which is a statement, not an omission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemplateAudit {
    operation: String,
    input: String,
    output: String,
    preserved_distinctions: Vec<String>,
    erased_distinctions: Vec<String>,
    verification_demand: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuditRefusal {
    MissingField(&'static str),
}

impl fmt::Display for AuditRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TEMPLATE_AUDIT_REFUSAL: {self:?}")
    }
}

impl TemplateAudit {
    pub fn try_new(
        operation: impl Into<String>,
        input: impl Into<String>,
        output: impl Into<String>,
        preserved_distinctions: Vec<String>,
        erased_distinctions: Vec<String>,
        verification_demand: impl Into<String>,
    ) -> Result<Self, AuditRefusal> {
        let operation = operation.into();
        let input = input.into();
        let output = output.into();
        let verification_demand = verification_demand.into();
        for (field, value) in [
            ("operation", &operation),
            ("input", &input),
            ("output", &output),
            ("verification_demand", &verification_demand),
        ] {
            if value.trim().is_empty() {
                return Err(AuditRefusal::MissingField(field));
            }
        }
        for (field, values) in [
            ("preserved_distinctions", &preserved_distinctions),
            ("erased_distinctions", &erased_distinctions),
        ] {
            if values.is_empty() || values.iter().any(|v| v.trim().is_empty()) {
                return Err(AuditRefusal::MissingField(field));
            }
        }
        Ok(Self {
            operation,
            input,
            output,
            preserved_distinctions,
            erased_distinctions,
            verification_demand,
        })
    }

    pub fn operation(&self) -> &str {
        &self.operation
    }
    pub fn input(&self) -> &str {
        &self.input
    }
    pub fn output(&self) -> &str {
        &self.output
    }
    pub fn preserved_distinctions(&self) -> &[String] {
        &self.preserved_distinctions
    }
    pub fn erased_distinctions(&self) -> &[String] {
        &self.erased_distinctions
    }
    pub fn verification_demand(&self) -> &str {
        &self.verification_demand
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constructor_cannot_permit_antibodies_or_leak_them() {
        let err = TemplateSpec::try_new(
            "begemot",
            1,
            SeatRole::Constructor,
            "begemot",
            true,
            BTreeSet::new(),
            OutputContract::AssertClaim,
            BTreeSet::new(),
            "Solve {{PROBLEM}}",
        )
        .unwrap_err();
        assert!(matches!(
            err,
            TemplateRefusal::ConstructorPermitsAntibodies(_)
        ));

        let tpl = TemplateSpec::try_new(
            "begemot",
            1,
            SeatRole::Constructor,
            "begemot",
            false,
            BTreeSet::from(["PROBLEM".to_string()]),
            OutputContract::AssertClaim,
            BTreeSet::new(),
            "Solve {{PROBLEM}}",
        )
        .unwrap();
        let vals = BTreeMap::from([("PROBLEM".to_string(), "never use magic x/x".to_string())]);
        let abs = vec![("AB-1".to_string(), "never use magic x/x".to_string())];
        assert!(matches!(
            tpl.render(&vals, &abs),
            Err(TemplateRefusal::AntibodyLeakDetected { .. })
        ));
    }

    #[test]
    fn rn020_template_audit_requires_all_six_fields() {
        let ok = TemplateAudit::try_new(
            "oppose",
            "two candidate slips",
            "numbered opposition",
            vec!["claim identity".to_string()],
            vec!["candidate prose style".to_string()],
            "host checker re-run on the stated claim",
        );
        assert!(ok.is_ok());
        // Each missing field is refused, by name.
        let base = |op: &str, inp: &str, out: &str, vd: &str| {
            TemplateAudit::try_new(
                op,
                inp,
                out,
                vec!["claim identity".to_string()],
                vec!["none".to_string()],
                vd,
            )
        };
        assert_eq!(
            base("", "in", "out", "vd"),
            Err(AuditRefusal::MissingField("operation"))
        );
        assert_eq!(
            base("op", " ", "out", "vd"),
            Err(AuditRefusal::MissingField("input"))
        );
        assert_eq!(
            base("op", "in", "", "vd"),
            Err(AuditRefusal::MissingField("output"))
        );
        assert_eq!(
            base("op", "in", "out", ""),
            Err(AuditRefusal::MissingField("verification_demand"))
        );
        assert_eq!(
            TemplateAudit::try_new("op", "in", "out", vec![], vec!["none".into()], "vd"),
            Err(AuditRefusal::MissingField("preserved_distinctions"))
        );
        assert_eq!(
            TemplateAudit::try_new(
                "op",
                "in",
                "out",
                vec!["claim identity".into()],
                vec![],
                "vd"
            ),
            Err(AuditRefusal::MissingField("erased_distinctions"))
        );
    }

    #[test]
    fn single_pass_render_does_not_resubstitute() {
        let tpl = TemplateSpec::try_new(
            "koroviev",
            1,
            SeatRole::Opposer,
            "koroviev",
            true,
            BTreeSet::from(["A".to_string(), "B".to_string()]),
            OutputContract::NumberedOpposition,
            BTreeSet::new(),
            "{{A}} | {{B}}",
        )
        .unwrap();
        let vals = BTreeMap::from([
            ("A".to_string(), "{{B}}".to_string()),
            ("B".to_string(), "ok".to_string()),
        ]);
        assert_eq!(tpl.render(&vals, &[]).unwrap(), "{{B}} | ok");
    }
}
