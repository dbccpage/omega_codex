//! Deterministic offline `ModelPort` for tests and synthetic plumbing.
//! Always reports `ExecutionOrigin::Synthetic`.

use std::collections::{BTreeMap, VecDeque};

use crate::app::ports::{ModelPort, ModelReply, ProviderFailure, Seat};
use crate::domain::status::ExecutionOrigin;

#[derive(Clone, Debug)]
pub struct FakeModelPort {
    scripts: BTreeMap<String, VecDeque<Result<ModelReply, ProviderFailure>>>,
    default_reply: String,
    calls: Vec<(String, String)>,
}

impl FakeModelPort {
    pub fn new(default_reply: impl Into<String>) -> Self {
        Self {
            scripts: BTreeMap::new(),
            default_reply: default_reply.into(),
            calls: Vec::new(),
        }
    }

    pub fn push_text(&mut self, seat_name: impl Into<String>, text: impl Into<String>) {
        self.push_result(
            seat_name,
            Ok(ModelReply {
                text: text.into(),
                model_id: String::new(),
                provider: "fake".to_string(),
                model_slug: String::new(),
                token_units: 1,
                finish_reason: "stop".to_string(),
            }),
        );
    }

    pub fn push_error(&mut self, seat_name: impl Into<String>, err: ProviderFailure) {
        self.push_result(seat_name, Err(err));
    }

    pub fn push_result(
        &mut self,
        seat_name: impl Into<String>,
        item: Result<ModelReply, ProviderFailure>,
    ) {
        self.scripts
            .entry(seat_name.into())
            .or_default()
            .push_back(item);
    }

    pub fn calls(&self) -> &[(String, String)] {
        &self.calls
    }
}

impl ModelPort for FakeModelPort {
    fn execution_origin(&self) -> ExecutionOrigin {
        ExecutionOrigin::Synthetic
    }

    fn call(&mut self, seat: &Seat, prompt: &str) -> Result<ModelReply, ProviderFailure> {
        self.calls.push((seat.name.clone(), prompt.to_string()));
        if let Some(queue) = self.scripts.get_mut(&seat.name) {
            if let Some(item) = queue.pop_front() {
                return item.map(|mut r| {
                    if r.model_id.is_empty() {
                        r.model_id = seat.model_id.clone();
                    }
                    if r.model_slug.is_empty() {
                        r.model_slug = r.model_id.clone();
                    }
                    r
                });
            }
        }
        Ok(ModelReply {
            text: self.default_reply.clone(),
            model_id: seat.model_id.clone(),
            provider: "fake".to_string(),
            model_slug: seat.model_id.clone(),
            token_units: 1,
            finish_reason: "stop".to_string(),
        })
    }
}
