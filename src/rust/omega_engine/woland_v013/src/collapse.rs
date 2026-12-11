//! Woland v010 adjacent label collapse, preserved in v013.

use crate::success;
use serde_json::{json, Value};


pub fn collapse(body: &Value) -> Result<Value, String> {
    let items = body.as_array().ok_or("body must be an array")?;
    if items.is_empty() {
        return Err("EMPTY_LABEL_LIST".into());
    }
    let mut labels = Vec::with_capacity(items.len());
    for item in items {
        let label = item
            .as_str()
            .filter(|text| !text.is_empty())
            .ok_or("NONEMPTY_LABEL_REQUIRED")?;
        labels.push(label);
    }
    labels.dedup();
    Ok(success(json!({"labels":labels})))
}

