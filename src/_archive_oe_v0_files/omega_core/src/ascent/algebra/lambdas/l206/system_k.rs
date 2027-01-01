//! # L206 — System K — minimal normal modal logic
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame), L202 (Kripke Model)
//! up   → See lambdas.yaml
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L206Core {
    pub name: String,
}

impl L206Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_l206_exists() {
        let c = L206Core::new("test");
        assert!(!c.name.is_empty());
    }
}
