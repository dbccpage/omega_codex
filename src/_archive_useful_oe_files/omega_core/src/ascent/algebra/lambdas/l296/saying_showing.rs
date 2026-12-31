//! # L296 — Saying vs Showing — metalogical expressibility boundary
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L296Core {
    pub name: String,
}

impl L296Core {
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
    fn test_l296_exists() {
        let c = L296Core::new("test");
        assert!(!c.name.is_empty());
    }
}
