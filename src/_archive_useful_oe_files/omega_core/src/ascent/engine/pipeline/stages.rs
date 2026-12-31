//! # Pipeline — Execution Flow
//!
//! Defines the reasoning pipeline stages.
//! The scheduler that arranges runtime services into a flow.

/// The stages of the categorical reasoning pipeline.
///
/// ```text
/// input → representation → colimit (build) → limit (constrain)
///   → reasoning → verification → output
/// ```
pub enum Stage {
    Input,
    Representation,
    ColimitConstruction,
    LimitConstraint,
    Reasoning,
    Verification,
    Output,
}

/// Pipeline configuration: the sequence of stages.
pub struct Pipeline {
    pub stages: Vec<Stage>,
}

impl Default for Pipeline {
    fn default() -> Self {
        Self {
            stages: vec![
                Stage::Input,
                Stage::Representation,
                Stage::ColimitConstruction,
                Stage::LimitConstraint,
                Stage::Reasoning,
                Stage::Verification,
                Stage::Output,
            ],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_default_pipeline_has_seven_stages() {
        let pipeline = Pipeline::default();
        assert_eq!(pipeline.stages.len(), 7);
    }

    #[test]
    fn test_default_pipeline_starts_with_input() {
        let pipeline = Pipeline::default();
        assert!(matches!(pipeline.stages[0], Stage::Input));
    }

    #[test]
    fn test_default_pipeline_ends_with_output() {
        let pipeline = Pipeline::default();
        assert!(matches!(pipeline.stages[6], Stage::Output));
    }

    #[test]
    fn test_default_pipeline_canonical_order() {
        let pipeline = Pipeline::default();
        assert!(matches!(pipeline.stages[0], Stage::Input));
        assert!(matches!(pipeline.stages[1], Stage::Representation));
        assert!(matches!(pipeline.stages[2], Stage::ColimitConstruction));
        assert!(matches!(pipeline.stages[3], Stage::LimitConstraint));
        assert!(matches!(pipeline.stages[4], Stage::Reasoning));
        assert!(matches!(pipeline.stages[5], Stage::Verification));
        assert!(matches!(pipeline.stages[6], Stage::Output));
    }

    #[test]
    fn test_empty_pipeline() {
        let pipeline = Pipeline { stages: vec![] };
        assert_eq!(pipeline.stages.len(), 0);
    }
}
