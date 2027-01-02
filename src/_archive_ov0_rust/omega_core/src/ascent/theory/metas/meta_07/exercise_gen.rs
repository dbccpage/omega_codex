//! --- yaml
//! title: Exercise Gen
//! file_name: exercise_gen.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L142 — Exercise Generator
//!
//! **Operator:** Generates mathematical exercises by parameter perturbation.
//!
//! Given a solved problem template and its parameters, generates
//! variant exercises by perturbing parameters within valid ranges.
//!
//! ```text
//! generate: (Template, Perturbation) → Vec<Exercise>
//! ```

use serde::{Deserialize, Serialize};

/// A problem template with perturbable parameters.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProblemTemplate {
    pub statement_template: String,
    pub parameters: Vec<Parameter>,
    pub solution_template: String,
}

/// A perturbable parameter.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Parameter {
    pub name: String,
    pub base_value: f64,
    pub lo: f64,
    pub hi: f64,
}

/// A generated exercise.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Exercise {
    pub statement: String,
    pub parameter_values: Vec<(String, f64)>,
    pub difficulty: f64,
}

/// Generate exercises by perturbing parameters.
pub fn generate_exercises(
    template: &ProblemTemplate,
    n_exercises: usize,
    seed: u64,
) -> Vec<Exercise> {
    let mut rng = seed;
    let mut exercises = Vec::with_capacity(n_exercises);

    {
        let mut __iter = (0..n_exercises).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut values = Vec::new();
                    let mut statement = template.statement_template.clone();

                    {
                        let mut __iter = (&template.parameters).into_iter();
                        loop {
                            match __iter.next() {
                                Some(param) => {
                                    rng = rng
                                        .wrapping_mul(6364136223846793005)
                                        .wrapping_add(i as u64 + 1);
                                    let t = (rng >> 33) as f64 / (1u64 << 31) as f64;
                                    let val = param.lo + t * (param.hi - param.lo);
                                    let rounded = (val * 100.0).round() / 100.0;
                                    statement = statement.replace(
                                        &format!("{{{}}}", param.name),
                                        &format!("{}", rounded),
                                    );
                                    values.push((param.name.clone(), rounded));
                                }
                                None => break,
                            }
                        }
                    }

                    let difficulty = values
                        .iter()
                        .map(|(_, v)| (v.abs() / 10.0).min(1.0))
                        .sum::<f64>()
                        / values.len().max(1) as f64;

                    exercises.push(Exercise {
                        statement,
                        parameter_values: values,
                        difficulty,
                    });
                }
                None => break,
            }
        }
    }

    exercises
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generates_correct_count() {
        let template = ProblemTemplate {
            statement_template: "Compute {a} + {b}".into(),
            parameters: vec![
                Parameter {
                    name: "a".into(),
                    base_value: 5.0,
                    lo: 1.0,
                    hi: 10.0,
                },
                Parameter {
                    name: "b".into(),
                    base_value: 3.0,
                    lo: 1.0,
                    hi: 10.0,
                },
            ],
            solution_template: "{a} + {b}".into(),
        };
        let exercises = generate_exercises(&template, 5, 42);
        assert_eq!(exercises.len(), 5);
    }
}
