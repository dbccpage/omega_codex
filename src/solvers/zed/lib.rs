//! Integer feasibility for the unary and binary fragment of a validated BooleanProblem.

use engine_solvers::solver_sat_dpll::{BooleanProblem, ConstraintId};
use zed_domains::{DomainRefusal, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};

#[derive(Debug, thiserror::Error)]
pub enum ZedBooleanError {
    #[error("Zed cannot encode {constraint:?} as a Boolean pair constraint (width {width})")]
    UnsupportedConstraint {
        constraint: ConstraintId,
        width: usize,
    },
    #[error(transparent)]
    Backend(#[from] DomainRefusal),
    #[error("Zed returned an assignment that failed the original Boolean problem")]
    InvalidModel,
}

/// Decide feasibility of exclusions and exact-one contexts of size one or two.
/// Returns a checked assignment on SAT and `Ok(None)` on UNSAT. Wider contexts
/// return an error. Use `BooleanProblem::solve` for DPLL node accounting and
/// `BooleanProblem::deletion_minimal_unsat_core` for source constraint IDs.
pub fn solve_binary(problem: &BooleanProblem) -> Result<Option<Vec<bool>>, ZedBooleanError> {
    let mut solver = UtvpiSolver::new(problem.variable_count());
    // BooleanProblem::new bounds every index by MAX_BOOLEAN_VARIABLES (4096).
    let var = |index: usize| VarId(index as u32);
    for index in 0..problem.variable_count() {
        solver.add(UtvpiConstraint::lower(var(index), 0.into()))?;
        solver.add(UtvpiConstraint::upper(var(index), 1.into()))?;
    }
    for (constraint, clause) in problem.clauses() {
        let inequality = match clause {
            [(x, true)] => UtvpiConstraint::lower(var(*x), 1.into()),
            [(x, true), (y, true)] => UtvpiConstraint::neg_sum(var(*x), var(*y), (-1).into()),
            [(x, false), (y, false)] => UtvpiConstraint::sum(var(*x), var(*y), 1.into()),
            _ => {
                return Err(ZedBooleanError::UnsupportedConstraint {
                    constraint,
                    width: clause.len(),
                });
            }
        };
        solver.add(inequality)?;
    }
    match solver.solve()? {
        UtvpiSolution::Unsat => Ok(None),
        UtvpiSolution::Sat { model, .. } => {
            let bits = model
                .iter()
                .map(|v| match v.to_i64() {
                    Some(0) => Ok(false),
                    Some(1) => Ok(true),
                    _ => Err(ZedBooleanError::InvalidModel),
                })
                .collect::<Result<Vec<_>, _>>()?;
            if !problem.verify_assignment(&bits) {
                return Err(ZedBooleanError::InvalidModel);
            }
            Ok(Some(bits))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_solvers::solver_sat_dpll::BooleanOutcome;

    #[test]
    fn binary_constraints_agree_with_dpll_and_enumeration() {
        // Three possible forced variables, one exclusion and one two-member
        // exact-one context per unordered pair. Exercise all 512 combinations.
        let edges = [(0, 1), (0, 2), (1, 2)];
        for mask in 0..512 {
            let mut exclusions = Vec::new();
            let mut contexts = Vec::new();
            for (i, &(a, b)) in edges.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    contexts.push(vec![i]);
                }
                if mask & (8 << i) != 0 {
                    exclusions.push((a, b));
                }
                if mask & (64 << i) != 0 {
                    contexts.push(vec![b, a]);
                }
            }
            let problem = BooleanProblem::new(3, &exclusions, &contexts).unwrap();
            let brute = (0..8).any(|bits| {
                let on = |i: usize| bits & (1 << i) != 0;
                exclusions.iter().all(|&(a, b)| !(on(a) && on(b)))
                    && contexts
                        .iter()
                        .all(|ctx| ctx.iter().filter(|&&i| on(i)).count() == 1)
            });
            let zed = solve_binary(&problem).unwrap();
            assert_eq!(zed.is_some(), brute, "mask {mask}");
            if let Some(bits) = zed {
                assert!(problem.verify_assignment(&bits));
            }
            assert_eq!(
                matches!(problem.solve(100).unwrap(), BooleanOutcome::Sat(_)),
                brute
            );
        }
    }

    #[test]
    fn wider_context_is_reported_even_with_a_contradictory_prefix() {
        let problem =
            BooleanProblem::new(3, &[(0, 1)], &[vec![0], vec![1], vec![0, 1, 2]]).unwrap();
        assert!(matches!(
            solve_binary(&problem),
            Err(ZedBooleanError::UnsupportedConstraint {
                constraint: ConstraintId::ExactlyOne(2),
                width: 3
            })
        ));
        assert!(matches!(
            problem.solve(100),
            Ok(BooleanOutcome::Unsat { .. })
        ));
    }
}
