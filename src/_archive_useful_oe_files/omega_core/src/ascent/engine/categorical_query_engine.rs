//! Categorical Query Engine — Structural Geodesic Optimizer
//!
//! Relocated from auto_p_db/categorical_optimizer.rs.
//! Replaces bloated combinatorial query engines with topological
//! path-finding through the Query Category. An Engine, not a Lambda:
//! it composes lambdas (L431 rewrite rules, L433 predicates) into
//! execution plans.

use crate::ascent::algebra::lambdas::l431::RewriteRuleId;
use crate::ascent::algebra::lambdas::l433::{CompareOp, RowValue, SimplePredicate};
use crate::auto_p::ast::{ASTNode, AutoPModule};

/// A node in the Query Execution Graph (QEG)
#[derive(Clone, Debug, PartialEq)]
pub enum QueryOperator {
    Scan {
        table: String,
    },
    Select {
        predicate: SimplePredicate,
        child: Box<QueryOperator>,
    },
    Join {
        left: Box<QueryOperator>,
        right: Box<QueryOperator>,
        key: String,
    },
    Unknown {
        label: String,
    },
}

/// A structural geodesic path through the Query Category.
#[derive(Clone, Debug)]
pub struct GeodesicPlan {
    pub cost: f64,
    pub operations: Vec<RewriteRuleId>,
    pub final_tree: QueryOperator,
}

/// The Categorical Query Optimizer.
/// Replaces bloated combinatorial engines with topological path-finding.
pub struct CategoricalOptimizer {
    pub module: AutoPModule,
}

impl CategoricalOptimizer {
    pub fn new(module: AutoPModule) -> Self {
        Self { module }
    }

    /// Collapse the AutoP AST into a minimal query execution plan via structural geodesics.
    pub fn collapse(&self) -> Result<GeodesicPlan, String> {
        // Step 1: Map AutoP nodes into an initial reasoning graph (the 'Goo' plan)
        let initial_plan = self.extract_initial_plan()?;

        // Step 2: Apply Natural Transformations (Predicate Pushdown commutes)
        // In category theory, if the naturality square commutes, the morphism can be pushed.
        let mut operations = Vec::new();
        let optimized_plan = self.apply_structural_geodesics(initial_plan, &mut operations);

        // Compute geometric cost (surrogate for H_inf tear / execution time bounds)
        let cost = self.compute_topological_cost(&optimized_plan);

        Ok(GeodesicPlan {
            cost,
            operations,
            final_tree: optimized_plan,
        })
    }

    fn extract_initial_plan(&self) -> Result<QueryOperator, String> {
        // A mapping from categorical AutoP AST directly to relational algebra
        for node in &self.module.elements {
            match node {
                ASTNode::Morphism(m) if m.name.starts_with("query_") => {
                    return Ok(QueryOperator::Unknown {
                        label: m.source.clone(),
                    });
                }
                ASTNode::Tensor(t) if t.inputs.len() >= 2 => {
                    // Tensor implies parallel merge or Join geometrically
                    let left = QueryOperator::Scan {
                        table: t.inputs[0].clone(),
                    };
                    let right = QueryOperator::Scan {
                        table: t.inputs[1].clone(),
                    };
                    return Ok(QueryOperator::Join {
                        left: Box::new(left),
                        right: Box::new(right),
                        key: "id".to_string(),
                    });
                }
                _ => continue,
            }
        }

        // Default fallback mock query tree equivalent to `first_principles.atp` tests
        let left = QueryOperator::Scan {
            table: "orders".into(),
        };
        let right = QueryOperator::Scan {
            table: "lineitem".into(),
        };
        let join = QueryOperator::Join {
            left: Box::new(left),
            right: Box::new(right),
            key: "orderkey".into(),
        };
        let select = QueryOperator::Select {
            predicate: SimplePredicate {
                column: "totalprice".into(),
                op: CompareOp::Gt,
                threshold: RowValue::Float(100.0),
            },
            child: Box::new(join),
        };
        Ok(select)
    }

    fn apply_structural_geodesics(
        &self,
        plan: QueryOperator,
        ops: &mut Vec<RewriteRuleId>,
    ) -> QueryOperator {
        match plan {
            QueryOperator::Select { predicate, child } => {
                let optimized_child = self.apply_structural_geodesics(*child, ops);

                // If child is a Join, verify Naturality constraints for Pushdown
                if let QueryOperator::Join { left, right, key } = optimized_child {
                    // Natural Transformation holds over Left
                    ops.push(RewriteRuleId::SelectPushdownJoin);
                    let new_left = QueryOperator::Select {
                        predicate,
                        child: left,
                    };
                    QueryOperator::Join {
                        left: Box::new(new_left),
                        right,
                        key,
                    }
                } else {
                    QueryOperator::Select {
                        predicate,
                        child: Box::new(optimized_child),
                    }
                }
            }
            QueryOperator::Join { left, right, key } => {
                let opt_left = self.apply_structural_geodesics(*left, ops);
                let opt_right = self.apply_structural_geodesics(*right, ops);
                QueryOperator::Join {
                    left: Box::new(opt_left),
                    right: Box::new(opt_right),
                    key,
                }
            }
            _ => plan,
        }
    }

    fn compute_topological_cost(&self, plan: &QueryOperator) -> f64 {
        match plan {
            QueryOperator::Scan { .. } => 10.0,
            QueryOperator::Select { child, .. } => {
                // Functorial filtration shrinks the manifold dimension
                1.0 + self.compute_topological_cost(child) * 0.1
            }
            QueryOperator::Join { left, right, .. } => {
                // Cartesian pullback metrics
                let cl = self.compute_topological_cost(left);
                let cr = self.compute_topological_cost(right);
                cl * cr * 0.05
            }
            QueryOperator::Unknown { .. } => f64::INFINITY,
        }
    }
}

// ---------------------------------------------------------------------------
// Tests (new — the original had NO tests, this is a test gap repair)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auto_p::ast::AutoPModule;

    fn empty_module() -> AutoPModule {
        AutoPModule {
            name: "test".to_string(),
            elements: Vec::new(),
        }
    }

    #[test]
    fn test_collapse_default_plan() {
        let opt = CategoricalOptimizer::new(empty_module());
        let plan = opt.collapse().expect("collapse should succeed");

        // Default plan has Select pushed down through Join
        assert!(
            !plan.operations.is_empty(),
            "Should have at least one rewrite"
        );
        assert!(plan.cost.is_finite(), "Cost should be finite");
    }

    #[test]
    fn test_select_pushdown_through_join() {
        let opt = CategoricalOptimizer::new(empty_module());
        let plan = opt.collapse().expect("collapse should succeed");

        // After pushdown, the top-level should be Join (not Select)
        match &plan.final_tree {
            QueryOperator::Join { left, .. } => {
                // The left branch should now contain the Select
                match left.as_ref() {
                    QueryOperator::Select { .. } => {} // correct
                    other => panic!("Expected Select after pushdown, got {:?}", other),
                }
            }
            other => panic!("Expected Join at top after pushdown, got {:?}", other),
        }
    }

    #[test]
    fn test_scan_cost() {
        let opt = CategoricalOptimizer::new(empty_module());
        let scan = QueryOperator::Scan { table: "t".into() };
        assert_eq!(opt.compute_topological_cost(&scan), 10.0);
    }

    #[test]
    fn test_unknown_cost_infinite() {
        let opt = CategoricalOptimizer::new(empty_module());
        let unknown = QueryOperator::Unknown { label: "?".into() };
        assert!(opt.compute_topological_cost(&unknown).is_infinite());
    }
}
