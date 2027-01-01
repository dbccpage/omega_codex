//! --- yaml
//! title: operad
//! file_name: operad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l031/operad.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Typed Operadic Composition
//! substrate: Rust
//! content_hash: d646ba8d9ae2c3a23d3611c48f555b7718587526cd8b40ac08c848a014808703
//! version: 1
//! ---
//!
//! # Operads and Multicategories
//! Formalizes the composition of multiple inputs into a single output, creating
//! tree-like syntactic and semantic structures. Models higher-algebraic mappings
//! $\mathcal{O}(k) \times \mathcal{O}(n_1) \times \dots \times \mathcal{O}(n_k) \to \mathcal{O}(\sum n_i)$.

use std::fmt::Debug;

/// Represents the typing data for a specific operation.
/// In a Typed Operad (Multicategory), an operation acts on exactly `N` independent input types
/// and produces exactly `1` output type.
pub trait OperadOperationSignature {
    type TypeDescriptor: Debug + Clone + Eq;

    fn input_types(&self) -> &[Self::TypeDescriptor];
    fn output_type(&self) -> Self::TypeDescriptor;

    /// Arity is simply the number of expected inputs.
    fn arity(&self) -> usize {
        self.input_types().len()
    }
}

/// The core abstract algebra formalizing compositional Trees of Operations.
/// In physics, this models things like Feynman diagrams and renormalized vertices.
/// In our system, it models composed Lambdas.
pub trait TypedOperad {
    type Operation: OperadOperationSignature + Debug + Clone;

    /// The Operadic Composition map: $\gamma(c; d_1, d_2, ..., d_k)$.
    /// Composes a $k$-ary operation `parent_op` with $k$ child operations.
    /// The number of `child_ops` must EXACTLY match the arity of `parent_op`.
    ///
    /// Furthermore, for a Typed Operad, `child_ops[i].output_type()` MUST equal
    /// `parent_op.input_types()[i]`.
    ///
    /// Returns `Ok(Operation)` representing the composed macroscopic operation,
    /// or `Err(String)` if arity/types do not align (Operadic Legal Invalidity).
    fn gamma(
        &self,
        parent_op: &Self::Operation,
        child_ops: &[Self::Operation],
    ) -> Result<Self::Operation, String>;

    /// The unit element (Identity). Each type $T$ has an identity operad of arity 1.
    fn identity(
        &self,
        ty: &<Self::Operation as OperadOperationSignature>::TypeDescriptor,
    ) -> Self::Operation;
}

// ---------------------------------------------------------------------------
// Operad Operation Tree (AST)
// ---------------------------------------------------------------------------

/// A concrete Tree evaluation of an Operad structure.
/// Allows dynamic construction of $\gamma$ maps over the architecture.
#[derive(Debug, Clone)]
pub struct OperadTree<Op: OperadOperationSignature + Clone> {
    pub root_operation: Op,
    pub children: Vec<OperadTree<Op>>,
}

impl<Op: OperadOperationSignature + Clone> OperadTree<Op> {
    pub fn new(root_operation: Op, children: Vec<OperadTree<Op>>) -> Result<Self, String> {
        // Enforce typed operad legality
        if children.len() != root_operation.arity() {
            return Err(format!(
                "Arity mismatch: root expects {} inputs, but got {} children.",
                root_operation.arity(),
                children.len()
            ));
        }

        // Ensure child outputs seamlessly pipe into parent inputs
        let expected_inputs = root_operation.input_types();
        for (i, child) in children.iter().enumerate() {
            if child.root_operation.output_type() != expected_inputs[i] {
                return Err(format!(
                    "Type mismatch at input slot {}: expected {:?} but got {:?}",
                    i,
                    expected_inputs[i],
                    child.root_operation.output_type()
                ));
            }
        }

        Ok(Self {
            root_operation,
            children,
        })
    }

    /// Recursively flattens the syntax tree into a single macro-operation via the Operad's $\gamma$ map.
    pub fn evaluate<O: TypedOperad<Operation = Op>>(&self, operad: &O) -> Result<Op, String> {
        if self.children.is_empty() {
            return Ok(self.root_operation.clone());
        }

        let mut collapsed_children = Vec::new();
        for child in &self.children {
            collapsed_children.push(child.evaluate(operad)?);
        }

        operad.gamma(&self.root_operation, &collapsed_children)
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------
#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum SymbolType {
        Int,
        Bool,
        String,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct MockOp {
        id: String,
        inputs: Vec<SymbolType>,
        output: SymbolType,
    }

    impl OperadOperationSignature for MockOp {
        type TypeDescriptor = SymbolType;

        fn input_types(&self) -> &[Self::TypeDescriptor] {
            &self.inputs
        }

        fn output_type(&self) -> Self::TypeDescriptor {
            self.output.clone()
        }
    }

    struct MockOperad;

    impl TypedOperad for MockOperad {
        type Operation = MockOp;

        fn gamma(
            &self,
            parent_op: &Self::Operation,
            child_ops: &[Self::Operation],
        ) -> Result<Self::Operation, String> {
            if child_ops.len() != parent_op.arity() {
                return Err("Arity mismatch".into());
            }

            let mut merged_inputs = Vec::new();
            for (i, child) in child_ops.iter().enumerate() {
                if child.output_type() != parent_op.input_types()[i] {
                    return Err("Type mismatch".into());
                }
                merged_inputs.extend(child.input_types().iter().cloned());
            }

            Ok(MockOp {
                id: format!(
                    "gamma({}, {:?})",
                    parent_op.id,
                    child_ops.iter().map(|c| c.id.clone()).collect::<Vec<_>>()
                ),
                inputs: merged_inputs,
                output: parent_op.output_type(),
            })
        }

        fn identity(&self, ty: &SymbolType) -> Self::Operation {
            MockOp {
                id: "id".to_string(),
                inputs: vec![ty.clone()],
                output: ty.clone(),
            }
        }
    }

    #[test]
    fn test_operadic_associativity() {
        let operad = MockOperad;

        // Create mock operations:
        // f :: (Int, Bool) -> String
        let f = MockOp {
            id: "f".into(),
            inputs: vec![SymbolType::Int, SymbolType::Bool],
            output: SymbolType::String,
        };

        // g :: (Int, Int) -> Int
        let g = MockOp {
            id: "g".into(),
            inputs: vec![SymbolType::Int, SymbolType::Int],
            output: SymbolType::Int,
        };

        // h :: (Bool) -> Bool
        let h = MockOp {
            id: "h".into(),
            inputs: vec![SymbolType::Bool],
            output: SymbolType::Bool,
        };

        // e :: () -> Int
        let e = MockOp {
            id: "e".into(),
            inputs: vec![],
            output: SymbolType::Int,
        };

        // Test Associativity:
        // γ(f; γ(g; e, e), h)  == γ(γ(f; g, h); e, e, id_bool)

        // Left Path: evaluate nested groups first
        // child1 = γ(g; e, e)
        let child1 = operad.gamma(&g, &[e.clone(), e.clone()]).unwrap();
        // left_result = γ(f; child1, h)
        let left_result = operad.gamma(&f, &[child1, h.clone()]).unwrap();

        // Right Path: evaluate top layer first
        // top_layer = γ(f; g, h)
        let top_layer = operad.gamma(&f, &[g.clone(), h.clone()]).unwrap();
        // right_result = γ(top_layer; e, e, id_bool)
        let id_bool = operad.identity(&SymbolType::Bool);
        let right_result = operad
            .gamma(&top_layer, &[e.clone(), e.clone(), id_bool])
            .unwrap();

        // Operads must guarantee these produce identical mathematical structures
        assert_eq!(
            left_result.inputs, right_result.inputs,
            "Associativity: Input signatures must match"
        );
        assert_eq!(
            left_result.output, right_result.output,
            "Associativity: Output signatures must match"
        );
        // Our 'id' trace makes the string names slightly different representations of the same AST,
        // but physically they map identical topologies.
    }
}
