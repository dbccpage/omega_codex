//! --- yaml
//! title: compiler_py_bridge
//! file_name: py_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/py_bridge.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! description: >
//!   PyO3 bridge for the AutoP compiler. Exposes Phase 1 (lexer) to Python
//!   as JSON-serialized token streams so omega_py can drive compilation.
//! content_hash: 549e0c3cf23624b4f00646f4711d983ceb05646729aa6670ffcd02accbafe611
//! version: 2
//! ---

use pyo3::prelude::*;
use pyo3::types::PyList;

use crate::ascent::theory::metas::meta_17::topological_refactor::{
    compute_topological_refactoring_gradient, CondensationPoset,
};
use crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph;
use crate::compiler::boundary_check;
use crate::compiler::heyting_check;
use crate::compiler::lexer;
use crate::compiler::lifetime_check;
use crate::compiler::parser;
use crate::compiler::symbol_table::SymbolTable;
use std::collections::HashMap;

const MAX_SOURCE_LEN: usize = 5 * 1024 * 1024; // 5 MB

/// A parsed Abstract Syntax Tree for an `.atp` program.
/// Can be retained in Python to perform multiple analytical passes without re-parsing.
#[pyclass]
pub struct PyAtpModule {
    inner: parser::AtpModule,
    /// Built once during `atp_parse`. All subsequent passes query this
    /// instead of comparing heap-allocated `String`s.
    symbols: SymbolTable,
}

#[pymethods]
impl PyAtpModule {
    /// Number of interned symbols in the global symbol table built at parse time.
    fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    /// Perform boundary checks and return the JSON result string.
    fn check_boundaries<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        // Note: Cannot use py.allow_threads here because we need &mut self.symbols
        let result = boundary_check::check_boundaries(&self.inner, &mut self.symbols);
        let json_str = serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Perform lifetime checks and return the JSON result string.
    fn check_lifetimes<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        // Note: Cannot use py.allow_threads here because we need &mut self.symbols
        let result = lifetime_check::check_lifetimes(&self.inner, &mut self.symbols);
        let json_str = serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Perform Heyting logic compliance checks.
    fn check_heyting<'py>(
        &self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        let violations = py.allow_threads(|| heyting_check::check_heyting_compliance(&self.inner));

        let json_violations: Vec<serde_json::Value> = violations
            .iter()
            .map(|v| {
                serde_json::json!({
                    "declaration_name": v.declaration_name,
                    "proof_name": v.proof_name,
                    "violation": format!("{}", v.violation),
                    "evidence": v.evidence,
                    "span": [v.span.start, v.span.end],
                })
            })
            .collect();

        let json_str = serde_json::to_string(&json_violations).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Run the full compilation pipeline to target Py.
    fn compile<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        use crate::ascent::theory::metas::meta_10::anomalon::PipelineAction;

        // Phase 3: Boundary check
        let result = boundary_check::check_boundaries(&self.inner, &mut self.symbols);
        match result.verdict.pipeline_action() {
            PipelineAction::Execute => {}
            PipelineAction::Degrade
            | PipelineAction::Retry
            | PipelineAction::Reject
            | PipelineAction::Abort => {
                return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                    "Topological Manifold Failed Verification. Verdict: {:?} - Unresolved Tears: H1={}, H2={}",
                    result.verdict, result.h1_tears, result.h2_tears
                )));
            }
        }

        // Phase 4: Lifetime check
        let lt_result = lifetime_check::check_lifetimes(&self.inner, &mut self.symbols);
        if !lt_result.resource_escapes.is_empty() {
            return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                "Lifetime Check Failed: {} resource escapes detected. Verdict: {:?}",
                lt_result.resource_escapes.len(),
                lt_result.verdict
            )));
        }

        // Phase 4b: Heyting compliance check
        let heyting_violations = heyting_check::check_heyting_compliance(&self.inner);
        if !heyting_violations.is_empty() {
            return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                "Heyting Check Failed: {} classical logic violations detected",
                heyting_violations.len()
            )));
        }

        // Phase 6: Codegen
        let py_source = crate::compiler::codegen::generate_python(&self.inner);
        Ok(pyo3::types::PyString::new(py, &py_source))
    }
}

/// Tokenize `.atp` source and return a Python list of dictionaries representing tokens.
#[pyfunction]
pub fn atp_lex<'py>(py: Python<'py>, source: &str) -> PyResult<Bound<'py, PyList>> {
    if source.len() > MAX_SOURCE_LEN {
        return Err(pyo3::exceptions::PyMemoryError::new_err(format!(
            "Source exceeds maximum length of {} bytes",
            MAX_SOURCE_LEN
        )));
    }

    let tokens = lexer::tokenize(source);
    let pylist = pyo3::types::PyList::empty(py);

    for st in tokens {
        let dict = pyo3::types::PyDict::new(py);
        let span_list = pyo3::types::PyList::empty(py);
        span_list.append(st.span.start)?;
        span_list.append(st.span.end)?;
        dict.set_item("span", span_list)?;

        match st.token {
            Ok(tok) => {
                let serialized = serde_json::to_string(&tok).map_err(|e| {
                    pyo3::exceptions::PyRuntimeError::new_err(format!(
                        "Token serialization failed: {e}"
                    ))
                })?;
                dict.set_item("token", serialized)?;
            }
            Err(e) => {
                let err_dict = pyo3::types::PyDict::new(py);
                err_dict.set_item("type", "LexError")?;
                err_dict.set_item("message", format!("{:?}", e))?;
                dict.set_item("token", err_dict)?;
            }
        }
        pylist.append(dict)?;
    }

    Ok(pylist)
}

/// Parse `.atp` source and return the native PyAtpModule AST object.
#[pyfunction]
pub fn atp_parse(source: &str) -> PyResult<PyAtpModule> {
    if source.len() > MAX_SOURCE_LEN {
        return Err(pyo3::exceptions::PyMemoryError::new_err(format!(
            "Source exceeds maximum length of {} bytes",
            MAX_SOURCE_LEN
        )));
    }
    let tokens = lexer::tokenize(source);
    let module = parser::parse(&tokens).map_err(|e| {
        // ParseError::Display already includes byte span: "[start..end] message"
        pyo3::exceptions::PySyntaxError::new_err(e.to_string())
    })?;

    let symbols = SymbolTable::from_module(&module);
    Ok(PyAtpModule {
        inner: module,
        symbols,
    })
}

/// Compatibility function equivalent to the old `atp_check`
#[pyfunction]
pub fn atp_check<'py>(
    py: Python<'py>,
    source: &str,
) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
    let mut module = atp_parse(source)?;
    module.check_boundaries(py)
}

/// Compatibility function equivalent to the old `atp_compile`
#[pyfunction]
pub fn atp_compile<'py>(
    py: Python<'py>,
    source: &str,
) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
    let mut module = atp_parse(source)?;
    module.compile(py)
}

/// Suggests a topological code-dependency shift by computing the convex subgradient (Autopoietic Iterator).
#[pyfunction]
pub fn atp_suggest_topological_descent(
    imports: Vec<(String, String)>,
    section_values: HashMap<String, f64>,
) -> PyResult<Option<(String, String, f64)>> {
    let mut graph = ModuleDependencyGraph::new();
    for (importer, imported) in imports {
        graph.add_import(&importer, &imported);
    }
    // ensure all modules in section_values exist
    for (module, _) in &section_values {
        graph.add_module(module);
    }

    let poset = CondensationPoset::build(&graph);

    if let Some(repair) = compute_topological_refactoring_gradient(&poset, section_values) {
        Ok(Some((repair.source, repair.target, repair.cost_reduction)))
    } else {
        Ok(None)
    }
}

/// Register compiler bridge functions into the parent PyModule.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PyAtpModule>()?;
    m.add_function(pyo3::wrap_pyfunction!(atp_lex, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_parse, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_check, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_compile, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_suggest_topological_descent, m)?)?;
    Ok(())
}
