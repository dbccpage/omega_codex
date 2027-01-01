//! --- yaml
//! title: meta10_axioms
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta10_axioms/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 34e83ed5b238b1ae057c6a44208adba4c61acea59257d8bd1922c8089bce8903
//! version: 1
//! ---
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// ---- 4E Embodiment primitives (RULE 004 references this) ----

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
#[pyclass(frozen, eq, eq_int)]
pub enum CognitionMode {
    #[pyo3(name = "EMBODIED")]
    EMBODIED,
    #[pyo3(name = "EMBEDDED")]
    EMBEDDED,
    #[pyo3(name = "ENACTED")]
    ENACTED,
    #[pyo3(name = "EXTENDED")]
    EXTENDED,
    #[pyo3(name = "SYSTEMIC")]
    SYSTEMIC,
}

#[pymethods]
impl CognitionMode {
    /// String value matching Python enum (lowercase).
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            CognitionMode::EMBODIED => "embodied",
            CognitionMode::EMBEDDED => "embedded",
            CognitionMode::ENACTED => "enacted",
            CognitionMode::EXTENDED => "extended",
            CognitionMode::SYSTEMIC => "systemic",
        }
    }

    fn __repr__(&self) -> String {
        format!("<CognitionMode.{}: '{}'>", self.__str__(), self.value())
    }

    fn __str__(&self) -> &'static str {
        match self {
            CognitionMode::EMBODIED => "EMBODIED",
            CognitionMode::EMBEDDED => "EMBEDDED",
            CognitionMode::ENACTED => "ENACTED",
            CognitionMode::EXTENDED => "EXTENDED",
            CognitionMode::SYSTEMIC => "SYSTEMIC",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct EmbodimentAnchor {
    #[pyo3(get)]
    pub tier: u32,
    #[pyo3(get)]
    pub mode: CognitionMode,
    #[pyo3(get)]
    pub substrate: String,
    #[pyo3(get)]
    pub persistence: String,
    #[pyo3(get)]
    pub ritual_contract: String,
}

#[pymethods]
impl EmbodimentAnchor {
    #[new]
    #[pyo3(signature = (tier, mode, substrate="".to_string(), persistence="".to_string(), ritual_contract="".to_string()))]
    fn py_new(
        tier: u32,
        mode: CognitionMode,
        substrate: String,
        persistence: String,
        ritual_contract: String,
    ) -> Self {
        Self {
            tier,
            mode,
            substrate,
            persistence,
            ritual_contract,
        }
    }

    fn __repr__(&self) -> String {
        format!("EmbodimentAnchor(tier={}, mode={:?})", self.tier, self.mode)
    }
}

/// ---- Meta10 core notions ----

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Distinction {
    #[pyo3(get)]
    pub label: String,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Distinction {
    #[new]
    #[pyo3(signature = (label, meta_json=None))]
    fn py_new(label: String, meta_json: Option<&str>) -> PyResult<Self> {
        let meta = parse_json_map(meta_json)?;
        Ok(Self { label, meta })
    }

    /// Return `meta` as JSON string.
    #[getter]
    fn meta_json(&self) -> PyResult<String> {
        to_json_string(&self.meta)
    }

    fn __repr__(&self) -> String {
        format!("Distinction(label='{}')", self.label)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Field {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    pub properties: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Field {
    #[new]
    #[pyo3(signature = (name, properties_json=None))]
    fn py_new(name: String, properties_json: Option<&str>) -> PyResult<Self> {
        let properties = parse_json_map(properties_json)?;
        Ok(Self { name, properties })
    }

    /// Return `properties` as JSON string.
    #[getter]
    fn properties_json(&self) -> PyResult<String> {
        to_json_string(&self.properties)
    }

    fn __repr__(&self) -> String {
        format!("Field(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Route {
    #[pyo3(get)]
    pub path: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub constraints: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub rationale: Option<String>,
}

#[pymethods]
impl Route {
    #[new]
    #[pyo3(signature = (path, constraints=vec![], rationale=None))]
    fn py_new(path: Vec<String>, constraints: Vec<String>, rationale: Option<String>) -> Self {
        Self {
            path,
            constraints,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!("Route(path={:?})", self.path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct LawRef {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    #[pyo3(get)]
    pub version: Option<String>,
}

#[pymethods]
impl LawRef {
    #[new]
    #[pyo3(signature = (name, version=None))]
    fn py_new(name: String, version: Option<String>) -> Self {
        Self { name, version }
    }

    fn __repr__(&self) -> String {
        format!("LawRef(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct TypeRef {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    #[pyo3(get)]
    pub args: Vec<String>,
}

#[pymethods]
impl TypeRef {
    #[new]
    #[pyo3(signature = (name, args=vec![]))]
    fn py_new(name: String, args: Vec<String>) -> Self {
        Self { name, args }
    }

    fn __repr__(&self) -> String {
        format!("TypeRef(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Signature {
    #[pyo3(get)]
    pub id: String,
    #[pyo3(get)]
    pub tier: u32,
    #[pyo3(get)]
    pub inputs: Vec<TypeRef>,
    #[pyo3(get)]
    pub outputs: Vec<TypeRef>,
    #[pyo3(get)]
    pub laws: Vec<LawRef>,
    #[pyo3(get)]
    pub embodiment: EmbodimentAnchor,
}

#[pymethods]
impl Signature {
    #[new]
    #[pyo3(signature = (id, tier, inputs, outputs, laws, embodiment))]
    fn py_new(
        id: String,
        tier: u32,
        inputs: Vec<TypeRef>,
        outputs: Vec<TypeRef>,
        laws: Vec<LawRef>,
        embodiment: EmbodimentAnchor,
    ) -> Self {
        Self {
            id,
            tier,
            inputs,
            outputs,
            laws,
            embodiment,
        }
    }

    /// Convenience getter matching Python API: `sig.embodiment_mode`
    #[getter]
    fn embodiment_mode(&self) -> CognitionMode {
        self.embodiment.mode
    }

    fn __repr__(&self) -> String {
        format!("Signature(id='{}', tier={})", self.id, self.tier)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct Evidence {
    #[serde(default)]
    pub items: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub proofs: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub notes: Option<String>,
}

#[pymethods]
impl Evidence {
    #[new]
    #[pyo3(signature = (items_json=None, proofs=vec![], notes=None))]
    fn py_new(
        items_json: Option<&str>,
        proofs: Vec<String>,
        notes: Option<String>,
    ) -> PyResult<Self> {
        let items = parse_json_map(items_json)?;
        Ok(Self {
            items,
            proofs,
            notes,
        })
    }

    /// Return `items` as JSON string.
    #[getter]
    fn items_json(&self) -> PyResult<String> {
        to_json_string(&self.items)
    }

    fn __repr__(&self) -> String {
        format!(
            "Evidence(proofs={}, notes={:?})",
            self.proofs.len(),
            self.notes
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Intent {
    #[pyo3(get)]
    pub analyst_header: String,
    #[pyo3(get)]
    pub sovereign_header: String,
    #[serde(default)]
    #[pyo3(get)]
    pub purpose: Option<String>,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Intent {
    #[new]
    #[pyo3(signature = (analyst_header, sovereign_header, purpose=None, meta_json=None))]
    fn py_new(
        analyst_header: String,
        sovereign_header: String,
        purpose: Option<String>,
        meta_json: Option<&str>,
    ) -> PyResult<Self> {
        let meta = parse_json_map(meta_json)?;
        Ok(Self {
            analyst_header,
            sovereign_header,
            purpose,
            meta,
        })
    }

    /// Return `meta` as JSON string.
    #[getter]
    fn meta_json(&self) -> PyResult<String> {
        to_json_string(&self.meta)
    }

    fn __repr__(&self) -> String {
        format!(
            "Intent(analyst='{}', sovereign='{}')",
            self.analyst_header, self.sovereign_header
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct KernelCall {
    #[pyo3(get)]
    pub signature: Signature,
    #[pyo3(get)]
    pub intent: Intent,
    #[pyo3(get)]
    pub route: Route,
    #[serde(default)]
    pub payload: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub evidence: Option<Evidence>,
}

#[pymethods]
impl KernelCall {
    #[new]
    #[pyo3(signature = (signature, intent, route, payload_json=None, evidence=None))]
    fn py_new(
        signature: Signature,
        intent: Intent,
        route: Route,
        payload_json: Option<&str>,
        evidence: Option<Evidence>,
    ) -> PyResult<Self> {
        let payload = parse_json_map(payload_json)?;
        Ok(Self {
            signature,
            intent,
            route,
            payload,
            evidence,
        })
    }

    /// Return `payload` as JSON string.
    #[getter]
    fn payload_json(&self) -> PyResult<String> {
        to_json_string(&self.payload)
    }

    fn __repr__(&self) -> String {
        format!("KernelCall(sig='{}')", self.signature.id)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct KernelResult {
    pub payload: BTreeMap<String, serde_json::Value>,
    #[pyo3(get)]
    pub evidence: Evidence,
    #[serde(default)]
    pub trace: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub ok: bool,
}

#[pymethods]
impl KernelResult {
    #[new]
    #[pyo3(signature = (evidence, ok=true, payload_json=None, trace_json=None))]
    fn py_new(
        evidence: Evidence,
        ok: bool,
        payload_json: Option<&str>,
        trace_json: Option<&str>,
    ) -> PyResult<Self> {
        let payload = parse_json_map(payload_json)?;
        let trace = parse_json_map(trace_json)?;
        Ok(Self {
            payload,
            evidence,
            trace,
            ok,
        })
    }

    /// Return `payload` as JSON string.
    #[getter]
    fn payload_json(&self) -> PyResult<String> {
        to_json_string(&self.payload)
    }

    /// Return `trace` as JSON string.
    #[getter]
    fn trace_json(&self) -> PyResult<String> {
        to_json_string(&self.trace)
    }

    fn __repr__(&self) -> String {
        format!("KernelResult(ok={})", self.ok)
    }
}

/// ---- Minimal shape checks (no policies) ----

#[derive(Debug)]
pub enum ShapeError {
    EmptyId,
    TierTooLow,
    NoOutputs,
    MissingHeaders,
}

impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShapeError::EmptyId => write!(f, "Signature.id must be a non-empty string"),
            ShapeError::TierTooLow => write!(f, "Signature.tier must be >= 1"),
            ShapeError::NoOutputs => write!(f, "Signature.outputs must be non-empty"),
            ShapeError::MissingHeaders => {
                write!(
                    f,
                    "Intent must include both analyst_header and sovereign_header"
                )
            }
        }
    }
}

pub fn assert_signature_shape(sig: &Signature) -> Result<(), ShapeError> {
    if sig.id.trim().is_empty() {
        return Err(ShapeError::EmptyId);
    }
    if sig.tier < 1 {
        return Err(ShapeError::TierTooLow);
    }
    if sig.outputs.is_empty() {
        return Err(ShapeError::NoOutputs);
    }
    Ok(())
}

pub fn assert_intent_dual_header(intent: &Intent) -> Result<(), ShapeError> {
    if intent.analyst_header.trim().is_empty() || intent.sovereign_header.trim().is_empty() {
        return Err(ShapeError::MissingHeaders);
    }
    Ok(())
}

/// PyO3 wrapper: raises ValueError on shape error.
#[pyfunction]
#[pyo3(name = "assert_signature_shape")]
pub fn py_assert_signature_shape(sig: &Signature) -> PyResult<()> {
    assert_signature_shape(sig).map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))
}

/// PyO3 wrapper: raises ValueError on dual-header violation.
#[pyfunction]
#[pyo3(name = "assert_intent_dual_header")]
pub fn py_assert_intent_dual_header(intent: &Intent) -> PyResult<()> {
    assert_intent_dual_header(intent)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))
}

// ---- JSON boundary helpers (same pattern as existing PyO3 bridges) ----

fn parse_json_map(json: Option<&str>) -> PyResult<BTreeMap<String, serde_json::Value>> {
    match json {
        None | Some("") | Some("{}") => Ok(BTreeMap::new()),
        Some(s) => serde_json::from_str(s)
            .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}"))),
    }
}

fn to_json_string<T: Serialize>(val: &T) -> PyResult<String> {
    serde_json::to_string(val)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON failed: {e}")))
}

/// Register all Meta10 pyclass types and pyfunctions on a module.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<CognitionMode>()?;
    m.add_class::<EmbodimentAnchor>()?;
    m.add_class::<Distinction>()?;
    m.add_class::<Field>()?;
    m.add_class::<Route>()?;
    m.add_class::<LawRef>()?;
    m.add_class::<TypeRef>()?;
    m.add_class::<Signature>()?;
    m.add_class::<Evidence>()?;
    m.add_class::<Intent>()?;
    m.add_class::<KernelCall>()?;
    m.add_class::<KernelResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_assert_signature_shape, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_assert_intent_dual_header, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape_ok() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef {
                name: "Monad".into(),
                args: vec![],
            }],
            laws: vec![],
            embodiment: EmbodimentAnchor {
                tier: 7,
                mode: CognitionMode::ENACTED,
                substrate: String::new(),
                persistence: String::new(),
                ritual_contract: String::new(),
            },
        };
        assert_signature_shape(&sig).unwrap();
    }

    #[test]
    fn intent_dual_header_ok() {
        let it = Intent {
            analyst_header: "A".into(),
            sovereign_header: "B".into(),
            purpose: None,
            meta: Default::default(),
        };
        assert_intent_dual_header(&it).unwrap();
    }

    #[test]
    fn cognition_mode_systemic_exists() {
        // Verify SYSTEMIC variant exists and round-trips through serde
        let mode = CognitionMode::SYSTEMIC;
        let json = serde_json::to_string(&mode).unwrap();
        assert_eq!(json, "\"SYSTEMIC\"");
        let back: CognitionMode = serde_json::from_str(&json).unwrap();
        assert_eq!(back, CognitionMode::SYSTEMIC);
    }
}
